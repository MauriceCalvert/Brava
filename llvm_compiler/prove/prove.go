package prove

import (
	"fmt"
	"os"
	"strings"
	"time"
)

// traceProve: BRAVA_PROVE_TRACE=1 reports each function's proof time on stderr.
var traceProve = os.Getenv("BRAVA_PROVE_TRACE") != ""

// Failure is one function's first undischarged obligation.
type Failure struct {
	Fn  string
	Err *Unproven
}

func (f Failure) String() string { return f.Fn + ": " + f.Err.Error() }

// ProveFn proves one function from its own require (R-00-VERIFY-5):
// parameters start anywhere in their declared types, narrowed by require;
// p'old is the entry value. It returns the first undischarged obligation,
// as Proof.lean `proveFn` does.
func ProveFn(p *Program, fn *Fn) *Unproven {
	var st AState
	for _, q := range fn.Params {
		st = st.push(q.Name, q.Ty, topOf(q.Ty))
		st = st.push(q.Name+"'old", q.Ty, topOf(q.Ty))
	}
	fc := &pcx{prog: p, fn: fn}
	st0, ok, err := acheckAll(fc, st, fn.Require)
	if err != nil {
		if err.At == "" {
			err.At = fn.At
		}
		return err
	}
	if !ok {
		return nil // never callable: nothing to prove
	}
	// the body knows the facts of require (finding #701), alternative by alternative (#1341)
	entry := reqFacts(fc.prog, st, fn.Require)
	if stageNonneg {
		entry = append(entry, nonnegCounts(fn)...)
	}
	base := fstate{S: st0, F: entry}
	// from the joined entry state first; when that does not prove the body, once per
	// alternative of the requires (finding #1341; Lean proveFnPlain)
	err = proveAlts(fc, fn, []fstate{base})
	if err == nil {
		return nil
	}
	low, applied, highDiffers := planEntryAlts(fc, maxEntryAlts, maxEntryAltsHigh, base, fn.Require)
	if applied {
		err = proveAlts(fc, fn, low)
		if err == nil {
			return nil
		}
	}
	// The high plan is identical if every low-frontier split decision
	// is also the high decision. Equal final counts alone do not show this.
	if !highDiffers {
		return err
	}
	return proveAlts(fc, fn, entryAlts(fc, maxEntryAltsHigh, base, fn.Require))
}

// proveAlts: Lean `proveAlts`, the body of fn from each entry alternative in turn: the entry
// values p'old are the alternative's parameters, and a procedure's normal end proves the
// ensures. It returns the first undischarged obligation.
func proveAlts(fc *pcx, fn *Fn, alts []fstate) *Unproven {
	for _, a := range alts {
		st1 := a.S
		for _, q := range fn.Params {
			st1 = st1.set(q.Name+"'old", a.S.get(q.Name))
		}
		f, err := fc.ablockF(st1, a.F, fn.Body)
		if err != nil {
			return err
		}
		if f.FallOK && fn.Result == nil {
			if err := fc.proveEnsures(f.F, nil, f.Fall, nil, nil); err != nil {
				if err.At == "" {
					err.At = fn.At
				}
				return err
			}
		}
	}
	return nil
}

// maxEntryAlts: Lean `maxEntryAlts`, the most alternatives an entry is split into.
const maxEntryAlts = 8

// maxEntryAltsHigh: Lean `maxEntryAltsHigh`, the cap of the second attempt, taken when the first
// (maxEntryAlts) leaves an obligation unproven (finding #1357).
const maxEntryAltsHigh = 64

// refineAltsF: Lean `refineAltsF` (finding #1341), the alternatives of a condition with their
// relational facts: the states and facts reached where c is b, one per way or/and can take
// that value, each leaf adding its own facts (condFacts).
func refineAltsF(fc *pcx, s fstate, c *Expr, b bool) []fstate {
	return refineAltsG(fc, s, c, b, false)
}

// refineAltsP: Lean `refineAltsP`, refineAltsF where a call of a predicate is read as its
// condition first (expandC1), so the alternatives of the predicate's own or/and stay apart.
func refineAltsP(fc *pcx, s fstate, c *Expr, b bool) []fstate {
	return refineAltsG(fc, s, c, b, true)
}

func refineAltsG(fc *pcx, s fstate, c *Expr, b bool, pred bool) []fstate {
	if c.K == EPrim {
		if isPrim(c, "not", 1) {
			return refineAltsG(fc, s, c.Args[0], !b, pred)
		}
		if len(c.Args) == 2 && (c.Op.Op == "and" || c.Op.Op == "or") {
			l, r := c.Args[0], c.Args[1]
			seq := func(sts []fstate, e *Expr, v bool) []fstate {
				var out []fstate
				for _, t := range sts {
					out = append(out, refineAltsG(fc, t, e, v, pred)...)
				}
				return out
			}
			switch {
			case c.Op.Op == "and" && b:
				return seq(refineAltsG(fc, s, l, true, pred), r, true)
			case c.Op.Op == "and":
				return append(refineAltsG(fc, s, l, false, pred), seq(refineAltsG(fc, s, l, true, pred), r, false)...)
			case c.Op.Op == "or" && b:
				return append(refineAltsG(fc, s, l, true, pred), seq(refineAltsG(fc, s, l, false, pred), r, true)...)
			default:
				return seq(refineAltsG(fc, s, l, false, pred), r, false)
			}
		}
	}
	if pred {
		// a predicate call is read as its condition, whose own operands are taken apart
		return refineAltsG(fc, s, expandC1(fc.prog, c), b, false)
	}
	if st, ok := refine(s.S, expandC1(fc.prog, c), b); ok {
		f := append(append(Facts{}, s.F...), condFacts(fc.prog, s.S, c, b)...)
		return []fstate{{S: st, F: f}}
	}
	return nil
}

// refineEntryStep applies the bounded entry split selected by planEntryAlts.
func refineEntryStep(fc *pcx, as []fstate, r *Expr) []fstate {
	var out []fstate
	for _, a := range as {
		out = append(out, refineAltsP(fc, a, r, true)...)
	}
	return out
}

// altFuel: Lean `altFuel`.
const altFuel = 200

// altBound: Lean `altBound` (finding #1354), the most alternatives refineAltsP builds for c
// taken b: the product and sum its and/or structure gives, a predicate call counted through its
// condition, a leaf one. Counts above the largest cap are interchangeable
// because the caller uses this only for the split budget. Saturating each
// step preserves the Lean Nat comparison and keeps products in range.
func altBound(p *Program, fuel int, c *Expr, b bool) int {
	const overCap = maxEntryAltsHigh + 1
	if fuel == 0 {
		return overCap
	}
	n := fuel - 1
	switch {
	case isPrim(c, "not", 1):
		return altBound(p, n, c.Args[0], !b)
	case isPrim(c, "and", 2) && b:
		return min(overCap, altBound(p, n, c.Args[0], true)*altBound(p, n, c.Args[1], true))
	case isPrim(c, "and", 2):
		return min(overCap, altBound(p, n, c.Args[0], false)+altBound(p, n, c.Args[0], true)*altBound(p, n, c.Args[1], false))
	case isPrim(c, "or", 2) && b:
		return min(overCap, altBound(p, n, c.Args[0], true)+altBound(p, n, c.Args[0], false)*altBound(p, n, c.Args[1], true))
	case isPrim(c, "or", 2):
		return min(overCap, altBound(p, n, c.Args[0], false)*altBound(p, n, c.Args[1], false))
	case c.K == ECall:
		if e := expandC1(p, c); e.K != ECall {
			return altBound(p, n, e, b)
		}
	}
	return 1
}

// entryAlts: Lean `entryAlts`, the states the body of a function is analysed from: the entry
// state split by each require in turn.
func entryAlts(fc *pcx, cap int, s fstate, cs []*Expr) []fstate {
	as, _, _ := planEntryAlts(fc, cap, cap, s, cs)
	return as
}

// planEntryAlts records whether a split was applied and whether the first
// differing decision between the two caps exists on this frontier.
func planEntryAlts(fc *pcx, cap, largerCap int, s fstate, cs []*Expr) (as []fstate, applied, largerDiffers bool) {
	as = []fstate{s}
	for _, r := range cs {
		if len(as) == 0 {
			break
		}
		// Compute the bound before constructing the split.
		bound := altBound(fc.prog, altFuel, r, true)
		if bound <= cap/len(as) {
			as = refineEntryStep(fc, as, r)
			applied = true
		} else if bound <= largerCap/len(as) {
			largerDiffers = true
		}
	}
	return as, applied, largerDiffers
}

// ProveProgram proves every function that has a body here, in order, and
// returns each one's first undischarged obligation. Proof.lean's
// `proveProgram` stops at the first; its verdict is Failures[0].
func ProveProgram(p *Program) []Failure {
	_, out := ProveProgramReport(p)
	return out
}

// ProveProgramReport is ProveProgram that also returns the name of every
// function it attempted (those with a body here), in order, so a caller can
// tell the proven ones from the failed ones.
func ProveProgramReport(p *Program) ([]string, []Failure) {
	var out []Failure
	var attempted []string
	for _, fn := range p.Fns {
		if fn.External {
			continue
		}
		attempted = append(attempted, fn.Name)
		if traceProve {
			fmt.Fprintf(os.Stderr, "prove: begin %s\n", fn.Name)
		}
		t0 := time.Now()
		if err := ProveFn(p, fn); err != nil {
			out = append(out, Failure{fn.Name, err})
		}
		if traceProve {
			fmt.Fprintf(os.Stderr, "prove: end   %s %v\n", fn.Name, time.Since(t0))
		}
	}
	return attempted, out
}

// Verdict renders the result as `featherweight run` prints its proof line.
func Verdict(fs []Failure) string {
	if len(fs) == 0 {
		return "proven (T7 applies)"
	}
	return "not proven: " + fs[0].String()
}

// ShowExpr renders a core expression in Brava-like syntax for messages.
func ShowExpr(e *Expr) string {
	if e == nil {
		return "?"
	}
	switch e.K {
	case EVal:
		return showVal(e.V)
	case EVar:
		return e.X
	case EPrim:
		bin := map[string]string{"add": "+", "sub": "-", "mul": "*", "quot": "/", "eq": "==", "ne": "<>",
			"lt": "<", "le": "<=", "and": "and", "or": "or", "concat": "&"}
		if s, ok := bin[e.Op.Op]; ok && len(e.Args) == 2 {
			return "(" + ShowExpr(e.Args[0]) + " " + s + " " + ShowExpr(e.Args[1]) + ")"
		}
		if e.Op.Op == "not" && len(e.Args) == 1 {
			return "not " + ShowExpr(e.Args[0])
		}
		if e.Op.Op == "neg" && len(e.Args) == 1 {
			return "-" + ShowExpr(e.Args[0])
		}
		if e.Op.Op == "index" && len(e.Args) == 2 {
			return ShowExpr(e.Args[0]) + "[" + ShowExpr(e.Args[1]) + "]"
		}
		return e.Op.Op + "(" + showExprs(e.Args) + ")"
	case EField:
		return ShowExpr(e.E) + "." + e.X
	case ECall, EGateway:
		return e.X + "(" + showExprs(e.Args) + ")"
	case ECallValue:
		return ShowExpr(e.E) + "(" + showExprs(e.Args) + ")"
	case EInject:
		return e.X + "(" + ShowExpr(e.E) + ")"
	case ERecord:
		var fs []string
		for _, f := range e.Fields {
			fs = append(fs, f.Name+" = "+ShowExpr(f.E))
		}
		return e.Name + "(" + strings.Join(fs, ", ") + ")"
	case EOpaque:
		return "<" + e.Why + ">"
	}
	return "?"
}

func showExprs(es []*Expr) string {
	var ss []string
	for _, a := range es {
		ss = append(ss, ShowExpr(a))
	}
	return strings.Join(ss, ", ")
}

func showVal(v *Val) string {
	switch v.K {
	case VInt, VDec:
		return v.N.String()
	case VBool:
		if v.B {
			return "TRUE"
		}
		return "FALSE"
	case VList:
		parts := make([]string, len(v.Elems))
		for i, x := range v.Elems {
			parts[i] = showVal(x)
		}
		return "List(" + strings.Join(parts, ", ") + ")"
	case VNone:
		return "NONE"
	case VFlt:
		return fmtFlt(v.Bits)
	case VLit:
		return fmt.Sprintf("%s'val(%d)", v.Enum, v.Ord)
	}
	return "<value>"
}
