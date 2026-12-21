package prove

import (
	"fmt"
	"math"
	"math/big"
)

// pcx is the context of one function's analysis (Proof.lean `PCx`).
type pcx struct {
	prog *Program
	fn   *Fn
	// fs: the facts in scope where an expression is analysed (Lean
	// `PCx.fs`, finding #701): aexpr meets each primitive application's
	// interval with them, so a sum nested in a conversion or a call argument
	// is bounded by a require over it.
	fs Facts
}

// withF: the context with the facts fs in scope (Lean `PCx.withF`).
func (fc *pcx) withF(fs Facts) *pcx {
	c := *fc
	c.fs = fs
	return &c
}

func findFn(p *Program, f string) (*Fn, *Unproven) {
	if fn := p.fn(f); fn != nil {
		return fn, nil
	}
	return nil, unproven("no function %s", f)
}

// ---- static types (Proof.lean `exprTy`, `scrutTy`) ---------------------------

// codePointLit: a literal that is a valid code point, the number of a `CodePoint` value
// (R-02-CODE-2; Lean `codePointLit`).
func codePointLit(v *Val) bool {
	if v == nil || v.K != VInt || v.N == nil {
		return false
	}
	n := v.N
	if n.Sign() < 0 || n.Cmp(bi(0x10FFFF)) > 0 {
		return false
	}
	return n.Cmp(bi(0xD800)) < 0 || n.Cmp(bi(0xDFFF)) > 0
}

// exprTy is the static type of an expression in an analysed state, nil when
// it is not known. The program has passed the checker, so this is a lookup,
// not a check.
func exprTy(fc *pcx, st AState, e *Expr) *Ty {
	switch e.K {
	case EVal:
		switch e.V.K {
		case VInt:
			return &Ty{K: TIntegral}
		case VBool:
			return &Ty{K: TBoolean}
		case VList:
			// a string literal writes a `List(CodePoint)` value (R-03-STRING-4 item 2): a
			// list of valid code points, the empty one included, is typed `List(CodePoint)`
			// (Lean `exprTyS`)
			for _, x := range e.V.Elems {
				if !codePointLit(x) {
					return nil
				}
			}
			return &Ty{K: TList, Elem: codePointTy()}
		case VFlt:
			d := 15
			if e.V.Single {
				d = 7
			}
			return &Ty{K: TFloat, Name: "#literal", Digits: d}
		}
		return nil
	case EVar:
		t, _ := st.tyOf(e.X)
		return t
	case EField:
		rt := exprTy(fc, st, e.E)
		if rt != nil && rt.K == TNamed {
			// a member of a recursive group (#897): its closed definition
			rt = rt.unfold()
		}
		if rt != nil && rt.K == TRecord {
			for _, f := range rt.Fields {
				if f.Name == e.X {
					return f.Ty
				}
			}
		}
		return nil
	case ECall:
		if f := fc.prog.fn(e.X); f != nil {
			return f.Result
		}
		return nil
	case EGateway:
		for _, g := range fc.prog.Gateways {
			if g.Name == e.X {
				return g.Result
			}
		}
		return nil
	case ECallValue:
		if ft := exprTy(fc, st, e.E); ft != nil && ft.K == TFn {
			return ft.Result
		}
		return nil
	case EOpaque:
		return e.Ty
	case EPrim:
		switch e.Op.Op {
		case "add", "sub", "mul", "quot", "neg", "rem":
			var first *Ty
			for _, a := range e.Args {
				t := exprTy(fc, st, a)
				if t != nil && t.K == TFloat {
					return t
				}
				if first == nil {
					first = t
				}
			}
			return first
		case "eq", "ne", "lt", "le", "and", "or", "not", "contains":
			return &Ty{K: TBoolean}
		case "count", "atRangeCount", "checkedAtCount":
			return &Ty{K: TIntegral}
		case "cpList":
			// a string literal (proof mode): a List(CodePoint)
			return &Ty{K: TList, Elem: codePointTy()}
		case "tryPos":
			if len(e.Args) != 2 || e.Args[0].K != EVar {
				return nil
			}
			list, _ := st.tyOf(e.Args[0].X)
			index := exprTy(fc, st, e.Args[1])
			if list == nil || list.K != TList || index == nil {
				return nil
			}
			switch index.K {
			case TIntegral, TRange, TPosition:
				return &Ty{K: TOpt, Elem: &Ty{K: TPosition, List: e.Args[0].X}}
			}
		case "index", "first", "last":
			if t := exprTy(fc, st, e.Args[0]); t != nil && (t.K == TList || t.K == TSet) {
				return t.Elem
			}
		case "get":
			if t := exprTy(fc, st, e.Args[0]); t != nil && t.K == TMap {
				return &Ty{K: TOpt, Elem: t.Val}
			}
		case "mapAt":
			if t := exprTy(fc, st, e.Args[0]); t != nil && t.K == TMap {
				return t.Val
			}
		case "iterNext":
			if t := exprTy(fc, st, e.Args[0]); t != nil && t.K == TIter {
				return &Ty{K: TOpt, Elem: t.Elem}
			}
		case "append", "insert", "update", "remove", "concat":
			return exprTy(fc, st, e.Args[0])
		}
	}
	return nil
}

// relSubscript: a subscript of the list or string of a variable or a field
// path of one proven in range by
// the facts in scope (Lean `relSubscript`, finding #756): the index is linear
// over atoms known to hold numbers, its lower bound from the facts is at least
// 1, and the facts bound index - count(xs) by 0.
func relSubscript(fc *pcx, st AState, e *Expr) bool {
	switch {
	case isPrim(e, "index", 2), isPrim(e, "remove", 2), isPrim(e, "update", 3):
	default:
		return false
	}
	// the length atom of count(p), p a variable or a field path (Lean
	// `atomOf (.prim .count [p])`, finding #814 (c))
	pa, ok := atomOf(e.Args[0])
	if !ok {
		return false
	}
	ca := atom{pa.X, pa.Path + "." + countF}
	l, ok := linOf(fc.prog, e.Args[1])
	if !ok || !guarded(st, l) {
		return false
	}
	bx := boxOf(st)
	return atLeast1(fc.fs, bx, l) && atMost0(fc.fs, bx, l.sub(linAtom(ca)))
}

// atMost0: the facts give t <= 0 (Lean `RelDom.atMost0`): its upper bound, or
// t >= 1 contradicts them (infeasibleWith, finding #996).
func atMost0(fs Facts, bx box, t Lin) bool {
	if u := upper(fs, bx, t); u != nil && u.Sign() <= 0 {
		return true
	}
	return infeasibleWith(fs, Facts{t.scale(bi(-1)).add(linConst(bi(1)))}, bx)
}

// atLeast1: the facts give t >= 1 (Lean `RelDom.atLeast1`): its lower bound,
// or t <= 0 contradicts them.
func atLeast1(fs Facts, bx box, t Lin) bool {
	if lo := lower(fs, bx, t); lo != nil && lo.Cmp(bi(1)) >= 0 {
		return true
	}
	return infeasibleWith(fs, Facts{t}, bx)
}

// relSlice: `sliceCheck(xs, a, b)` of `slice(xs, a..b)` proven by the facts
// in scope (Lean `relSlice`, `relSlice_valid`), as relSubscript proves a subscript: a and b
// linear over atoms known to hold numbers, 1 <= a and b <= count(xs) from the
// facts (each endpoint the subscript relSubscript would prove, `a <= b + 1`
// by intervals or facts).
func relSlice(fc *pcx, st AState, e *Expr) bool {
	if !isPrim(e, "sliceCheck", 3) {
		return false
	}
	pa, ok := atomOf(e.Args[0])
	if !ok {
		return false
	}
	ca := atom{pa.X, pa.Path + "." + countF}
	la, oka := linOf(fc.prog, e.Args[1])
	lb, okb := linOf(fc.prog, e.Args[2])
	if !oka || !okb || !guarded(st, la) || !guarded(st, lb) {
		return false
	}
	bx := boxOf(st)
	lo := lower(fc.fs, bx, la)
	if lo == nil || lo.Cmp(bi(1)) < 0 {
		return false
	}
	if u := upper(fc.fs, bx, lb.sub(linAtom(ca))); u == nil || u.Sign() > 0 {
		return false
	}
	u := upper(fc.fs, bx, la.sub(lb))
	return u != nil && u.Cmp(bi(1)) <= 0
}

// positionedSubscript: a subscript whose index has the type Position(xs) of
// its own list xs (R51).
func positionedSubscript(fc *pcx, st AState, e *Expr) bool {
	switch e.Op.Op {
	case "index", "remove":
		if len(e.Args) != 2 {
			return false
		}
	case "update":
		if len(e.Args) != 3 {
			return false
		}
	default:
		return false
	}
	if e.Args[0].K != EVar {
		return false
	}
	t := exprTyC(fc, st, e.Args[1])
	return t != nil && t.K == TPosition && t.List == e.Args[0].X
}

// exprTyC is Lean `exprTy`, `Check`'s type of an expression: none for one
// that holds a proof-mode opaque term, which `Check` does not type (finding
// #910); else the structural type. The float ceiling reads exprTy itself
// (Lean `exprTyF`).
func exprTyC(fc *pcx, st AState, e *Expr) *Ty {
	if hasOpaqueE(e) {
		return nil
	}
	return exprTy(fc, st, e)
}

// hasOpaqueE: e holds an opaque term (Lean `Expr.hasOpaque`).
func hasOpaqueE(e *Expr) bool {
	if e == nil {
		return false
	}
	switch e.K {
	case EOpaque:
		return true
	case EPrim:
		// the proof-mode primitives, which `Check` does not type
		if e.Op.Op == "valueOr" || e.Op.Op == "stepCheck" || e.Op.Op == "cpList" {
			return true
		}
	case EField, EInject:
		return hasOpaqueE(e.E)
	case ECallValue:
		if hasOpaqueE(e.E) {
			return true
		}
	case ERecord:
		for _, f := range e.Fields {
			if hasOpaqueE(f.E) {
				return true
			}
		}
		return false
	}
	for _, a := range e.Args {
		if hasOpaqueE(a) {
			return true
		}
	}
	return false
}

// ---- calls (R-00-VERIFY-6) ------------------------------------------------------

// calleeFrame binds each argument to its parameter (obligation 1), with its
// entry value p'old.
func calleeFrame(f *Fn, args []*AVal) (AState, *Unproven) {
	var st AState
	for i, p := range f.Params {
		if i >= len(args) {
			break
		}
		v, err := bindTo(fmt.Sprintf("argument %s of %s", p.Name, f.Name), p.Ty, args[i])
		if err != nil {
			return nil, err
		}
		st = st.push(p.Name, p.Ty, v)
		st = st.push(p.Name+"'old", p.Ty, v)
	}
	return st, nil
}

// callResult: the callee's declared result type, narrowed by its ensure.
func callResult(p *Program, f *Fn, frame AState) *AVal {
	if f.Result == nil {
		return aTop
	}
	st := frame.push("result", f.Result, topOf(f.Result))
	ens := make([]*Expr, len(f.Ensure))
	for i, e := range f.Ensure {
		ens[i] = expandC(p, e)
	}
	if s, ok := assumeAll(st, ens); ok {
		return narrowKernel(f, frame, s.get("result"))
	}
	return aBot
}

// narrowKernel: the result of the trusted kernel exp, narrowed by its
// monotonicity over the argument's keys: exp(x) <= exp(Hi), taken three
// ulps up (the kernel is correctly rounded at binary64; the margin covers
// the host's own exp). The argument's interval is the call's; a result
// the ensure already bounds more tightly is kept.
func narrowKernel(f *Fn, frame AState, r *AVal) *AVal {
	if f.LibKernel != "exp" || r == nil || r.K != AFlt || r.Single || len(f.Params) != 1 {
		return r
	}
	x := frame.get(f.Params[0].Name)
	if x == nil || x.K != AFlt || x.Single || !fltFin(x.Lo, x.Hi) {
		return r
	}
	hi := math.Exp(math.Float64frombits(keyBits(x.Hi)))
	if math.IsNaN(hi) || math.IsInf(hi, 0) {
		return r
	}
	for i := 0; i < 3; i++ {
		hi = math.Nextafter(hi, math.Inf(1))
	}
	if math.IsInf(hi, 0) {
		return r
	}
	k := fltKey(math.Float64bits(hi))
	if k.Cmp(r.Hi) >= 0 {
		return r
	}
	return aflt(false, r.Lo, k)
}

// stInit: every parameter and its entry value anywhere in its declared type.
func stInit(fn *Fn) AState {
	var st AState
	for _, q := range fn.Params {
		st = st.push(q.Name, q.Ty, topOf(q.Ty))
		st = st.push(q.Name+"'old", q.Ty, topOf(q.Ty))
	}
	return st
}

const fnValueParam = "a parameter of a function value"

// proveClosure: the obligations of creating the function value
// `closure f env` (finding #450).
func proveClosure(p *Program, f string, env *Val) *Unproven {
	fn, err := findFn(p, f)
	if err != nil {
		return err
	}
	if len(fn.Params) == 0 {
		return unproven("%s takes no environment", f)
	}
	if _, err := bindTo(fnValueParam, fn.Params[0].Ty, avalOf(env)); err != nil {
		return err
	}
	for _, r := range fn.Require {
		if !proven(stInit(fn), r) {
			return unproven("AssertError: require %s of %s where it becomes a function value (a function type has no `require`: it must hold for every argument of the parameter types)", ShowExpr(r), f)
		}
	}
	return nil
}

// ---- primitives (obligations 2 and 3) ------------------------------------------

func arith(op string, a, b *AVal, i Itv) *AVal {
	if r := fltArith(op, a, b); r != nil {
		return r
	}
	if a.K == AFlt || b.K == AFlt {
		return anum(itvTop)
	}
	return anum(i)
}

func negA(a *AVal) *AVal {
	if a.K == AFlt {
		return aflt(a.Single, neg(a.Hi), neg(a.Lo))
	}
	return anum(a.itv().neg())
}

// libAbsWhy names `Math.abs(x)` of a float (Proof.lean `libAbsWhy`, #1045).
const libAbsWhy = "libabs"

// absF: the keys of |x| for a float x with keys Lo..Hi (Lean `absF`): Lo..Hi
// when x is not negative, -Hi..-Lo when it is not positive, else 0..max(-Lo, Hi).
func absF(a *AVal) *AVal {
	switch {
	case a.Lo.Sign() >= 0:
		return aflt(a.Single, a.Lo, a.Hi)
	case a.Hi.Sign() <= 0:
		return aflt(a.Single, neg(a.Hi), neg(a.Lo))
	}
	hi := a.Hi
	if nl := neg(a.Lo); nl.Cmp(hi) > 0 {
		hi = nl
	}
	return aflt(a.Single, bi(0), hi)
}

func pow10(n int) *big.Int { return new(big.Int).Exp(bi(10), bi(int64(n)), nil) }

const positionHint = " (a `Position` of the list needs no proof, R51: iterate `xs'range`, narrow with `Position(xs)'try(n)`, or read with `get(xs, n)`)"

func aprim(op Prim, args []*AVal, positioned bool) (*AVal, *Unproven) {
	n := len(args)
	switch {
	case op.Op == "add" && n == 2:
		return arith("add", args[0], args[1], args[0].itv().add(args[1].itv())), nil
	case op.Op == "sub" && n == 2:
		return arith("sub", args[0], args[1], args[0].itv().sub(args[1].itv())), nil
	case op.Op == "mul" && n == 2:
		return arith("mul", args[0], args[1], args[0].itv().mul(args[1].itv())), nil
	case op.Op == "neg" && n == 1:
		return negA(args[0]), nil
	case op.Op == "fconv" && op.ToFormat == "double" && n == 1 && args[0].K == AFlt:
		return aflt(false, args[0].Lo, args[0].Hi), nil
	case op.Op == "quot" && n == 2:
		a, b := args[0], args[1]
		switch {
		case b.K == AFlt:
			if b.Lo.Sign() > 0 || b.Hi.Sign() < 0 {
				if r := fltArith("quot", a, b); r != nil {
					return r, nil
				}
				return anum(itvTop), nil
			}
			return nil, unproven("DivisionByZero: float divisor %s..%s may be 0", fmtKey(b.Lo), fmtKey(b.Hi))
		case b.K == AOfTy && b.Ty.K == TFloat:
			if fltKey(b.Ty.FLo).Sign() > 0 || fltKey(b.Ty.FHi).Sign() < 0 {
				return anum(itvTop), nil
			}
			return nil, unproven("DivisionByZero: float divisor %s..%s may be 0", fmtFlt(b.Ty.FLo), fmtFlt(b.Ty.FHi))
		}
		if b.itv().has(bi(0)) {
			return nil, unproven("DivisionByZero: divisor %s may be 0%s", b.itv(), whyNote(b))
		}
		ai, bv := a.itv(), b.itv()
		if ai.Lo != nil && ai.Hi != nil && bv.Lo != nil && bv.Hi != nil {
			return anum(Itv{cornerMin(ai.Lo, ai.Hi, bv.Lo, bv.Hi), cornerMax(ai.Lo, ai.Hi, bv.Lo, bv.Hi)}), nil
		}
		if m := ai.mag(); m != nil {
			return anum(Itv{neg(m), m}), nil
		}
		return anum(itvTop), nil
	case op.Op == "decInt" && n == 1:
		a := args[0].itv()
		if a.Lo != nil && a.Hi != nil && op.PA >= 0 {
			divisor := pow10(op.PA)
			return anum(roundDivItv(a.Lo, a.Hi, divisor, divisor)), nil
		}
		return anum(itvTop), nil
	case op.Op == "roundDiv" && n == 2:
		a, b := args[0].itv(), args[1].itv()
		if b.has(bi(0)) {
			return nil, unproven("DivisionByZero: divisor %s may be 0%s", b, whyNote(args[1]))
		}
		if a.Lo != nil && a.Hi != nil && b.Lo != nil && b.Hi != nil {
			sa, sb := pow10(op.PB+op.PR), pow10(op.PA)
			return anum(roundDivItv(mul(a.Lo, sa), mul(a.Hi, sa), mul(b.Lo, sb), mul(b.Hi, sb))), nil
		}
		return anum(itvTop), nil
	case op.Op == "rem" && n == 2:
		b := args[1].itv()
		if b.has(bi(0)) {
			return nil, unproven("DivisionByZero: divisor %s may be 0%s", b, whyNote(args[1]))
		}
		if m := b.mag(); m != nil {
			return anum(Itv{bi(0), sub(m, bi(1))}), nil
		}
		return anum(Itv{bi(0), nil}), nil
	case op.Op == "count" && n == 1:
		if args[0].K == AColl || args[0].K == ADict {
			return anum(args[0].I), nil
		}
		return anum(itvLen), nil
	case (op.Op == "index" && n == 2 || op.Op == "update" && n == 3 || op.Op == "remove" && n == 2) && args[0].K == AColl:
		l, e := args[0].I, args[0].Elem
		iv := args[1].itv()
		ok := positioned || (iv.Lo != nil && iv.Hi != nil && l.Lo != nil && iv.Lo.Cmp(bi(1)) >= 0 && iv.Hi.Cmp(l.Lo) <= 0)
		if !ok {
			return nil, unproven("IndexOutOfRange: index %s against a length %s%s", iv, l, positionHint)
		}
		switch op.Op {
		case "update":
			return acoll(l, e.join(args[2])), nil
		case "remove":
			return acoll(l.sub(ptI(1)).meet(itvLen), e), nil
		}
		return e, nil
	case op.Op == "mapAt":
		return nil, unproven("IndexOutOfRange: m[k] needs k proven to be a key of m: a literal key of a map literal or of a put/insert on the path (R-07-COLL-3); read with get(m, k)")
	case op.Op == "index" || op.Op == "update" || op.Op == "remove":
		if positioned {
			return aTop, nil
		}
		return nil, unproven("IndexOutOfRange: nothing is known of the list's length%s", positionHint)
	case op.Op == "firstPos" || op.Op == "lastPos" || op.Op == "tryPos" || op.Op == "nextPos" || op.Op == "prevPos":
		return aopt(anum(rng(bi(1), maxLength))), nil
	case op.Op == "midpoint" && n == 2:
		return anum(args[0].itv().join(args[1].itv())), nil
	case (op.Op == "first" || op.Op == "last") && n == 1 && args[0].K == AColl:
		l := args[0].I
		if l.Lo != nil && l.Lo.Cmp(bi(1)) >= 0 {
			return args[0].Elem, nil
		}
		return nil, unproven("AssertError: require count(s) >= 1 of first/last: length %s may be 0", l)
	case op.Op == "first" || op.Op == "last":
		return nil, unproven("AssertError: require count(s) >= 1 of first/last: nothing is known of the length")
	case op.Op == "append" && n == 2 && args[0].K == AColl:
		// a list grows past MAX_LENGTH only by AllocationFailure (R-07-COLL-6):
		// Proof.lean `.append` meets the length with `len`
		return acoll(args[0].I.add(ptI(1)).meet(itvLen), args[0].Elem.join(args[1])), nil
	case op.Op == "insert" && n == 2 && args[0].K == AColl:
		return acoll(args[0].I.add(rngI(0, 1)), args[0].Elem.join(args[1])), nil
	case op.Op == "insert" && n == 3 && args[0].K == ADict:
		d := args[0]
		if d.I.Hi != nil && d.I.Hi.Sign() == 0 {
			return adict(ptI(1), args[1], args[2]), nil
		}
		return adict(d.I.add(rngI(0, 1)), d.Key.join(args[1]), d.Val.join(args[2])), nil
	case op.Op == "concat" && n == 2 && args[0].K == AColl && args[1].K == AColl:
		return acoll(args[0].I.add(args[1].I), args[0].Elem.join(args[1].Elem)), nil
	case op.Op == "get" && n == 2 && args[0].K == ADict:
		return aopt(args[0].Val), nil
	// iterators (R-10-LOOP-4): what a collection's iterator yields is what it holds
	case op.Op == "iterOf" && n == 1 && args[0].K == AColl:
		return acoll(itvTop, args[0].Elem), nil
	case op.Op == "iterOf" && n == 1 && args[0].K == ADict:
		return acoll(itvTop, &AVal{K: ARecord, Fields: []AField{{"key", args[0].Key}, {"value", args[0].Val}}}), nil
	case op.Op == "iterNext" && n == 1 && args[0].K == AColl:
		return aopt(args[0].Elem), nil
	case op.Op == "iterAdvance" && n == 1 && args[0].K == AColl:
		return args[0], nil
	// the promotion of a T value to @T (R-08-PROMOTE-1): Proof.lean `.some, [a] => .present a`
	case op.Op == "some" && n == 1:
		return apresent(args[0]), nil
	case op.Op == "iterOf" || op.Op == "iterNext" || op.Op == "iterAdvance" || op.Op == "contains" ||
		op.Op == "eq" || op.Op == "ne" || op.Op == "lt" || op.Op == "le" || op.Op == "not" || op.Op == "and" || op.Op == "or":
		return aTop, nil
	case (op.Op == "text" || op.Op == "textCp") && n == 1:
		return acoll(itvLen, aofTy(codePointTy())), nil
	// proof mode: a string literal, its elements every `CodePoint` (Lean `cpListA`)
	case op.Op == "cpList" && n == 1:
		if args[0].K == AColl {
			return acoll(args[0].I, aofTy(codePointTy())), nil
		}
		if args[0].K == ATop {
			return acoll(itvLen, aofTy(codePointTy())), nil
		}
		return aTop, nil
	// proof mode: `x.value_or(d)`
	case op.Op == "valueOr" && n == 2:
		switch args[0].K {
		case AOpt:
			return args[0].Elem.join(args[1]), nil
		case APresent:
			return args[0].Elem, nil
		case ABot:
			return args[1], nil
		}
		return aTop, nil
	// `a ** n` (Proof.lean `.pow n`, R-00-REALPOW-1). A float power is
	// `Math.power` with an `Integral` exponent: `0.0 ** 0` is outside its
	// domain (R-17-MATH-4); the exact power's bounds are rounded as `fltPow`
	// rounds them.
	case op.Op == "pow" && n == 1:
		a := args[0]
		if a.K == AFlt {
			if op.N == 0 && !(a.Lo.Sign() > 0 || a.Hi.Sign() < 0) {
				return nil, unproven("power: the base %s..%s may be 0 with the exponent 0 (R-17-MATH-4)", fmtKey(a.Lo), fmtKey(a.Hi))
			}
			if !fltFin(a.Lo, a.Hi) {
				return anum(itvTop), nil
			}
			lo, hi := powBounds(op.N, keyVal(a.Lo), keyVal(a.Hi))
			den := ratI(new(big.Int).Exp(unitScale, bi(int64(op.N)), nil))
			return aflt(a.Single, rkey(a.Single, new(big.Rat).Quo(ratI(mul(lo, unitScale)), den)),
				rkey(a.Single, new(big.Rat).Quo(ratI(mul(hi, unitScale)), den))), nil
		}
		return anum(powNItv(op.N, a.itv())), nil
	// `x ** k`, a float base and an `Integral` exponent known at run time
	// (Proof.lean `powI`, R-00-REALPOW-1): the domain `x <> 0.0 or k > 0`
	// (R-17-MATH-4); an exponent in m..M with 0 <= m, M <= m+16 gives the join
	// of the powers m..M, any other exponent an unbounded result (then the
	// float ceiling rejects a use)
	case op.Op == "powI" && n == 2:
		a, ei := args[0], args[1].itv()
		if a.K != AFlt {
			return anum(itvTop), nil
		}
		if !(ei.Lo != nil && ei.Lo.Sign() > 0) && !(a.Lo.Sign() > 0 || a.Hi.Sign() < 0) {
			return nil, unproven("power: the base %s..%s may be 0 with an exponent that may not be positive (R-17-MATH-4)", fmtKey(a.Lo), fmtKey(a.Hi))
		}
		if ei.Lo == nil || ei.Hi == nil || ei.Lo.Sign() < 0 || ei.Hi.Cmp(add(ei.Lo, bi(16))) > 0 {
			return anum(itvTop), nil
		}
		if !fltFin(a.Lo, a.Hi) {
			return aTop, nil
		}
		var rlo, rhi *big.Int
		for k := ei.Lo.Int64(); k <= ei.Hi.Int64(); k++ {
			lo, hi := powBounds(int(k), keyVal(a.Lo), keyVal(a.Hi))
			den := ratI(new(big.Int).Exp(unitScale, bi(k), nil))
			l := rkey(a.Single, new(big.Rat).Quo(ratI(mul(lo, unitScale)), den))
			h := rkey(a.Single, new(big.Rat).Quo(ratI(mul(hi, unitScale)), den))
			if rlo == nil || l.Cmp(rlo) < 0 {
				rlo = l
			}
			if rhi == nil || h.Cmp(rhi) > 0 {
				rhi = h
			}
		}
		return aflt(a.Single, rlo, rhi), nil
	// `x ** y`, an exponent of the base's type (Proof.lean `powR`,
	// R-00-REALPOW-1): the domain `x > 0.0 or (x >= 0.0 and y > 0.0)`
	// (R-17-MATH-4) by the keys of both operands; an exponent known to be
	// ±0.0 gives 1.0, any other an unbounded result (then the float ceiling
	// rejects a use)
	// `a ** k` on integers, k known at run time (Proof.lean `ipow`,
	// R-00-SEM_ARITH-1, finding #996): the exact power bounded from the
	// operands (ipowItv); a negative exponent would be a RangeOverflow, so the
	// exponent is proven non-negative (R-00-REALPOW-1)
	case op.Op == "ipow" && n == 2:
		ei := args[1].itv()
		if ei.Lo == nil || ei.Lo.Sign() < 0 {
			return nil, unproven("RangeOverflow: the exponent %s of an integer power may be negative (R-00-REALPOW-1)", ei)
		}
		return anum(ipowItv(args[0].itv(), ei.Lo, ei.Hi)), nil
	case op.Op == "powR" && n == 2:
		a, e := args[0], args[1]
		if a.K != AFlt || e.K != AFlt {
			return nil, unproven("power: the base and the exponent of a real power are not known as floats (R-17-MATH-4)")
		}
		if !(a.Lo.Sign() > 0 || (a.Lo.Sign() >= 0 && e.Lo.Sign() > 0)) {
			return nil, unproven("power: the base %s..%s may be negative, or 0.0 with an exponent %s..%s that may not be positive (R-17-MATH-4)", fmtKey(a.Lo), fmtKey(a.Hi), fmtKey(e.Lo), fmtKey(e.Hi))
		}
		if e.Lo.Sign() == 0 && e.Hi.Sign() == 0 {
			one := bi(0x3FF0000000000000)
			return aflt(a.Single, one, one), nil
		}
		return anum(itvTop), nil
	// proof mode: the domain of `Math.power` for a float `**` whose exponent
	// is not a literal (R-00-REALPOW-1, R-17-MATH-4): with an `Integral`
	// exponent `base <> 0.0 or n > 0`, with a real one `base > 0.0 or
	// (base >= 0.0 and exponent > 0.0)`
	case (op.Op == "powDomainInt" || op.Op == "powDomainReal") && n == 2:
		blo, bhi, ok := fltKeys(args[0])
		pos, nonneg, nonzero := ok && blo.Sign() > 0, ok && blo.Sign() >= 0, ok && (blo.Sign() > 0 || bhi.Sign() < 0)
		var epos bool
		if op.Op == "powDomainInt" {
			ei := args[1].itv()
			epos = ei.Lo != nil && ei.Lo.Sign() > 0
			if nonzero || epos {
				return aTop, nil
			}
			return nil, unproven("power: the base may be 0.0 with an exponent that may be 0 (R-17-MATH-4)")
		}
		if elo, _, eok := fltKeys(args[1]); eok {
			epos = elo.Sign() > 0
		}
		if pos || (nonneg && epos) {
			return aTop, nil
		}
		return nil, unproven("power: the base may be negative, or 0.0 with an exponent that may not be positive (R-17-MATH-4)")
	// a slice xs[a..b] needs 1 <= a, b <= count(xs), a <= b + 1 (Lean `aprim .sliceCheck`):
	// by the facts in scope (relSlice, passed as positioned) or by the intervals
	case op.Op == "sliceCheck" && n == 3:
		if positioned {
			return aTop, nil
		}
		l := itvLen
		if args[0].K == AColl {
			l = args[0].I
		}
		a, b := args[1].itv(), args[2].itv()
		ok := a.Lo != nil && a.Lo.Cmp(bi(1)) >= 0 && b.Hi != nil && l.Lo != nil && b.Hi.Cmp(l.Lo) <= 0 &&
			a.Hi != nil && b.Lo != nil && a.Hi.Cmp(add(b.Lo, bi(1))) <= 0
		if !ok {
			return nil, unproven("IndexOutOfRange: slice %s..%s against a length %s", a, b, l)
		}
		return aTop, nil
	// proof mode: a computed `step` is non-zero (R-00-VERIFY-4 item 3)
	case op.Op == "stepCheck" && n == 1:
		if args[0].itv().has(bi(0)) {
			return nil, unproven("StepZero: step %s may be 0", args[0].itv())
		}
		return aTop, nil
	}
	return atopWhy("the primitive " + op.Op + " on " + showKinds(args)), nil
}

func showKinds(args []*AVal) string {
	s := ""
	for i, a := range args {
		if i > 0 {
			s += ", "
		}
		s += a.String()
	}
	return s
}

// fceil is the float ceiling (R-02-FLOAT-CEILING, E_FLOAT_CEILING).
func fceil(fc *pcx, st AState, e *Expr, r *AVal) *Unproven {
	var t *Ty
	switch {
	case e.Op.Op == "add" || e.Op.Op == "sub" || e.Op.Op == "mul" || e.Op.Op == "quot":
		t = exprTy(fc, st, e)
	case e.Op.Op == "pow" && len(e.Args) == 1, e.Op.Op == "powI" && len(e.Args) == 2,
		e.Op.Op == "powR" && len(e.Args) == 2:
		t = exprTy(fc, st, e.Args[0]) // a power has its base's type (Proof.lean `fceil`)
	default:
		return nil
	}
	if t == nil || t.K != TFloat {
		return nil
	}
	if r.K == AFlt {
		if fltFin(r.Lo, r.Hi) {
			return nil
		}
		return &Unproven{Ceiling: true, Msg: fmt.Sprintf("%s on floats may reach ±∞ (worst case %s..%s)", e.Op.Op, fmtKey(r.Lo), fmtKey(r.Hi))}
	}
	return &Unproven{Ceiling: true, Msg: fmt.Sprintf("%s on floats of unknown magnitude", e.Op.Op)}
}

// ---- expressions -------------------------------------------------------------------

func aexpr(fc *pcx, st AState, e *Expr) (*AVal, *Unproven) {
	e = asInline(e)
	switch e.K {
	case EVal:
		if e.V.K == VClosure {
			if err := proveClosure(fc.prog, e.V.Fn, e.V.Payload); err != nil {
				return nil, err
			}
		}
		return avalOf(e.V), nil
	case EVar:
		return st.get(e.X), nil
	case EPrim:
		if (e.Op.Op == "and" || e.Op.Op == "or") && len(e.Args) == 2 {
			// R-09-SHORT-1: the right operand is analysed where the left allows it
			if _, err := aexpr(fc, st, e.Args[0]); err != nil {
				return nil, err
			}
			// with the left operand's facts in scope (Lean `aexpr`, finding #756)
			if s, ok := refine(st, e.Args[0], e.Op.Op == "and"); ok {
				f := append(append(Facts{}, fc.fs...), condFacts(fc.prog, st, e.Args[0], e.Op.Op == "and")...)
				if _, err := aexpr(fc.withF(f), s, e.Args[1]); err != nil {
					return nil, err
				}
			}
			return aTop, nil
		}
		args, err := aargs(fc, st, e.Args)
		if err != nil {
			return nil, err
		}
		if isPrim(e, "atRangeCount", 3) {
			return aAtRangeCount(fc, st, e, args)
		}
		if isPrim(e, "checkedAtCount", 2) {
			// The first operand checks the selection. Once it succeeds,
			// its cardinality is exactly that of the selector.
			return aprim(Prim{Op: "count"}, args[1:], false)
		}
		r, err := aprimK(e.Op, args, positionedSubscript(fc, st, e) || relSubscript(fc, st, e) || relSlice(fc, st, e), litKey(e), litConcatPrefix(e))
		if err != nil {
			return nil, err
		}
		if err := fceil(fc, st, e, r); err != nil {
			return nil, err
		}
		// an integer result met with what the facts in scope bound it to (#701)
		return relMeet(fc.prog, fc.fs, st, e, r), nil
	case ERecord:
		fs := make([]AField, len(e.Fields))
		for i, f := range e.Fields {
			v, err := aexpr(fc, st, f.E)
			if err != nil {
				return nil, err
			}
			fs[i] = AField{f.Name, v}
		}
		return &AVal{K: ARecord, Fields: fs}, nil
	case EField:
		r, err := aexpr(fc, st, e.E)
		if err != nil {
			return nil, err
		}
		if r.K == ARecord {
			for _, f := range r.Fields {
				if f.Name == e.X {
					return f.V, nil
				}
			}
		}
		if r.K == AOfTy {
			// a member of a recursive group known by its type (#897): the
			// field's declared type (Lean `aexpr` .field)
			if u := r.Ty.unfold(); u != nil && u.K == TRecord {
				for _, f := range u.Fields {
					if f.Name == e.X {
						return topOf(f.Ty), nil
					}
				}
				return aTop, nil
			}
		}
		return aTop, nil
	case EInject:
		p, err := aexpr(fc, st, e.E)
		if err != nil {
			return nil, err
		}
		return atagged(e.X, p), nil
	case ECall:
		callee, err := findFn(fc.prog, e.X)
		if err != nil {
			return nil, err
		}
		args, err := aargs(fc, st, e.Args)
		if err != nil {
			return nil, err
		}
		frame, err := calleeFrame(callee, args)
		if err != nil {
			return nil, err
		}
		names := make([]string, len(e.Args))
		for i, a := range e.Args {
			if a.K == EVar {
				names[i] = a.X
			}
		}
		if err := proveRequiresAt(fc.prog, fc.fs, st, argRen(callee, names), callee, frame); err != nil {
			return nil, err
		}
		r := callResult(fc.prog, callee, frame)
		// the call atom's own ensure and body facts, with the facts in scope
		// and their sums of two, bound its value (Lean `callFs`, finding #856
		// (iii)): a divisor total_microseconds(d) occurs in no condition
		return relMeet(fc.prog, callFs(fc.prog, fc.fs, e), st, e, r), nil
	case ECallValue:
		if _, err := aexpr(fc, st, e.E); err != nil {
			return nil, err
		}
		avs, err := aargs(fc, st, e.Args)
		if err != nil {
			return nil, err
		}
		ft := exprTyC(fc, st, e.E)
		if ft == nil || ft.K != TFn {
			return nil, unproven("a call through a value whose function type is not known")
		}
		for i, t := range ft.Params {
			if i < len(avs) {
				if _, err := bindTo(fnValueParam, t, avs[i]); err != nil {
					return nil, err
				}
			}
		}
		return topOf(ft.Result), nil
	case EGateway:
		avs, err := aargs(fc, st, e.Args)
		if err != nil {
			return nil, err
		}
		for _, g := range fc.prog.Gateways {
			if g.Name == e.X {
				for i, t := range g.Params {
					if i < len(avs) {
						if _, err := bindTo("argument of gateway "+e.X, t, avs[i]); err != nil {
							return nil, err
						}
					}
				}
				return topOf(g.Result), nil
			}
		}
		return nil, unproven("no gateway %s", e.X)
	case EOpaque:
		if e.Why == modReduceWhy {
			return modReduceA(fc, st, e)
		}
		if e.Why == libPowWhy {
			return libPowA(fc, st, e.Args)
		}
		if e.Why == libFmaWhy {
			// `Math.fma(x, y, z)` (Lean `libFmaOf`, finding #2287)
			vs, err := aargs(fc, st, e.Args)
			if err != nil {
				return nil, err
			}
			return libFmaOf(vs)
		}
		if e.Inline && len(e.Args) == 1 {
			fallback := atopWhy(e.Why)
			if e.Ty != nil {
				fallback = topOf(e.Ty)
			}
			v, err := aexpr(fc, st, e.Args[0])
			if err != nil {
				return fallback, nil
			}
			if e.Ty == nil {
				return v, nil
			}
			if r, err := bindTo("", e.Ty, v); err == nil {
				return r, nil
			}
			return fallback, nil
		}
		if e.Conv && len(e.Args) == 1 {
			v, err := aexpr(fc, st, e.Args[0])
			if err != nil {
				return nil, err
			}
			return bindTo("conversion to "+e.Ty.String(), e.Ty, convertTo(e.Ty, v, e.Scale))
		}
		if e.Why == libAbsWhy && len(e.Args) == 1 {
			// `Math.abs(x)` of a float (Lean `libAbsWhy`, finding #1045)
			v, err := aexpr(fc, st, e.Args[0])
			if err != nil {
				return nil, err
			}
			if v.K == AFlt {
				return absF(v), nil
			}
		}
		if _, err := aargs(fc, st, e.Args); err != nil {
			return nil, err
		}
		if e.Ob != "" {
			return nil, unproven("%s", e.Ob)
		}
		if e.Typed && e.Ty != nil {
			return topOf(e.Ty), nil
		}
		return atopWhy(e.Why), nil
	}
	return aTop, nil
}

// A nonempty position range needs valid endpoints. An empty range
// evaluates its bounds but never indexes the list.
func aAtRangeCount(fc *pcx, st AState, e *Expr, args []*AVal) (*AVal, *Unproven) {
	lo, hi := e.Args[1], e.Args[2]
	nonempty := &Expr{K: EPrim, Op: Prim{Op: "le"}, Args: []*Expr{lo, hi}}
	active, reachable := refine(st, nonempty, true)
	if !reachable || infeasibleWith(fc.fs, condFacts(fc.prog, st, nonempty, true), boxOf(st)) {
		return anum(ptI(0)), nil
	}
	facts := append(append(Facts{}, fc.fs...), condFacts(fc.prog, st, nonempty, true)...)
	bounds := &Expr{K: EPrim, Op: Prim{Op: "sliceCheck"}, Args: e.Args}
	if _, err := aprimK(bounds.Op, args, relSlice(fc.withF(facts), active, bounds), nil, nil); err != nil {
		return nil, err
	}
	length := args[2].itv().sub(args[1].itv()).add(ptI(1))
	if a, aok := linOf(fc.prog, lo); aok && guarded(active, a) {
		if b, bok := linOf(fc.prog, hi); bok && guarded(active, b) {
			delta := b.sub(a).add(linConst(bi(1)))
			box := boxOf(active)
			length = length.meet(rng(lower(facts, box, delta), upper(facts, box, delta)))
		}
	}
	length = length.meet(rng(bi(1), itvLen.Hi))
	if _, possible := refine(st, nonempty, false); possible &&
		!infeasibleWith(fc.fs, condFacts(fc.prog, st, nonempty, false), boxOf(st)) {
		length = length.join(ptI(0))
	}
	return anum(length), nil
}

func aargs(fc *pcx, st AState, es []*Expr) ([]*AVal, *Unproven) {
	out := make([]*AVal, len(es))
	for i, e := range es {
		v, err := aexpr(fc, st, e)
		if err != nil {
			return nil, err
		}
		out[i] = v
	}
	return out, nil
}

// acheckAll: conditions evaluated in order, each once the earlier ones have
// held (require, ensure, invariants). ok is false when they cannot all hold.
func acheckAll(fc *pcx, st AState, cs []*Expr) (AState, bool, *Unproven) {
	for _, c := range cs {
		if _, err := aexpr(fc, st, c); err != nil {
			return nil, false, err
		}
		s, ok := refine(st, expandC(fc.prog, c), true)
		if !ok {
			return nil, false, nil
		}
		st = s
	}
	return st, true, nil
}

// convertTo: a value converted to t before it is bound (proof mode): an
// integer to a float rounds its ends to the format; a float to another format
// rounds its keys; scale multiplies a decimal's units.
func convertTo(t *Ty, v *AVal, scale int) *AVal {
	switch {
	case t.K == TFloat && v.K == ANum:
		if v.I.Lo == nil || v.I.Hi == nil {
			return aTop
		}
		s := singleOf(t.Digits)
		return aflt(s, rkey(s, ratI(mul(v.I.Lo, unitScale))), rkey(s, ratI(mul(v.I.Hi, unitScale))))
	case t.K == TFloat && v.K == AFlt && v.Single != singleOf(t.Digits):
		s := singleOf(t.Digits)
		return aflt(s, rkey(s, ratI(keyVal(v.Lo))), rkey(s, ratI(keyVal(v.Hi))))
	case t.K == TDecimal && v.K == ANum && scale > 0:
		return anum(v.I.scale(pow10(scale)))
	case t.K == TIntegral && v.K == ANum && scale < 0:
		// a decimal's units to a whole number (`round(x, mode)`): between
		// the floor and the ceiling of units / 10^-scale (Lean `convertTo`)
		d := pow10(-scale)
		out := Itv{}
		if v.I.Lo != nil {
			out.Lo = new(big.Int).Div(v.I.Lo, d)
		}
		if v.I.Hi != nil {
			out.Hi = new(big.Int).Neg(new(big.Int).Div(new(big.Int).Neg(v.I.Hi), d))
		}
		return anum(out)
	case t.K == TIntegral && v.K == AFlt:
		// a finite float to a whole number (`round(x, mode)`): between the
		// floor of its least and the ceiling of its greatest value (Lean
		// `convertTo`)
		if !fltFin(v.Lo, v.Hi) {
			return aTop
		}
		lo := new(big.Int).Div(keyVal(v.Lo), unitScale)
		hi := new(big.Int).Neg(new(big.Int).Div(new(big.Int).Neg(keyVal(v.Hi)), unitScale))
		return anum(Itv{lo, hi})
	}
	return v
}

// powBounds is Proof.lean `Itv.powLo` / `Itv.powHi`: the least and the
// greatest x ** n over x in l..h.
func powBounds(n int, l, h *big.Int) (*big.Int, *big.Int) {
	k := bi(int64(n))
	p := func(x *big.Int) *big.Int { return new(big.Int).Exp(x, k, nil) }
	if l.Sign() >= 0 {
		return p(l), p(h)
	}
	m := p(maxI(new(big.Int).Abs(l), new(big.Int).Abs(h)))
	if n%2 == 0 {
		return bi(0), m
	}
	return neg(m), m
}

// powNItv is Proof.lean `Itv.powN`.
func powNItv(n int, a Itv) Itv {
	if a.Lo == nil || a.Hi == nil {
		return itvTop
	}
	lo, hi := powBounds(n, a.Lo, a.Hi)
	return Itv{lo, hi}
}

// fltKeys: the key interval of a float operand, from its keys or its type.
func fltKeys(a *AVal) (*big.Int, *big.Int, bool) {
	switch {
	case a.K == AFlt:
		return a.Lo, a.Hi, true
	case a.K == AOfTy && a.Ty != nil && a.Ty.K == TFloat:
		return fltKey(a.Ty.FLo), fltKey(a.Ty.FHi), true
	}
	return nil, nil, false
}

// powItv: the integer power a ** e for an exponent known exactly (proof mode).
func powItv(a, e Itv) Itv {
	if e.Lo == nil || e.Hi == nil || e.Lo.Cmp(e.Hi) != 0 || e.Lo.Sign() < 0 || e.Lo.Cmp(bi(4096)) > 0 || a.Lo == nil || a.Hi == nil {
		return itvTop
	}
	k := e.Lo
	p := func(x *big.Int) *big.Int { return new(big.Int).Exp(x, k, nil) }
	if k.Bit(0) == 1 {
		return Itv{p(a.Lo), p(a.Hi)}
	}
	hi := maxI(p(a.Lo), p(a.Hi))
	lo := minI(p(a.Lo), p(a.Hi))
	if a.Lo.Sign() <= 0 && a.Hi.Sign() >= 0 {
		lo = p(bi(0))
	}
	return Itv{lo, hi}
}

// ---- the margin of Math.power (R-17-MATH-11, R-17-MATH-15) -------------------

// libFmaWhy names `Math.fma(x, y, z)` (Proof.lean `libFmaWhy`, finding #2287).
const libFmaWhy = "libfma"

// fmaF is Proof.lean `fmaF`: the binary64 keys of x * y + z rounded once
// (llvm.fma.f64; single operands widen exactly) for three finite floats known
// by their keys: the exact extremes at the box's corners, rounded (rounding is
// monotone); nil otherwise.
func fmaF(vs []*AVal) *AVal {
	if len(vs) != 3 {
		return nil
	}
	for _, v := range vs {
		if v.K != AFlt || !fltFin(v.Lo, v.Hi) {
			return nil
		}
	}
	A, B, C, D := keyVal(vs[0].Lo), keyVal(vs[0].Hi), keyVal(vs[1].Lo), keyVal(vs[1].Hi)
	lo, hi := mul(A, C), mul(A, C)
	for _, p := range []*big.Int{mul(A, D), mul(B, C), mul(B, D)} {
		lo, hi = minI(lo, p), maxI(hi, p)
	}
	us := ratI(unitScale)
	lo = add(lo, mul(keyVal(vs[2].Lo), unitScale))
	hi = add(hi, mul(keyVal(vs[2].Hi), unitScale))
	return aflt(false, rkey(false, new(big.Rat).Quo(ratI(lo), us)), rkey(false, new(big.Rat).Quo(ratI(hi), us)))
}

// libFmaOf is Proof.lean `libFmaOf`: fma's interval, or E_FLOAT_CEILING when
// it may reach ±∞ (R-02-FLOAT-CEILING) or its operands' magnitudes are unknown.
func libFmaOf(vs []*AVal) (*AVal, *Unproven) {
	r := fmaF(vs)
	if r == nil {
		return nil, &Unproven{Ceiling: true, Msg: "fma on floats of unknown magnitude"}
	}
	if !fltFin(r.Lo, r.Hi) {
		return nil, &Unproven{Ceiling: true, Msg: fmt.Sprintf("fma on floats may reach ±∞ (worst case %s..%s)", fmtKey(r.Lo), fmtKey(r.Hi))}
	}
	return r, nil
}

// libPowWhy names the trusted-base power (Proof.lean `libPowWhy`).
const libPowWhy = "libpow"

// The constants of Math.power's clause (MathAxioms.lean gA, gB, gC):
// -1.0e305, 1.0e305 and 709.78271289338 as binary64 bits.
const (
	powGA uint64 = 18393327949555358138
	powGB uint64 = 9169955912700582330
	powGC uint64 = 4649454530587146700
)

// isDblLit: e is the binary64 literal of bits b.
func isDblLit(e *Expr, b uint64) bool {
	return e != nil && e.K == EVal && e.V != nil && e.V.K == VFlt && !e.V.Single && e.V.Bits == b
}

func isVarE(e *Expr, x string) bool { return e != nil && e.K == EVar && e.X == x }

func primE(e *Expr, op string, n int) bool {
	return e != nil && e.K == EPrim && e.Op.Op == op && len(e.Args) == n
}

// lnCallOf: e is a call g(x); returns g.
func lnCallOf(e *Expr, x string) (string, bool) {
	if e == nil || e.K != ECall || len(e.Args) != 1 || !isVarE(e.Args[0], x) {
		return "", false
	}
	return e.X, true
}

// powGuardOf: the function c's clause calls for ln(x), when c is exactly the
// clause of Math.power over x and y (Proof.lean `powGuardOf`).
func powGuardOf(x, y string, c *Expr) (string, bool) {
	if !primE(c, "or", 2) || !primE(c.Args[0], "or", 2) || !primE(c.Args[1], "and", 2) {
		return "", false
	}
	d1, d2, d3 := c.Args[0].Args[0], c.Args[0].Args[1], c.Args[1]
	// d1: (not (y < A) and y <= B) and y * g(x) <= C
	if !primE(d1, "and", 2) || !primE(d1.Args[0], "and", 2) {
		return "", false
	}
	n1, l1, m1 := d1.Args[0].Args[0], d1.Args[0].Args[1], d1.Args[1]
	if !primE(n1, "not", 1) || !primE(n1.Args[0], "lt", 2) || !isVarE(n1.Args[0].Args[0], y) || !isDblLit(n1.Args[0].Args[1], powGA) {
		return "", false
	}
	if !primE(l1, "le", 2) || !isVarE(l1.Args[0], y) || !isDblLit(l1.Args[1], powGB) {
		return "", false
	}
	if !primE(m1, "le", 2) || !primE(m1.Args[0], "mul", 2) || !isVarE(m1.Args[0].Args[0], y) || !isDblLit(m1.Args[1], powGC) {
		return "", false
	}
	g1, ok := lnCallOf(m1.Args[0].Args[1], x)
	if !ok {
		return "", false
	}
	// d2: not (y <= B) and g(x) <= C / y
	if !primE(d2, "and", 2) || !primE(d2.Args[0], "not", 1) || !primE(d2.Args[0].Args[0], "le", 2) ||
		!isVarE(d2.Args[0].Args[0].Args[0], y) || !isDblLit(d2.Args[0].Args[0].Args[1], powGB) {
		return "", false
	}
	q2 := d2.Args[1]
	if !primE(q2, "le", 2) || !primE(q2.Args[1], "quot", 2) || !isDblLit(q2.Args[1].Args[0], powGC) || !isVarE(q2.Args[1].Args[1], y) {
		return "", false
	}
	g2, ok := lnCallOf(q2.Args[0], x)
	if !ok || g2 != g1 {
		return "", false
	}
	// d3: y < A and not (g(x) < C / y)
	if !primE(d3.Args[0], "lt", 2) || !isVarE(d3.Args[0].Args[0], y) || !isDblLit(d3.Args[0].Args[1], powGA) {
		return "", false
	}
	n3 := d3.Args[1]
	if !primE(n3, "not", 1) || !primE(n3.Args[0], "lt", 2) || !primE(n3.Args[0].Args[1], "quot", 2) ||
		!isDblLit(n3.Args[0].Args[1].Args[0], powGC) || !isVarE(n3.Args[0].Args[1].Args[1], y) {
		return "", false
	}
	g3, ok := lnCallOf(n3.Args[0].Args[0], x)
	if !ok || g3 != g1 {
		return "", false
	}
	return g1, true
}

// isTrustedLn: g is the trusted base's ln (Proof.lean `isTrustedLn`).
func isTrustedLn(p *Program, g string) bool {
	for _, f := range p.Fns {
		if f.Name == g {
			return f.LibKernel == "ln"
		}
	}
	return false
}

func isPlainParam(fn *Fn, x string) bool {
	for _, q := range fn.Params {
		if q.Name == x && !q.Mutable {
			return true
		}
	}
	return false
}

// libPowA: the trusted-base power x ** y (Proof.lean `libPowA`,
// MathAxioms.pow_margin): finite and not negative under Math.power's clause.
func libPowA(fc *pcx, st AState, args []*Expr) (*AVal, *Unproven) {
	if len(args) != 2 || args[0].K != EVar || args[1].K != EVar {
		return nil, unproven("power: the trusted-base margin needs variable operands (R-17-MATH-15)")
	}
	x, y := args[0].X, args[1].X
	a, b := st.get(x), st.get(y)
	if a.K != AFlt || b.K != AFlt || a.Single || b.Single {
		return nil, unproven("power: the trusted-base margin is stated for binary64 operands (R-17-MATH-15)")
	}
	if a.Lo.Sign() <= 0 {
		return nil, unproven("power: the base %s may not be positive (R-17-MATH-4)", fmtKey(a.Lo))
	}
	assigned := assignedIn(fc.fn.Body)
	has := func(v string) bool {
		for _, z := range assigned {
			if z == v {
				return true
			}
		}
		return false
	}
	if !isPlainParam(fc.fn, x) || !isPlainParam(fc.fn, y) || has(x) || has(y) {
		return nil, unproven("power: the trusted-base margin needs the base and the exponent to be parameters the body does not assign (R-17-MATH-15)")
	}
	for _, c := range fc.fn.Require {
		if g, ok := powGuardOf(x, y, c); ok && isTrustedLn(fc.prog, g) {
			return aflt(false, big.NewInt(0), new(big.Int).SetUint64(0x7FEFFFFFFFFFFFFF)), nil
		}
	}
	return nil, unproven("power: x ** y is bounded only under the clause of R-17-MATH-11 over a trusted ln (R-17-MATH-15)")
}
