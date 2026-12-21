package lower

import (
	"fmt"
	"math"
	"os"
	"strings"

	"bravac/check"
	"bravac/diag"
	"bravac/oir"
	"bravac/parse"
)

// The lowerer's side of the loop pass (oir/loops.go; finding #2331, the
// loop rules LR3a, LR4, LR6): the call of the pass on each function built,
// its report, and the emitter's tests.

// versionLoops runs the loop pass on fn, built by bl, and reports each
// loop it saw when -loop-report asks.
func (l *lowerer) versionLoops(bl *oir.Builder, fn *oir.Func) {
	if l.noLoops {
		return
	}
	notes := bl.VersionLoops(fn, oir.LoopOptions{Tasks: l.usesTasks, Debug: l.debugMode, Runtime: l.runtime, Instance: l.instSubst != nil, Core: l.oirAuto != nil && l.oirAuto.core, NoIntervals: l.noIntervals})
	if l.loopReport == "" {
		return
	}
	for _, n := range notes {
		if n.Versioned {
			if l.loopReport == "all" {
				fmt.Fprintf(os.Stderr, "%s: loop versioned\n", l.loopLine(n.Src))
			}
			continue
		}
		fmt.Fprintf(os.Stderr, "%s: loop kept as specified: %s\n", l.loopLine(n.Src), n.Code)
	}
}

// loopLine is file:line of a node of the unit being lowered.
func (l *lowerer) loopLine(n parse.Node) string {
	st := l.oirAuto
	if st == nil || st.pkg == nil || n == nil {
		return "?"
	}
	at := parse.NodeSpan(n).Start
	for _, f := range st.pkg.Files {
		if f.Name == "" || len(f.Decls) == 0 {
			continue
		}
		first, last := parse.NodeSpan(f.Decls[0]), parse.NodeSpan(f.Decls[len(f.Decls)-1])
		if at < first.Start || at > last.End {
			continue
		}
		src, err := os.ReadFile(f.Name)
		if err != nil {
			return f.Name
		}
		line, _ := diag.LineCol(src, at)
		return fmt.Sprintf("%s:%d", f.Name, line)
	}
	return "?"
}

// loopI64 is the integer operand v of a loop test, widened to i64.
func (e *oirEmitter) loopI64(v int) string {
	x, ti := e.plain(v)
	if !isIntType(x.ty) || x.ty == "i128" {
		e.refuse("loop-test-operand-%s", x.ty)
	}
	return e.l.widenIntTypedI64(x, ti)
}

// loopSym is the test of lr-sym (LR8): v <= count(xs) + c (in.Limit), the
// precondition that a position or an index reaching v + k is an element.
func (e *oirEmitter) loopSym(in *oir.Instr) string {
	l, i64 := e.l, e.loopI64
	v := i64(in.Args[0].V)
	xs := e.load(in.Args[1].V)
	if xs.ty != "ptr" {
		e.refuse("loop-test-list")
	}
	n := l.seqWord(xs.reg, 0, "i64")
	m, ok := e.reg(), e.reg()
	e.emit("%s = add i64 %s, %d", m, n, in.Limit)
	e.emit("%s = icmp sle i64 %s, %s", ok, v, m)
	return ok
}

// loopAbs is the test of lr-abs (LR8): |v| <= 2^j (in.Aux), an integer by its
// two bounds, a Real by its magnitude.
func (e *oirEmitter) loopAbs(in *oir.Instr) string {
	l, i64 := e.l, e.loopI64
	// LR8: |v| <= 2^j (in.Aux): an integer by its two bounds, a Real by its
	// magnitude
	x, xt := e.plain(in.Args[0].V)
	switch {
	case x.ty == "double":
		l.ensureExtern("@llvm.fabs.f64")
		mag, ok := e.reg(), e.reg()
		e.emit("%s = call double @llvm.fabs.f64(double %s)", mag, x.reg)
		e.emit("%s = fcmp ole double %s, 0x%016X", ok, mag, math.Float64bits(math.Ldexp(1, int(in.Aux))))
		return ok
	case isIntType(x.ty) && x.ty != "i128" && xt != nil:
		b := int64(0)
		if in.Aux >= 0 {
			b = int64(1) << uint(min(in.Aux, 62))
		}
		v := i64(in.Args[0].V)
		ge, le, ok := e.reg(), e.reg(), e.reg()
		e.emit("%s = icmp sge i64 %s, %d", ge, v, -b)
		e.emit("%s = icmp sle i64 %s, %d", le, v, b)
		e.emit("%s = and i1 %s, %s", ok, ge, le)
		return ok
	default:
		e.refuse("loop-test-abs-%s", x.ty)
	}
	return ""
}

// loopPrim emits the tests the loop pass puts before and after a versioned
// loop (oir/loops.go): each yields a Boolean, true when the fast copy may
// run (a pre-test) or its result stands (a post-test).
func (e *oirEmitter) loopPrim(in *oir.Instr) bool {
	l := e.l
	i64 := e.loopI64
	var r string
	switch in.What {
	case "lr-sym":
		r = e.loopSym(in)
	case "lr-abs":
		r = e.loopAbs(in)
	case "lr-index":
		// lo..hi is empty, or lies inside 1..count(xs): every position the
		// loop reads is an element
		// (the index is the position plus in.Aux)
		lo, hi := i64(in.Args[0].V), i64(in.Args[1].V)
		xs := e.load(in.Args[2].V)
		n := l.seqWord(xs.reg, 0, "i64")
		if in.Aux != 0 {
			m := e.reg()
			e.emit("%s = sub i64 %s, %d", m, n, in.Aux)
			n = m
		}
		empty, ge1, le, in1, ok := e.reg(), e.reg(), e.reg(), e.reg(), e.reg()
		e.emit("%s = icmp sgt i64 %s, %s", empty, lo, hi)
		e.emit("%s = icmp sge i64 %s, %d", ge1, lo, 1-in.Aux)
		e.emit("%s = icmp sle i64 %s, %s", le, hi, n)
		e.emit("%s = and i1 %s, %s", in1, ge1, le)
		e.emit("%s = or i1 %s, %s", ok, empty, in1)
		r = ok
	case "lr-gpos":
		// a `while v < bound` / `v <= bound` loop reads a list at v plus
		// in.Aux: the loop is empty, or every v from its start to the bound's
		// last value indexes an element
		v0, bound := i64(in.Args[0].V), i64(in.Args[1].V)
		xs := e.load(in.Args[2].V)
		n := l.seqWord(xs.reg, 0, "i64")
		m := e.reg()
		e.emit("%s = sub i64 %s, %d", m, n, in.Aux-boolInt(in.Strict))
		empty, ge1, le, in1, ok := e.reg(), e.reg(), e.reg(), e.reg(), e.reg()
		e.emit("%s = icmp %s i64 %s, %s", empty, guardEmpty(in.Strict), v0, bound)
		e.emit("%s = icmp sge i64 %s, %d", ge1, v0, 1-in.Aux)
		e.emit("%s = icmp sle i64 %s, %s", le, bound, m)
		e.emit("%s = and i1 %s, %s", in1, ge1, le)
		e.emit("%s = or i1 %s, %s", ok, empty, in1)
		r = ok
	case "lr-gacc":
		// the guard keeps v at most bound at every entry: the updates leave
		// v inside its type when bound is at most Limit
		v0, bound := i64(in.Args[0].V), i64(in.Args[1].V)
		empty, small, ok := e.reg(), e.reg(), e.reg()
		e.emit("%s = icmp %s i64 %s, %s", empty, guardEmpty(in.Strict), v0, bound)
		e.emit("%s = icmp sle i64 %s, %d", small, bound, in.Limit)
		e.emit("%s = or i1 %s, %s", ok, empty, small)
		r = ok
	case "lr-budget":
		// a Real accumulator: n <= Limit and acc0 -/+ n*FM stay inside
		// [FLo, FHi]
		a0, at := e.plain(in.Args[0].V)
		if a0.ty != "double" || at == nil {
			e.refuse("loop-test-budget-%s", a0.ty)
		}
		var cnt string
		small := e.reg()
		if len(in.Args) == 3 {
			lo, hi := i64(in.Args[1].V), i64(in.Args[2].V)
			empty, d, d1, t, ult := e.reg(), e.reg(), e.reg(), e.reg(), e.reg()
			e.emit("%s = icmp sgt i64 %s, %s", empty, lo, hi)
			e.emit("%s = sub i64 %s, %s", d, hi, lo)
			e.emit("%s = icmp ult i64 %s, %d", ult, d, in.Limit)
			e.emit("%s = or i1 %s, %s", small, empty, ult)
			e.emit("%s = add i64 %s, 1", d1, d)
			e.emit("%s = select i1 %s, i64 0, i64 %s", t, empty, d1)
			cnt = t
		} else {
			xs := e.load(in.Args[1].V)
			n := l.seqWord(xs.reg, 0, "i64")
			e.emit("%s = icmp ule i64 %s, %d", small, n, in.Limit)
			cnt = n
		}
		tf, nm, lowv, highv, c1, c2, both := e.reg(), e.reg(), e.reg(), e.reg(), e.reg(), e.reg(), e.reg()
		e.emit("%s = uitofp i64 %s to double", tf, cnt)
		e.emit("%s = fmul double %s, 0x%016X", nm, tf, math.Float64bits(in.FM))
		e.emit("%s = fsub double %s, %s", lowv, a0.reg, nm)
		e.emit("%s = fadd double %s, %s", highv, a0.reg, nm)
		e.emit("%s = fcmp oge double %s, 0x%016X", c1, lowv, math.Float64bits(in.FLo))
		e.emit("%s = fcmp ole double %s, 0x%016X", c2, highv, math.Float64bits(in.FHi))
		e.emit("%s = and i1 %s, %s", both, c1, c2)
		ok := e.reg()
		e.emit("%s = and i1 %s, %s", ok, both, small)
		r = ok
	case "lr-tag":
		// the list's slots have the width its element type gives
		tag := slotTagOf(in.BindType)
		xs := e.load(in.Args[0].V)
		if tag == check.SlotTagWord || xs.ty != "ptr" {
			if xs.ty != "ptr" {
				e.refuse("loop-test-list")
			}
			r = "true"
			break
		}
		cw, t, ok := l.seqWord(xs.reg, 8, "i64"), e.reg(), e.reg()
		e.emit("%s = lshr i64 %s, %d", t, cw, check.SlotTagShift)
		e.emit("%s = icmp eq i64 %s, %d", ok, t, tag)
		r = ok
	case "lr-trip":
		// the trip count is at most Limit: the accumulators cannot wrap
		ok := e.reg()
		if len(in.Args) == 2 {
			lo, hi := i64(in.Args[0].V), i64(in.Args[1].V)
			empty, d, small, any := e.reg(), e.reg(), e.reg(), e.reg()
			e.emit("%s = icmp sgt i64 %s, %s", empty, lo, hi)
			e.emit("%s = sub i64 %s, %s", d, hi, lo)
			e.emit("%s = icmp ult i64 %s, %d", small, d, in.Limit)
			e.emit("%s = or i1 %s, %s", any, empty, small)
			ok = any
		} else {
			xs := e.load(in.Args[0].V)
			n := l.seqWord(xs.reg, 0, "i64")
			e.emit("%s = icmp ule i64 %s, %d", ok, n, in.Limit)
		}
		r = ok
	case "lr-inrange":
		// the accumulator lies inside the 'try's type and its own
		v := i64(in.Args[0].V)
		r = "true"
		for _, ti := range []*check.TypeInfo{in.BindType, e.ti[in.Args[0].V]} {
			lo, hi, ok := boundsOf(ti)
			if !ok {
				if ti == in.BindType {
					e.refuse("loop-test-bounds")
				}
				continue
			}
			ge, le, both, next := e.reg(), e.reg(), e.reg(), e.reg()
			e.emit("%s = icmp sge i64 %s, %d", ge, v, lo)
			e.emit("%s = icmp sle i64 %s, %d", le, v, hi)
			e.emit("%s = and i1 %s, %s", both, ge, le)
			if r == "true" {
				r = both
			} else {
				e.emit("%s = and i1 %s, %s", next, r, both)
				r = next
			}
		}
	default:
		return false
	}
	e.store(in.T[0], value{reg: r, ty: "i1"})
	return true
}

// loopTryPresent is a `T'try(x)` of the fast copy of a versioned loop
// (Instr.NoCheck): the loop's post-test shows x lies in T on every
// iteration, so the option is present with x as its value.
func (e *oirEmitter) loopTryPresent(in *oir.Instr, call *parse.CallExpr) {
	l := e.l
	optTI := l.cr.TypeOf[call]
	if optTI == nil || optTI.Kind != check.TkRef || optTI.Elem == nil || len(in.Pos) != 1 || len(in.T) != 1 {
		e.refuse("loop-try-form")
	}
	optTy := e.ll[in.T[0]]
	elem := optTI.Elem
	// (a Position is a counted integer: a decided `Position(xs)'try(i)`)
	if (elem.Kind != check.TkRange && elem.Kind != check.TkReal && elem.Kind != check.TkIntegral && elem.Kind != check.TkCountable) ||
		!strings.HasPrefix(optTy, "{i1, ") {
		e.refuse("loop-try-type-%v-%s", elem.Kind, optTy)
	}
	if elem.Kind == check.TkReal {
		// a Real sum the budget keeps inside the type: present, the value itself
		v, vt := e.plain(in.Pos[0])
		if v.ty != "double" || vt == nil || e.llOf(elem) != "double" || check.IsSingle(elem) {
			e.refuse("loop-try-operand")
		}
		e.store(in.T[0], l.buildOptional(optTy, "true", v.reg, "double", "double"))
		return
	}
	v, vt := e.plain(in.Pos[0])
	if v.ty != "i64" || vt == nil || e.llOf(elem) != "i64" {
		e.refuse("loop-try-operand")
	}
	e.store(in.T[0], l.buildOptional(optTy, "true", v.reg, "i64", "i64"))
}

func boolInt(b bool) int64 {
	if b {
		return 1
	}
	return 0
}

// guardEmpty is the comparison that tells a `while v < bound` (strict) or
// `v <= bound` loop is empty on entry.
func guardEmpty(strict bool) string {
	if strict {
		return "sge"
	}
	return "sgt"
}
