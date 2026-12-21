package lower

import (
	"bravac/check"
	"bravac/lower/facts"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
	"fmt"
	"math"
	"strings"
)

// Finding #468 — `Math.round` with a named mode (§17.4, R-17-MATH-8/-9):
//
//   - round(x, mode) returns the Integral nearest x in mode: a digits
//     value through the LLVM rounding intrinsics (one per mode, selected
//     by the Math.Rounding ordinal), then converted to i64 with a
//     RangeOverflow guard (R-17-MATH-8: a float outside the destination
//     is a RangeOverflow before conversion); a delta value through
//     runtime decimal_round; an integer value is already integral.
//   - round(x, step = s, mode = m) rounds a delta value to a multiple of
//     s (runtime decimal_round_step); s <= 0 panics AssertError.

// isMathRoundCallee reports whether x calls Math's round, bare or
// qualified.
func (l *lowerer) isMathRoundCallee(x *parse.CallExpr) bool {
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		if fn.Name.Name != "round" {
			return false
		}
		sym := l.cr.Refs[fn]
		if sym == nil || sym.Kind != check.SymFunction {
			return false
		}
		if check.IsPackageMember(sym, "Math") {
			return true
		}
		for _, o := range sym.Overloads {
			if check.IsPackageMember(o, "Math") {
				return true
			}
		}
		return false
	case *parse.MemberExpr:
		if fn.Member.Name != "round" {
			return false
		}
		obj, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return false
		}
		sym := l.cr.Refs[obj]
		return sym != nil && sym.Kind == check.SymPackage && (sym.Name == "Math" || obj.Name.Name == "Math")
	}
	return false
}

// roundArgs orders round's arguments: x, then step (three-argument form
// only), then mode. Positional arguments fill x, [step,] mode in order.
func roundArgs(x *parse.CallExpr) (val, step, mode parse.Expr, ok bool) {
	n := len(x.Args)
	if n != 2 && n != 3 {
		return nil, nil, nil, false
	}
	order := []string{"x", "mode"}
	if n == 3 {
		order = []string{"x", "step", "mode"}
	}
	got := map[string]parse.Expr{}
	for i, a := range x.Args {
		name := a.Name.Name
		if name == "" {
			name = order[i]
		}
		if _, dup := got[name]; dup {
			return nil, nil, nil, false
		}
		got[name] = a.Value
	}
	val, step, mode = got["x"], got["step"], got["mode"]
	if val == nil || mode == nil || (n == 3 && step == nil) {
		return nil, nil, nil, false
	}
	return val, step, mode, true
}

func (l *lowerer) lowerMathRoundCall(x *parse.CallExpr) (value, bool) {
	if !l.isMathRoundCallee(x) {
		return value{}, false
	}
	if e, cv := l.exactRoundOperand(x); cv != nil {
		// `round(x to U, …)`: the exact product rounded once (R-02-UNIT-10)
		v := l.lowerExprV(e)
		mode := l.widenIntTypedI64(l.lowerExprV(roundModeArg(x)), nil)
		return l.exactRoundV(v, cv, mode), true
	}
	if v, ok := l.lowerRoundTo(x); ok {
		return v, true
	}
	valE, stepE, modeE, ok := roundArgs(x)
	if !ok {
		return value{}, false
	}
	ti := l.exprTypeInfo(valE)
	v := l.lowerExprV(valE)
	var stepV value
	if stepE != nil {
		stepV = l.lowerExprV(stepE)
	}
	mode := l.widenIntTypedI64(l.lowerExprV(modeE), nil)
	return l.roundV(v, ti, stepE != nil, stepV, mode), true
}

// roundV is `round(x, mode)` / `round(x, step, mode)` on the values of its
// operands (x of type ti, the mode's ordinal widened to the word), shared
// by both paths.
func (l *lowerer) roundV(v value, ti *check.TypeInfo, hasStep bool, stepV value, mode string) value {
	if hasStep {
		if !isExactReal(ti) {
			panic("lowerMathRoundCall: round(x, step, mode) on a non-delta value (the checker rejects it)")
		}
		xs := coerce(l.b, v, "i128")
		ss := coerce(l.b, stepV, "i128")
		pos := l.b.FreshReg()
		l.b.Emit("%s = icmp sgt i128 %s, 0", pos, ss)
		okL := l.b.FreshLabel("round_step_ok")
		badL := l.b.FreshLabel("round_step_bad")
		l.checkBranch(facts.CheckRequire, pos, true, okL, badL, panicWith("AssertError"))
		l.b.StartBlock(okL)
		// the multiple of the step: the rounded quotient times the step,
		// exact in 256 bits (finding #1671)
		q := l.emitRoundedDivision128(xs, ss, false, mode)
		return value{reg: l.emitMulChecked128(q, ss), ty: "i128"}
	}

	switch {
	case isExactReal(ti):
		scaled := coerce(l.b, v, "i128")
		return value{reg: l.emitRoundedDivision128(scaled, pow10Decimal(ti.DecScale), true, mode), ty: "i128"}
	case v.ty == "double" || v.ty == "float":
		return l.emitFloatRound(coerce(l.b, v, "double"), mode)
	case v.ty == "i128":
		return v
	default:
		return value{reg: l.widenIntTypedI64(v, ti), ty: "i64"}
	}
}

// emitFloatRound rounds a double in the mode held by the i64 register
// mode (the Math.Rounding ordinal) and converts it to i64.
func (l *lowerer) emitFloatRound(d, mode string) value {
	call := func(name string, arg string) string {
		l.ensureLLVMDecl("@llvm."+name+".f64", "double @llvm."+name+".f64(double)")
		r := l.b.FreshReg()
		l.b.Emit("%s = call double @llvm.%s.f64(double %s)", r, name, arg)
		return r
	}
	halfEven := call("roundeven", d)
	halfUp := call("round", d) // ties away from zero
	floor := call("floor", d)
	ceil := call("ceil", d)
	trunc := call("trunc", d)
	// HalfDown: ties toward zero — the truncation on an exact .5, else
	// the nearest (x - trunc(x) is exact in binary floating point).
	frac := l.b.FreshReg()
	l.b.Emit("%s = fsub double %s, %s", frac, d, trunc)
	absFrac := call("fabs", frac)
	isHalf := l.b.FreshReg()
	l.b.Emit("%s = fcmp oeq double %s, 5.000000e-01", isHalf, absFrac)
	halfDown := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, double %s, double %s", halfDown, isHalf, trunc, halfUp)
	// AwayFromZero: floor below zero, ceiling above.
	neg := l.b.FreshReg()
	l.b.Emit("%s = fcmp olt double %s, 0.000000e+00", neg, d)
	away := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, double %s, double %s", away, neg, floor, ceil)

	byMode := []string{halfEven, halfUp, halfDown, floor, ceil, trunc, away}
	r := away
	for i := len(byMode) - 2; i >= 0; i-- {
		is := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", is, mode, i)
		sel := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, double %s, double %s", sel, is, byMode[i], r)
		r = sel
	}
	// -2^63 <= r < 2^63, else RangeOverflow (the conversion would be
	// poison).
	geLo := l.b.FreshReg()
	l.b.Emit("%s = fcmp oge double %s, 0xC3E0000000000000", geLo, r)
	ltHi := l.b.FreshReg()
	l.b.Emit("%s = fcmp olt double %s, 0x43E0000000000000", ltHi, r)
	fits := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", fits, geLo, ltHi)
	okL := l.b.FreshLabel("round_fits")
	ovfL := l.b.FreshLabel("round_overflow")
	// a float rounded into the 64-bit word: a float binding (7.2, Keep)
	l.checkBranch(facts.CheckFloat, fits, true, okL, ovfL, panicWith("RangeOverflow"))
	l.b.StartBlock(okL)
	out := l.b.FreshReg()
	l.b.Emit("%s = fptosi double %s to i64", out, r)
	return value{reg: out, ty: "i64"}
}

// lowerRoundTo lowers `round(x, to = T, mode = m)` (R-02-CONV-8, finding
// #431): x rounded in mode m to the precision of the real type T, then
// bound to T (RangeOverflow outside T's range). Delta narrowing rounds
// to a multiple of the scale ratio (runtime decimal_round_step) and
// divides exactly; widening and integer sources are exact (the checker
// rejects a delta <-> digits crossing, R-02-FLOAT-DELTA-CONV-2). To a
// digits 1..6 T the value is rounded to binary32 in mode m (finding
// #606); to a wider T the rounding is the bound check alone.
func (l *lowerer) lowerRoundTo(x *parse.CallExpr) (value, bool) {
	var valE, toE, modeE parse.Expr
	for i, a := range x.Args {
		switch {
		case a.Name.Name == "to":
			toE = a.Value
		case a.Name.Name == "mode":
			modeE = a.Value
		case a.Name.Name == "x" || (a.Name.Name == "" && i == 0):
			valE = a.Value
		case a.Name.Name == "":
			modeE = a.Value
		}
	}
	if toE == nil || valE == nil || modeE == nil {
		return value{}, false
	}
	dst := l.cr.TypeOf[x]
	if dst == nil || (dst.Kind != check.TkDecimal && dst.Kind != check.TkReal) {
		panic("lowerRoundTo: round(x, to = T, mode) with a non-real T (the checker rejects it)")
	}
	if f, ok := l.cr.RoundFolds[x]; ok && dst.Kind == check.TkReal {
		// a static operand rounded once from its exact value (finding #2925)
		v := value{reg: fmt.Sprintf("0x%016X", math.Float64bits(f)), ty: "double"}
		l.emitFloatBoundCheckNamed(v.reg, dst, "RangeOverflow")
		return v, true
	}
	if bin, ok := valE.(*parse.BinaryExpr); ok && dst.Kind == check.TkDecimal && bin.Op == scan.STARSTAR && isExactDecimalLHS(l.cr, bin.Left) {
		// R-00-REALPOW-1: the exact power of a delta base, rounded once
		n, ok := deltaPowExponent(bin.Right)
		if !ok {
			panic("lowerRoundTo: delta `**` without a non-negative integer-literal exponent (the checker rejects it)")
		}
		bt := l.cr.TypeOf[bin.Left]
		base := l.lowerExprMaybeDelta(bin.Left, bt) // a literal base takes the delta scale (#314)
		mode := l.widenIntTypedI64(l.lowerExprV(modeE), nil)
		return l.emitDeltaPowRounded(coerce(l.b, base, "i128"), bt.DecScale, n, dst, mode), true
	}
	if bin, ok := valE.(*parse.BinaryExpr); ok && dst.Kind == check.TkDecimal && (bin.Op == scan.STAR || bin.Op == scan.SLASH) {
		if ctx := l.deltaContextFor(bin.Left, bin.Right); ctx != nil {
			lhs := l.lowerExprMaybeDelta(bin.Left, ctx)
			rhs := l.lowerExprMaybeDelta(bin.Right, ctx)
			mode := l.widenIntTypedI64(l.lowerExprV(modeE), nil)
			return l.emitDeltaMulDivRounded(bin.Op, coerce(l.b, lhs, "i128"), coerce(l.b, rhs, "i128"), ctx.DecScale, dst, mode), true
		}
	}
	src := l.exprTypeInfo(valE)
	v := l.lowerExprV(valE)
	mode := l.widenIntTypedI64(l.lowerExprV(modeE), nil)
	return l.roundToV(v, src, dst, mode), true
}

// roundToV is `round(x, to = T, mode = m)` on the value v of x (type
// src) and the mode's ordinal, x not a fused delta product, quotient or
// power (lowerRoundTo's value core, shared by both paths).
func (l *lowerer) roundToV(v value, src, dst *check.TypeInfo, mode string) value {
	switch {
	case dst.Kind == check.TkDecimal && isExactReal(src) && src.DecScale > dst.DecScale:
		factor := pow10Decimal(src.DecScale - dst.DecScale)
		w := l.emitRoundedDivision128(coerce(l.b, v, "i128"), factor, true, mode)
		l.emitDeltaRangeCheckNamed(w, dst, "RangeOverflow")
		return value{reg: w, ty: "i128"}
	}
	if conv, ok := l.lowerDeltaConversion(v, src, dst); ok {
		return conv
	}
	target := ir.LLVMType(dst)
	if v.ty != target {
		v = value{reg: coerce(l.b, v, target), ty: target}
	}
	if check.IsSingle(dst) && target == "double" {
		// A digits 1..6 T is binary32: round once, in mode m, to the
		// nearest binary32 value on m's side (finding #606).
		v = value{reg: l.emitRoundSingleMode(v.reg, mode), ty: "double"}
	}
	if dst.Kind == check.TkReal && target == "double" {
		l.emitFloatBoundCheckNamed(v.reg, dst, "RangeOverflow")
		if check.IsApproximate(dst) && dst.HardwareName == "" {
			v.reg = l.normalizeRealZero(v.reg, v.ty)
		}
	}
	return v
}

// emitDeltaMulDivRounded lowers `round(a * b, to = T, mode = m)` and
// `round(a / b, to = T, mode = m)` on two delta operands of scale K
// (R-02-DELTA-3, finding #692): the exact product or quotient is
// rounded once, in mode m, to T's scale Kt and range-checked to T.
//
// The exact result in T's units is N / D (i256): `*` gives
// a*b*10^(Kt-2K), `/` gives a*10^Kt / b. With D made positive, the
// truncated quotient q and the remainder class (zero, below half, half,
// above half) decide the rounding; they are folded into one decimal
// digit, x = 10*q + sign*{0,1,5,9}, which rounds in mode m to a multiple
// of 10 exactly as N / D does (runtime decimal_round_step), then x / 10.
func (l *lowerer) emitDeltaMulDivRounded(op scan.TokenKind, lhs, rhs string, k int, dst *check.TypeInfo, mode string) value {
	kt := dst.DecScale
	emit := func(format string, args ...any) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = "+format, append([]any{r}, args...)...)
		return r
	}
	if op == scan.SLASH {
		l.emitDivZeroCheck(rhs, "i128")
	}
	a := emit("sext i128 %s to i256", lhs)
	b := emit("sext i128 %s to i256", rhs)
	var n, d string
	switch op {
	case scan.STAR:
		n = emit("mul i256 %s, %s", a, b)
		if e := kt - 2*k; e >= 0 {
			n = emit("mul i256 %s, %s", n, pow10Decimal(e))
			d = emit("add i256 0, 1")
		} else {
			d = emit("add i256 0, %s", pow10Decimal(-e))
		}
	default:
		n = emit("mul i256 %s, %s", a, pow10Decimal(kt))
		d = b
	}
	return l.emitDeltaRoundedQuotient(n, d, "i256", dst, mode)
}

// emitDeltaRoundedQuotient rounds the exact N / D (integers of width w,
// D != 0) once, in mode m, to T's units and range-checks the result to T
// (the shared tail of emitDeltaMulDivRounded and emitDeltaPowRounded).
func (l *lowerer) emitDeltaRoundedQuotient(n, d, w string, dst *check.TypeInfo, mode string) value {
	q := l.emitRoundedDivision(n, d, w, mode)
	x128 := l.emitFitI128(q, w)
	l.emitDeltaRangeCheckNamed(x128, dst, "RangeOverflow")
	return value{reg: x128, ty: "i128"}
}

// emitRoundedDivision returns N / D (integers of width w, D != 0) rounded
// once, in the mode held by the i64 register mode, to a whole number of
// width w. The magnitude is divided exactly; the runtime's decimal_round_up
// decides the one-unit growth from the parity of the quotient, the sign and
// the class of the remainder (zero, below half, half, above half), so the
// rounding is exact at every width (finding #1671). w must hold |N|.
func (l *lowerer) emitRoundedDivision(n, d, w, mode string) string {
	emit := func(format string, args ...any) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = "+strings.ReplaceAll(format, "iW", w), append([]any{r}, args...)...)
		return r
	}
	dNeg := emit("icmp slt iW %s, 0", d)
	nFlip := emit("sub iW 0, %s", n)
	dFlip := emit("sub iW 0, %s", d)
	n = emit("select i1 %s, iW %s, iW %s", dNeg, nFlip, n)
	d = emit("select i1 %s, iW %s, iW %s", dNeg, dFlip, d)
	neg := emit("icmp slt iW %s, 0", n)
	nAbs := emit("sub iW 0, %s", n)
	mag := emit("select i1 %s, iW %s, iW %s", neg, nAbs, n)
	q := emit("udiv iW %s, %s", mag, d)
	r := emit("urem iW %s, %s", mag, d)
	twice := emit("shl iW %s, 1", r)
	isZero := emit("icmp eq iW %s, 0", r)
	isHalf := emit("icmp eq iW %s, %s", twice, d)
	isAbove := emit("icmp ugt iW %s, %s", twice, d)
	cls := emit("select i1 %s, i64 3, i64 1", isAbove)
	cls = emit("select i1 %s, i64 2, i64 %s", isHalf, cls)
	cls = emit("select i1 %s, i64 0, i64 %s", isZero, cls)
	odd := emit("and iW %s, 1", q)
	odd64 := emit("trunc iW %s to i64", odd)
	neg64 := emit("zext i1 %s to i64", neg)
	up := l.b.FreshReg()
	l.emitRTCallAssign(up, "i64 @brava_rt_decimal_round_up(i64 %s, i64 %s, i64 %s, i64 %s)", odd64, neg64, cls, mode)
	upW := emit("zext i64 %s to iW", up)
	grown := emit("add iW %s, %s", q, upW)
	grownNeg := emit("sub iW 0, %s", grown)
	return emit("select i1 %s, iW %s, iW %s", neg, grownNeg, grown)
}

// emitFitI128 narrows x (width w) to i128, RangeOverflow when it does not
// fit.
func (l *lowerer) emitFitI128(x, w string) string {
	x128 := l.b.FreshReg()
	l.b.Emit("%s = trunc %s %s to i128", x128, w, x)
	back := l.b.FreshReg()
	l.b.Emit("%s = sext i128 %s to %s", back, x128, w)
	fits := l.b.FreshReg()
	l.b.Emit("%s = icmp eq %s %s, %s", fits, w, back, x)
	fitsL := l.b.FreshLabel("delta_round_fits")
	ovfL := l.b.FreshLabel("delta_round_overflow")
	// the representation's limit (an intermediate past 128 bits)
	l.checkBranch(facts.CheckLimit, fits, true, fitsL, ovfL, panicWith("RangeOverflow"))
	l.b.StartBlock(fitsL)
	return x128
}

// emitRoundedDivision128 is emitRoundedDivision on an i128 numerator n and
// a divisor d (a decimal constant when dConst, else an i128 register),
// computed in 256 bits; the result is an i128, RangeOverflow if it does not
// fit.
func (l *lowerer) emitRoundedDivision128(n, d string, dConst bool, mode string) string {
	nw := l.b.FreshReg()
	l.b.Emit("%s = sext i128 %s to i256", nw, n)
	dw := l.b.FreshReg()
	if dConst {
		l.b.Emit("%s = add i256 0, %s", dw, d)
	} else {
		l.b.Emit("%s = sext i128 %s to i256", dw, d)
	}
	return l.emitFitI128(l.emitRoundedDivision(nw, dw, "i256", mode), "i256")
}

// emitMulChecked128 is a * b of two i128 values, RangeOverflow when the
// exact product does not fit.
func (l *lowerer) emitMulChecked128(a, b string) string {
	aw, bw, pw := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = sext i128 %s to i256", aw, a)
	l.b.Emit("%s = sext i128 %s to i256", bw, b)
	l.b.Emit("%s = mul i256 %s, %s", pw, aw, bw)
	return l.emitFitI128(pw, "i256")
}

// emitDeltaPowRounded lowers `round(base ** n, to = T, mode = m)` on a
// delta base of scale K (R-00-REALPOW-1): the exact power base^n has n·K
// places; in T's units (scale Kt) it is N / D with N = base^n · 10^(Kt-nK),
// D = 1 when Kt >= nK, else N = base^n, D = 10^(nK-Kt), computed exactly
// in an integer wide enough for any i128 base (the checker's
// E_INTEGER_CEILING bounds the declared case below 2^255).
func (l *lowerer) emitDeltaPowRounded(base string, k int, n int64, dst *check.TypeInfo, mode string) value {
	e := int64(dst.DecScale) - n*int64(k)
	// The width holds N exactly for any i128 base (128·n bits, times
	// 10^Kt < 2^128) and the divisor 10^-e.
	bits := int64(512)
	if b := 128*n + 192; b > bits { // any i128 base: an unbound intermediate is not range-limited
		bits = (b + 63) / 64 * 64
	}
	if e < 0 {
		if need := (-e*3322)/1000 + 72; need > bits {
			bits = (need + 63) / 64 * 64
		}
	}
	w := fmt.Sprintf("i%d", bits)
	emit := func(format string, args ...any) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = "+strings.ReplaceAll(format, "iW", w), append([]any{r}, args...)...)
		return r
	}
	b := emit("sext i128 %s to iW", base)
	acc := emit("add iW 0, 1")
	for i := int64(0); i < n; i++ {
		acc = emit("mul iW %s, %s", acc, b)
	}
	var d string
	if e >= 0 {
		acc = emit("mul iW %s, %s", acc, pow10Decimal(int(e)))
		d = emit("add iW 0, 1")
	} else {
		d = emit("add iW 0, %s", pow10Decimal(int(-e)))
	}
	return l.emitDeltaRoundedQuotient(acc, d, w, dst, mode)
}
