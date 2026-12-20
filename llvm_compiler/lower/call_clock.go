package lower

import (
	"bravac/check"
	"bravac/lower/facts"
	"bravac/parse"
)

// Finding #521 — Time's `from_seconds(x: T: Numeric, mode: Rounding)`
// (§17.14.1, R-17-CLOCK-10): a fractional number of seconds converts to a
// Duration only with a named rounding (R-02-CONV-8). The declaration in
// clock.brava is a typing surface; the call is lowered here at x's own
// type, as `round` is (call_round.go):
//
//   - an integer x is exact: x * 10**6;
//   - a delta x (an i128 count of 10**-K) is exact for K <= 6 and rounds
//     the sub-microsecond digits in `mode` for K > 6;
//   - a digits x splits into its whole seconds (exact) and its fraction,
//     whose microseconds are rounded in `mode`.
//
// The result is bound through Time's `microseconds(n)`. A negative x, or a
// count past the microsecond span, fails the declared precondition
// (`x >= 0 and x * 1_000_000 <= MICROSECOND_SPAN`): AssertError.

const clockMicrosecondSpan = "315537898600000000"

// isClockFromSecondsCallee reports whether x calls Time's from_seconds,
// bare or qualified.
func (l *lowerer) isClockFromSecondsCallee(x *parse.CallExpr) bool {
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		if fn.Name.Name != "from_seconds" {
			return false
		}
		sym := l.cr.Refs[fn]
		if sym == nil || sym.Kind != check.SymFunction {
			return false
		}
		if check.IsPackageMember(sym, "Time") {
			return true
		}
		for _, o := range sym.Overloads {
			if check.IsPackageMember(o, "Time") {
				return true
			}
		}
	case *parse.MemberExpr:
		if fn.Member.Name != "from_seconds" {
			return false
		}
		obj, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return false
		}
		sym := l.cr.Refs[obj]
		return sym != nil && sym.Kind == check.SymPackage && (sym.Name == "Time" || obj.Name.Name == "Time")
	}
	return false
}

func (l *lowerer) lowerClockFromSecondsCall(x *parse.CallExpr) (value, bool) {
	if !l.isClockFromSecondsCallee(x) {
		return value{}, false
	}
	var valE, modeE parse.Expr
	for i, a := range x.Args {
		switch {
		case a.Name.Name == "x" || (a.Name.Name == "" && i == 0):
			valE = a.Value
		case a.Name.Name == "mode" || (a.Name.Name == "" && i == 1):
			modeE = a.Value
		}
	}
	if valE == nil || modeE == nil || len(x.Args) != 2 {
		panic("lowerClockFromSecondsCall: Time.from_seconds takes x and mode (the checker rejects any other shape)")
	}
	usFn, ok := l.knownFuncs["Duration_microseconds"]
	if !ok || usFn.mangled == "" {
		panic("lowerClockFromSecondsCall: Time.microseconds is not linked")
	}
	ti := l.exprTypeInfo(valE)
	v := l.lowerExprV(valE)
	mode := l.widenIntTypedI64(l.lowerExprV(modeE), nil)

	// precondition branches to an AssertError panic unless ok holds.
	precondition := func(ok string) {
		goL := l.b.FreshLabel("from_seconds_ok")
		badL := l.b.FreshLabel("from_seconds_require")
		l.checkBranch(facts.CheckRequire, ok, true, goL, badL, panicWith("AssertError: from_seconds requires x >= 0 and x * 1_000_000 <= MICROSECOND_SPAN"))
		l.b.StartBlock(goL)
	}

	var us128 string
	switch {
	case isExactReal(ti):
		scaled := coerce(l.b, v, "i128")
		nonNeg := l.b.FreshReg()
		l.b.Emit("%s = icmp sge i128 %s, 0", nonNeg, scaled)
		precondition(nonNeg)
		k := int(ti.DecScale)
		if k <= 6 {
			r := l.b.FreshReg()
			l.b.Emit("%s = mul i128 %s, %s", r, scaled, pow10Decimal(6-k))
			us128 = r
		} else {
			us128 = l.emitRoundedDivision128(scaled, pow10Decimal(k-6), true, mode)
		}
	case v.ty == "double" || v.ty == "float":
		d := coerce(l.b, v, "double")
		// 0 <= x < 9 * 10**12: the whole seconds, scaled to microseconds,
		// fit 64 bits (the span check below bounds the sum).
		nonNeg := l.b.FreshReg()
		l.b.Emit("%s = fcmp oge double %s, 0.000000e+00", nonNeg, d)
		small := l.b.FreshReg()
		l.b.Emit("%s = fcmp olt double %s, 9.000000000000000e+12", small, d)
		both := l.b.FreshReg()
		l.b.Emit("%s = and i1 %s, %s", both, nonNeg, small)
		precondition(both)
		l.ensureLLVMDecl("@llvm.trunc.f64", "double @llvm.trunc.f64(double)")
		whole := l.b.FreshReg()
		l.b.Emit("%s = call double @llvm.trunc.f64(double %s)", whole, d)
		frac := l.b.FreshReg()
		l.b.Emit("%s = fsub double %s, %s", frac, d, whole)
		fracUs := l.b.FreshReg()
		l.b.Emit("%s = fmul double %s, 1.000000000e+06", fracUs, frac)
		part := l.emitFloatRound(fracUs, mode)
		wholeI := l.b.FreshReg()
		l.b.Emit("%s = fptosi double %s to i64", wholeI, whole)
		w128 := l.b.FreshReg()
		l.b.Emit("%s = sext i64 %s to i128", w128, wholeI)
		wUs := l.b.FreshReg()
		l.b.Emit("%s = mul i128 %s, 1000000", wUs, w128)
		p128 := l.b.FreshReg()
		l.b.Emit("%s = sext i64 %s to i128", p128, part.reg)
		sum := l.b.FreshReg()
		l.b.Emit("%s = add i128 %s, %s", sum, wUs, p128)
		us128 = sum
	default:
		n := coerce(l.b, v, "i128")
		if v.ty == "i64" || v.ty == "i32" || v.ty == "i16" || v.ty == "i8" {
			if !(ti != nil && check.IsWord(ti)) {
				n = coerce(l.b, value{reg: l.widenIntTypedI64(v, ti), ty: "i64"}, "i128")
			}
		}
		nonNeg := l.b.FreshReg()
		l.b.Emit("%s = icmp sge i128 %s, 0", nonNeg, n)
		precondition(nonNeg)
		r := l.b.FreshReg()
		l.b.Emit("%s = mul i128 %s, 1000000", r, n)
		us128 = r
	}
	inSpan := l.b.FreshReg()
	l.b.Emit("%s = icmp sle i128 %s, %s", inSpan, us128, clockMicrosecondSpan)
	precondition(inSpan)
	// microseconds(n: Integral) carries n at 128 bits (finding #563): the
	// whole span reaches it exactly.
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(i128 %s)", r, usFn.mangled, us128)
	return value{reg: r, ty: "ptr"}, true
}
