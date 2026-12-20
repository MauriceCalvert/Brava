package lower

import (
	"bravac/check"
	"bravac/lower/facts"
	"bravac/parse"
)

// lowerMathAbsMinMax lowers `Math.abs(x)`, `Math.min(a, b)` and
// `Math.max(a, b)` over one scalar type inline, exactly as the universe
// forms (§17.4): the generic Core bodies would otherwise reach an erased
// instance that carries a real or a 128-bit value in a pointer slot (FX14:
// `Math.min` of two digits values printed 0.0). ok is false for any other
// call or argument shape (a group, a String: the generic body).
func (l *lowerer) lowerMathAbsMinMax(x *parse.CallExpr) (value, bool) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return value{}, false
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	if ps := l.cr.Refs[obj]; ps == nil || ps.Kind != check.SymPackage || obj.Name.Name != "Math" {
		return value{}, false
	}
	name := mem.Member.Name
	switch name {
	case "abs", "min", "max":
	default:
		return value{}, false
	}
	for _, a := range x.Args {
		if a.Name.Name != "" || !scalarAbsMinMaxArg(l.cr.TypeOf[a.Value]) {
			return value{}, false
		}
	}
	args := make([]value, len(x.Args))
	for i, a := range x.Args {
		args[i] = l.lowerExprV(a.Value)
	}
	return l.lowerScalarAbsMinMax(x, name, args)
}

// scalarAbsMinMaxArg: a value lowerScalarAbsMinMax handles in a register
// (an integer range of any width, Byte, a delta, a digits value, a
// CodePoint or an enumeration ordinal).
func scalarAbsMinMaxArg(ti *check.TypeInfo) bool {
	if ti == nil || check.IsRangeValue(ti) {
		return false
	}
	switch ti.Kind {
	case check.TkRange, check.TkByte, check.TkIntegral, check.TkDecimal, check.TkReal,
		check.TkChar, check.TkEnum:
		return true
	}
	return false
}

// lowerScalarAbsMinMax lowers the universe `abs(x)`, `min(a, b)` and
// `max(a, b)` over one scalar type (an integer range, a delta's scaled
// i128, a digits double) inline (§17.4, R-06-STD-3: the result keeps the
// argument's type). `abs` of an integer is exact: computed at 136 bits and
// checked against the argument's type, so the absolute value of the
// smallest value of a signed range panics RangeOverflow (FX14: `sub`
// wrapped it to itself). An unsigned word or an unsigned wide range reads
// its register unsigned (finding #1148): abs is the value itself and
// min / max compare unsigned. Collection and Position forms are dispatched
// earlier; anything else reports ok=false and keeps the not-implemented
// path (finding #673).
func (l *lowerer) lowerScalarAbsMinMax(x *parse.CallExpr, name string, args []value) (value, bool) {
	switch name {
	case "abs":
		if len(args) != 1 {
			return value{}, false
		}
	case "min", "max":
		if len(args) != 2 || args[0].ty != args[1].ty {
			return value{}, false
		}
	default:
		return value{}, false
	}
	ty := args[0].ty
	isReal := ty == "double"
	if !isReal && !isIntType(ty) || ty == "i1" {
		return value{}, false
	}
	b := l.b
	unsigned := false
	for _, a := range x.Args {
		if l.isWordExpr(a.Value) || check.IsWideUnsigned(l.cr.TypeOf[a.Value]) {
			unsigned = true
		}
	}
	argTI := l.cr.TypeOf[x.Args[0].Value]
	if name == "abs" && (unsigned || isNonNegative(argTI)) {
		return args[0], true
	}
	if name == "abs" {
		v := args[0]
		if isReal {
			neg, cmp, r := b.FreshReg(), b.FreshReg(), b.FreshReg()
			b.Emit("%s = fneg double %s", neg, v.reg)
			b.Emit("%s = fcmp olt double %s, 0.0", cmp, v.reg)
			b.Emit("%s = select i1 %s, double %s, double %s", r, cmp, neg, v.reg)
			// checked where it is bound, its argument an intermediate
			// (R-02-FLOAT-INF, finding #2292)
			l.approxOpBindCheck(x, r, absLeaves(argTI, l.cr.TypeOf[x]), x.Args[0].Value)
			return value{reg: r, ty: ty}, true
		}
		if argTI != nil && argTI.Kind == check.TkDecimal {
			// A delta's scaled i128: the binding checks the declared range.
			neg, cmp, r := b.FreshReg(), b.FreshReg(), b.FreshReg()
			b.Emit("%s = sub i128 0, %s", neg, v.reg)
			b.Emit("%s = icmp slt i128 %s, 0", cmp, v.reg)
			b.Emit("%s = select i1 %s, i128 %s, i128 %s", r, cmp, neg, v.reg)
			if !l.intermediates[x] {
				// bound; an intermediate is checked where it is bound
				// (R-02-ARITH-5, finding #2292)
				l.emitDeltaRangeCheckNamed(r, argTI, "RangeOverflow")
			}
			return value{reg: r, ty: ty}, true
		}
		w := v.reg
		if v.ty != "i128" {
			w = l.liftI128(value{reg: l.widenIntTypedI64(v, argTI), ty: "i64"}, false)
		}
		e := l.ext136(w, false)
		neg, cmp, r := b.FreshReg(), b.FreshReg(), b.FreshReg()
		b.Emit("%s = sub i136 0, %s", neg, e)
		b.Emit("%s = icmp slt i136 %s, 0", cmp, e)
		b.Emit("%s = select i1 %s, i136 %s, i136 %s", r, cmp, neg, e)
		hi := "170141183460469231731687303715884105727"
		if v.ty != "i128" {
			hi = "9223372036854775807"
		}
		// Bound, the result is checked against the argument's type; an
		// intermediate (an operand, a quotient's argument) holds its exact
		// value and is checked only against its storage (R-02-ARITH-5,
		// finding #2292), where it is bound in turn.
		if _, h, ok := boundsI128(argTI); ok && !l.intermediates[x] {
			hi = h.String()
		}
		over := b.FreshReg()
		b.Emit("%s = icmp sgt i136 %s, %s", over, r, hi)
		bad := b.FreshLabel("abs_ov")
		ok := b.FreshLabel("abs_ok")
		l.checkBranch(facts.CheckRange, over, false, ok, bad, panicWith("RangeOverflow"))
		b.StartBlock(ok)
		t := b.FreshReg()
		b.Emit("%s = trunc i136 %s to %s", t, r, ty)
		return value{reg: t, ty: ty}, true
	}
	a, c := args[0], args[1]
	cmp, r := b.FreshReg(), b.FreshReg()
	op := "slt"
	if name == "max" {
		op = "sgt"
	}
	if isReal {
		b.Emit("%s = fcmp o%s double %s, %s", cmp, op[1:], c.reg, a.reg)
		b.Emit("%s = select i1 %s, %s %s, %s %s", r, cmp, ty, c.reg, ty, a.reg)
		// checked where it is bound when an argument is an intermediate
		// (R-02-FLOAT-INF, finding #2292)
		l.approxOpBindCheck(x, r, false, x.Args[0].Value, x.Args[1].Value)
		return value{reg: r, ty: ty}, true
	}
	if unsigned || ty == "i8" || ty == "i16" || ty == "i32" {
		// a value stored narrower than the word is a Byte, an
		// enumeration ordinal or a CodePoint: never negative (FX6)
		op = "u" + op[1:]
	}
	b.Emit("%s = icmp %s %s %s, %s", cmp, op, ty, c.reg, a.reg)
	b.Emit("%s = select i1 %s, %s %s, %s %s", r, cmp, ty, c.reg, ty, a.reg)
	return value{reg: r, ty: ty}, true
}

// isNonNegative: a type whose values are all >= 0 (abs is the identity).
func isNonNegative(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case check.TkByte, check.TkChar, check.TkEnum:
		return true
	case check.TkDecimal, check.TkReal:
		return false
	}
	if lo, _, ok := boundsI128(ti); ok {
		return lo.Sign() >= 0
	}
	return false
}
