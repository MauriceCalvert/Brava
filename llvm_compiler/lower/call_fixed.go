package lower

import (
	"bravac/check"
	"bravac/parse"
)

// Finding #463 — `Format.fixed(value, places, mode)` (R-17-FORMAT-1).
//
// The stdlib declares `fixed(value: T: Numeric, places: DecimalPlaces,
// mode: Math.Rounding) return String` without a body; this arm lowers a
// call to the runtime formatters in runtime/fixed.brava:
//
//   - a `delta` value: brava_rt_decimal_fixed(limbs of |scaled|, sign, K, places, mode),
//     the i128 scaled value exact over its full width (#1761);
//   - an integer value: brava_rt_decimal_fixed(limbs of |v|, sign, 0, places, mode);
//   - a `digits` value: brava_rt_real_fixed(double, places, mode), an
//     exact binary-to-decimal conversion rounded once.
//
// `mode` is passed as the Math.Rounding ordinal (declaration order).

// isFormatFixedCallee reports whether x calls the stdlib Format.fixed,
// bare (`fixed(...)` after `use Format`) or qualified (`Format.fixed`).
func (l *lowerer) isFormatFixedCallee(x *parse.CallExpr) bool {
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		if fn.Name.Name != "fixed" {
			return false
		}
		sym := l.cr.Refs[fn]
		return sym != nil && sym.Kind == check.SymFunction && check.IsPackageMember(sym, "Format")
	case *parse.MemberExpr:
		if fn.Member.Name != "fixed" {
			return false
		}
		obj, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return false
		}
		sym := l.cr.Refs[obj]
		if sym == nil || sym.Kind != check.SymPackage {
			return false
		}
		name := sym.Name
		if name == "" {
			name = obj.Name.Name
		}
		return name == "Format"
	}
	return false
}

// fixedArgs orders the three arguments by parameter name, so the named
// form `fixed(value = x, places = 2, mode = HalfEven)` lowers too.
func fixedArgs(x *parse.CallExpr) (value, places, mode parse.Expr, ok bool) {
	if len(x.Args) != 3 {
		return nil, nil, nil, false
	}
	slots := [3]parse.Expr{}
	for i, a := range x.Args {
		idx := i
		switch a.Name.Name {
		case "":
		case "value":
			idx = 0
		case "places":
			idx = 1
		case "mode":
			idx = 2
		default:
			return nil, nil, nil, false
		}
		if slots[idx] != nil {
			return nil, nil, nil, false
		}
		slots[idx] = a.Value
	}
	return slots[0], slots[1], slots[2], true
}

func (l *lowerer) lowerFormatFixedCall(x *parse.CallExpr) (value, bool) {
	if !l.isFormatFixedCallee(x) {
		return value{}, false
	}
	valE, placesE, modeE, ok := fixedArgs(x)
	if !ok {
		panic("lowerFormatFixedCall: Format.fixed takes value, places and mode")
	}
	ti := l.exprTypeInfo(valE)
	v := l.lowerExprV(valE)
	places := l.widenIntTypedI64(l.lowerExprV(placesE), l.exprTypeInfo(placesE))
	mode := l.widenIntTypedI64(l.lowerExprV(modeE), nil)
	return l.fixedV(ti, v, places, mode), true
}

// fixedArgIndex is the position in x.Args of each of fixed's value,
// places and mode (fixedArgs' order), for the OIR emitter's operands.
func fixedArgIndex(x *parse.CallExpr) ([3]int, bool) {
	var at [3]int
	if len(x.Args) != 3 {
		return at, false
	}
	seen := [3]bool{}
	for i, a := range x.Args {
		idx := i
		switch a.Name.Name {
		case "":
		case "value":
			idx = 0
		case "places":
			idx = 1
		case "mode":
			idx = 2
		default:
			return at, false
		}
		if seen[idx] {
			return at, false
		}
		seen[idx], at[idx] = true, i
	}
	return at, true
}

// fixedV is Format.fixed's value core (shared by both paths): v of type
// ti formatted with places decimals in mode (both on the word).
func (l *lowerer) fixedV(ti *check.TypeInfo, v value, places, mode string) value {
	var r string
	switch {
	case isExactReal(ti):
		r = l.emitDecimalFixed(coerce(l.b, v, "i128"), false, int64(ti.DecScale), places, mode)
	case v.ty == "double" || v.ty == "float":
		d := coerce(l.b, v, "double")
		r = l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_real_fixed(double %s, i64 %s, i64 %s)",
			d, places, mode)
	default:
		var wide string
		unsigned := false
		if v.ty == "i128" {
			wide = v.reg
			unsigned = check.IsWideUnsigned(ti) || l.regUnsigned(v.reg)
		} else {
			wide = l.b.FreshReg()
			l.b.Emit("%s = sext i64 %s to i128", wide, l.widenIntTypedI64(v, ti))
		}
		r = l.emitDecimalFixed(wide, unsigned, 0, places, mode)
	}
	return value{reg: r, ty: "ptr"}
}

// emitDecimalFixed calls the runtime's decimal_fixed on an i128 scaled
// value (an integer value: natural_k 0): its magnitude as four 32-bit
// limbs and its sign, so the formatting is exact over the full 128 bits
// (finding #1761). unsigned reads the register as an unsigned 128-bit
// value (a wide range past the signed word, #722): no sign.
func (l *lowerer) emitDecimalFixed(scaled string, unsigned bool, naturalK int64, places, mode string) string {
	emit := func(format string, args ...any) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = "+format, append([]any{r}, args...)...)
		return r
	}
	neg, mag := "", scaled
	if unsigned {
		neg = "0"
	} else {
		isNeg := emit("icmp slt i128 %s, 0", scaled)
		flipped := emit("sub i128 0, %s", scaled)
		mag = emit("select i1 %s, i128 %s, i128 %s", isNeg, flipped, scaled)
		neg = emit("zext i1 %s to i64", isNeg)
	}
	limb := func(shift int) string {
		sh := mag
		if shift > 0 {
			sh = emit("lshr i128 %s, %d", mag, shift)
		}
		t := emit("trunc i128 %s to i64", sh)
		return emit("and i64 %s, 4294967295", t)
	}
	w0, w1, w2, w3 := limb(0), limb(32), limb(64), limb(96)
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_decimal_fixed(i64 %s, i64 %s, i64 %s, i64 %s, i64 %s, i64 %d, i64 %s, i64 %s)",
		w3, w2, w1, w0, neg, naturalK, places, mode)
	return r
}

// widenToI64 brings an integer register to i64: sign-extended for a signed
// source (signedNarrowType), zero-extended otherwise (Byte, enum ordinals).
func (l *lowerer) widenIntTypedI64(v value, ti *check.TypeInfo) string {
	switch v.ty {
	case "i64":
		return v.reg
	case "i1", "i8", "i16", "i32":
		ext := "zext"
		if signedNarrowType(ti) {
			ext = "sext"
		}
		r := l.b.FreshReg()
		l.b.Emit("%s = %s %s %s to i64", r, ext, v.ty, v.reg)
		return r
	}
	return coerce(l.b, v, "i64")
}
