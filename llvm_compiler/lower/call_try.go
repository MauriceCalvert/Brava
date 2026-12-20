package lower

import (
	"fmt"
	"math"
	"strconv"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// lowerTryCall lowers the total narrowing `T'try(x)` (R-02-ATTR-12) to
// the `{i1, T}` optional holding x in T when it lies in T, else NONE:
//
//   - an integer range T, a glyph subset of CodePoint, or an enumeration
//     subset from a parent member: a test against T's bounds (ordinals
//     for an enumeration subset) and its holes;
//   - `Position(xs)'try(n)`: 1 <= n <= count(xs) (R-02-POS-3, #466);
//   - a digits T: the exact conversion to binary64, NONE for NaN, +-inf
//     and values outside T'first..T'last, -0.0 stored as +0.0
//     (R-16-EXT-3, R-02-FLOAT-ZERO-1);
//   - a delta T: the exact scaling to T's i128 storage, NONE on overflow
//     or outside T's range;
//   - a glyph enumeration from a CodePoint: the member whose glyph it is
//     (R-02-GLYPH-6), then the window of a subset.
//
// The checker types the call `@T` and rejects every other target and
// every source with no exact conversion T(x).
func (l *lowerer) lowerTryCall(x *parse.CallExpr) (value, bool) {
	a := check.TryAttrCall(x)
	if a == nil || len(x.Args) != 1 {
		return value{}, false
	}
	optTI := l.cr.TypeOf[x]
	if optTI == nil || optTI.Kind != check.TkRef || optTI.Elem == nil {
		panic("lowerTryCall: 'try call without an @T type from the checker")
	}
	optTy := ir.LLVMType(optTI)
	elem := optTI.Elem
	argE := x.Args[0].Value
	argTI := l.exprTypeInfo(argE)
	if cv := check.ExactConversionOf(l.cr, argE); cv != nil && cv.Kind == check.ExactTry {
		return l.exactTryV(l.lowerExprV(argE), cv, optTy), true // `T'try(x to U)` (R-02-UNIT-10)
	}

	if check.PositionTypeCall(a.X) == nil {
		switch {
		case elem.Kind == check.TkReal:
			return l.lowerTryReal(argE, argTI, elem, optTy), true
		case elem.Kind == check.TkDecimal:
			return l.lowerTryDelta(argE, argTI, elem, optTy), true
		case elem.Kind == check.TkChar && !elem.CharSubset:
			// CodePoint'try(c): every CodePoint is a member.
			v := l.lowerExprV(argE)
			return l.buildOptional(optTy, "true", l.widenIntTypedI64(v, argTI), "i64", ir.LLVMType(elem)), true
		case elem.Kind == check.TkEnum && argTI != nil && argTI.Kind == check.TkChar:
			return l.lowerTryGlyph(argE, argTI, elem, optTy), true
		}
	}

	if pcall := check.PositionTypeCall(a.X); pcall == nil {
		// An integer range target, of any representation: the source's
		// exact value (a word or an unsigned 128-bit source read unsigned)
		// against the target's exact bounds, at 136 bits (FX14: a Byte,
		// word or 128-bit target was refused, and an unsigned 128-bit
		// source past the signed word read negative and fit).
		if l.tryExact(argE, argTI, elem) {
			return l.tryExactV(l.lowerExprV(argE), argE, argTI, elem, optTy), true
		}
	}
	v := l.lowerExprV(argE)
	xs := ""
	if pc := check.PositionTypeCall(a.X); pc != nil {
		xs = coerce(l.b, l.lowerExprV(pc.Args[0].Value), "ptr")
	}
	return l.tryWindowV(v, argTI, elem, optTy, xs), true
}

// tryExact reports a `T'try(x)` whose target or source is a word or a
// 128-bit range: decided on exact values (tryExactV).
func (l *lowerer) tryExact(argE parse.Expr, argTI, elem *check.TypeInfo) bool {
	_, _, ok := boundsI128(elem)
	return ok && (check.IsWord(elem) || check.IsWide(elem) || check.IsWord(argTI) || check.IsWide(argTI) || l.isWordExpr(argE))
}

// tryExactV is tryExact's `T'try(x)` on x's value v: the source's exact
// value (a word or an unsigned 128-bit source read unsigned) against the
// target's exact bounds, at 136 bits (FX14: a Byte, word or 128-bit target
// was refused, and an unsigned 128-bit source past the signed word read
// negative and fit). Shared by both paths.
func (l *lowerer) tryExactV(v value, argE parse.Expr, argTI, elem *check.TypeInfo, optTy string) value {
	lo, hi, _ := boundsI128(elem)
	unsigned := l.isWordExpr(argE) || check.IsWideUnsigned(argTI) || (v.ty == "i128" && l.regUnsigned(v.reg))
	if v.ty != "i128" && v.ty != "i64" && isIntType(v.ty) {
		// a narrow source widens by its own type's sign (Byte: zext)
		v = value{reg: l.widenIntTypedI64(v, argTI), ty: "i64"}
	}
	src := l.liftI128(v, unsigned)
	s136 := l.ext136(src, unsigned)
	ge, le, fits := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = icmp sge i136 %s, %s", ge, s136, lo.String())
	l.b.Emit("%s = icmp sle i136 %s, %s", le, s136, hi.String())
	l.b.Emit("%s = and i1 %s, %s", fits, ge, le)
	return l.buildOptional(optTy, fits, src, "i128", ir.LLVMType(elem))
}

// tryWindowV is `T'try(x)` of an integer range, a glyph subset, an
// enumeration subset (T's static bounds and holes) or `Position(xs)'try(n)`
// (xs's list, else ""), on x's value v of type argTI (lowerTryCall's
// window core, shared by both paths).
func (l *lowerer) tryWindowV(v value, argTI, elem *check.TypeInfo, optTy, xs string) value {
	return l.tryWindowVN(v, argTI, elem, optTy, xs, "")
}

// tryWindowVN is tryWindowV; a non-empty n is xs's length, already read (a
// list a loop holds: its pinned length word, oirEmitter.pins), so the
// window reads no header.
func (l *lowerer) tryWindowVN(v value, argTI, elem *check.TypeInfo, optTy, xs, n string) value {
	elemTy := ir.LLVMType(elem)
	wide := v.ty == "i128"
	cmpTy := "i64"
	var reg string
	if wide {
		cmpTy, reg = "i128", v.reg
	} else {
		reg = l.widenIntTypedI64(v, argTI)
	}

	var loS, hiS string
	if xs != "" {
		if n == "" {
			n = l.seqCount(xs)
		}
		loS, hiS = "1", n
		if !wide {
			// 1 <= x <= n as the one unsigned test x - 1 < n (a length is
			// never negative; an x of i64's least value wraps to its
			// greatest, outside): the very test, on the very slot index,
			// an element access at the position makes, so the access's
			// own bounds check folds into this one
			idx, fits := l.b.FreshReg(), l.b.FreshReg()
			l.b.Emit("%s = sub i64 %s, 1", idx, reg)
			l.b.Emit("%s = icmp ult i64 %s, %s", fits, idx, n)
			return l.buildOptional(optTy, fits, reg, cmpTy, elemTy)
		}
		if wide {
			n128 := l.b.FreshReg()
			l.b.Emit("%s = sext i64 %s to i128", n128, n)
			hiS = n128
		}
	} else {
		lo, hi, ok := boundsOf(elem)
		if !ok {
			panic("lowerTryCall: 'try target has no static bounds")
		}
		loS, hiS = strconv.FormatInt(lo, 10), strconv.FormatInt(hi, 10)
	}
	fits := l.emitInWindow(reg, cmpTy, loS, hiS)
	// Holes of a glyph subset (#431) or of an enumeration subset (#470).
	fits = l.emitCharHoleGuard(fits, reg, cmpTy, elem)
	return l.buildOptional(optTy, fits, reg, cmpTy, elemTy)
}

// emitInWindow is the i1 lo <= reg <= hi (signed, at cmpTy).
func (l *lowerer) emitInWindow(reg, cmpTy, loS, hiS string) string {
	geLo := l.b.FreshReg()
	l.b.Emit("%s = icmp sge %s %s, %s", geLo, cmpTy, reg, loS)
	leHi := l.b.FreshReg()
	l.b.Emit("%s = icmp sle %s %s, %s", leHi, cmpTy, reg, hiS)
	fits := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", fits, geLo, leHi)
	return fits
}

// buildOptional packs fits and the payload reg (of type regTy, narrowed
// to elemTy when they differ) into the optTy optional.
func (l *lowerer) buildOptional(optTy, fits, reg, regTy, elemTy string) value {
	payload := reg
	if elemTy != regTy {
		payload = l.b.FreshReg()
		l.b.Emit("%s = trunc %s %s to %s", payload, regTy, reg, elemTy)
	}
	o1 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s zeroinitializer, i1 %s, 0", o1, optTy, fits)
	o2 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s %s, %s %s, 1", o2, optTy, o1, elemTy, payload)
	return value{reg: o2, ty: optTy}
}

// normalizeRealZero implements R-02-FLOAT-ZERO-1 at a floating binding.
// Adding positive zero in round-to-nearest changes only negative zero.
func (l *lowerer) normalizeRealZero(reg, ty string) string {
	norm := l.b.FreshReg()
	l.b.Emit("%s = fadd %s %s, 0.0", norm, ty, reg)
	return norm
}

// lowerTryReal lowers T'try(x) for a digits T (or a raw Hardware float
// target): the exact conversion to binary64, then NONE for NaN, +-inf
// and values outside T's declared range; -0.0 becomes +0.0.
func (l *lowerer) lowerTryReal(argE parse.Expr, argTI, elem *check.TypeInfo, optTy string) value {
	v := l.lowerExprV(argE)
	var dbl string
	switch {
	case v.ty == "double":
		dbl = v.reg
	case v.ty == "float":
		dbl = l.b.FreshReg()
		l.b.Emit("%s = fpext float %s to double", dbl, v.reg)
	case v.ty == "i128":
		dbl = l.b.FreshReg()
		l.b.Emit("%s = sitofp i128 %s to double", dbl, v.reg)
	case isIntType(v.ty):
		w := l.widenIntTypedI64(v, argTI)
		dbl = l.b.FreshReg()
		l.b.Emit("%s = sitofp i64 %s to double", dbl, w)
	default:
		panic(fmt.Sprintf("lowerTryReal: source of LLVM type %q (the checker admits integers and digits values)", v.ty))
	}
	// Finite: x - x is 0.0 for a finite x and NaN for NaN and +-inf.
	diff := l.b.FreshReg()
	l.b.Emit("%s = fsub double %s, %s", diff, dbl, dbl)
	fits := l.b.FreshReg()
	l.b.Emit("%s = fcmp ord double %s, 0.0", fits, diff)
	if elem.HasRealBounds {
		ge := l.b.FreshReg()
		l.b.Emit("%s = fcmp oge double %s, 0x%016X", ge, dbl, math.Float64bits(elem.RealLow))
		le := l.b.FreshReg()
		l.b.Emit("%s = fcmp ole double %s, 0x%016X", le, dbl, math.Float64bits(elem.RealHigh))
		in := l.b.FreshReg()
		l.b.Emit("%s = and i1 %s, %s", in, ge, le)
		f2 := l.b.FreshReg()
		l.b.Emit("%s = and i1 %s, %s", f2, fits, in)
		fits = f2
	}
	norm := l.normalizeRealZero(dbl, "double")
	elemTy := ir.LLVMType(elem)
	payload := norm
	if elemTy == "float" {
		payload = l.b.FreshReg()
		l.b.Emit("%s = fptrunc double %s to float", payload, norm)
	}
	return l.buildOptional(optTy, fits, payload, elemTy, elemTy)
}

// lowerTryDelta lowers T'try(x) for a delta T: an integer or a delta of
// no greater scale is scaled exactly to T's i128 storage (an overflow of
// 128 bits is NONE), then tested against T's range.
func (l *lowerer) lowerTryDelta(argE parse.Expr, argTI, elem *check.TypeInfo, optTy string) value {
	if argTI != nil && argTI.Kind == check.TkReal {
		// A real literal (`Price'try(1.25)`): the static scaled value.
		if v, ok := l.tryDeltaLiteralConvert(argE, elem); ok {
			fits := l.emitDeltaInRange(v.reg, elem)
			return l.buildOptional(optTy, fits, v.reg, "i128", "i128")
		}
		panic("lowerTryDelta: a digits source (the checker rejects delta <-> digits)")
	}
	v := l.lowerExprV(argE)
	srcScale := 0
	var wide string
	switch {
	case argTI != nil && argTI.Kind == check.TkDecimal:
		srcScale = argTI.DecScale
		wide = v.reg
	case v.ty == "i128":
		wide = v.reg
	case l.isWordExpr(argE):
		wide = l.liftI128(v, true) // a word reads unsigned (FX14)
	case isIntType(v.ty):
		w := l.widenIntTypedI64(v, argTI)
		wide = l.b.FreshReg()
		l.b.Emit("%s = sext i64 %s to i128", wide, w)
	default:
		panic(fmt.Sprintf("lowerTryDelta: source of LLVM type %q", v.ty))
	}
	srcNonNeg := "true"
	if v.ty == "i128" && (check.IsWideUnsigned(argTI) || l.regUnsigned(v.reg)) {
		// An unsigned 128-bit value past the signed word is above every
		// delta's range: NONE (FX14: it read negative).
		srcNonNeg = l.b.FreshReg()
		l.b.Emit("%s = icmp sge i128 %s, 0", srcNonNeg, wide)
	}
	if elem.DecScale < srcScale {
		panic("lowerTryDelta: a delta narrowing (the checker rejects it, R-02-CONV-7)")
	}
	scaled, noOv := wide, "true"
	if k := elem.DecScale - srcScale; k > 0 {
		l.ensureExtern("@llvm.smul.with.overflow.i128")
		pair := l.b.FreshReg()
		l.b.Emit("%s = call {i128, i1} @llvm.smul.with.overflow.i128(i128 %s, i128 %s)", pair, wide, pow10Decimal(k))
		scaled = l.b.FreshReg()
		l.b.Emit("%s = extractvalue {i128, i1} %s, 0", scaled, pair)
		ov := l.b.FreshReg()
		l.b.Emit("%s = extractvalue {i128, i1} %s, 1", ov, pair)
		noOv = l.b.FreshReg()
		l.b.Emit("%s = xor i1 %s, true", noOv, ov)
	}
	fits := l.emitDeltaInRange(scaled, elem)
	f2 := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", f2, fits, noOv)
	f3 := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", f3, f2, srcNonNeg)
	return l.buildOptional(optTy, f3, scaled, "i128", "i128")
}

// emitDeltaInRange is the i1 "the i128 storage value reg lies in the
// delta type ti's declared range".
func (l *lowerer) emitDeltaInRange(reg string, ti *check.TypeInfo) string {
	if !ti.HasRealBounds {
		return "true"
	}
	return l.emitInWindow(reg, "i128",
		decimalBoundI128(ti, false),
		decimalBoundI128(ti, true))
}

// lowerTryGlyph lowers T'try(c) for a glyph enumeration T and a
// CodePoint c (R-02-GLYPH-6): the ordinal of the member whose glyph (a
// code enumeration: whose number) is c, NONE when there is none; for a
// subset of a glyph enumeration, also NONE outside its window or in a
// hole (R-02-SUBSET-2).
func (l *lowerer) lowerTryGlyph(argE parse.Expr, argTI, elem *check.TypeInfo, optTy string) value {
	v := l.lowerExprV(argE)
	c := l.widenIntTypedI64(v, argTI)
	found, ord := "false", "0"
	for i := range elem.EnumNames {
		code := int64(-1) // no glyph: no CodePoint reaches it
		switch {
		case elem.EnumCodes != nil && i < len(elem.EnumCodes):
			code = elem.EnumCodes[i]
		case i < len(elem.EnumGlyphs) && elem.EnumGlyphs[i] != "":
			code = int64([]rune(elem.EnumGlyphs[i])[0])
		}
		if code < 0 {
			continue
		}
		if elem.EnumSubset && (int64(i) < elem.Low || int64(i) > elem.High || isHole(elem, int64(i))) {
			continue
		}
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", eq, c, code)
		o := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", o, eq, i, ord)
		f := l.b.FreshReg()
		l.b.Emit("%s = or i1 %s, %s", f, found, eq)
		found, ord = f, o
	}
	return l.buildOptional(optTy, found, ord, "i64", ir.LLVMType(elem))
}

// isHole reports whether ordinal n is an excluded member of the
// enumeration subset ti.
func isHole(ti *check.TypeInfo, n int64) bool {
	for _, h := range ti.CharHoles {
		if h == n {
			return true
		}
	}
	return false
}
