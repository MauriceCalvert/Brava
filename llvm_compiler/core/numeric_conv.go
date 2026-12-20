package core

import (
	"fmt"
	"math"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// decimalUnitsExpr extracts the exact signed integer count of a decimal's
// units. Scaling by 10^places makes the subsequent conversion integral.
func decimalUnitsExpr(value T, places int) T {
	scale := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(places)), nil)
	scaled := ePrim("mul", value, eVal(valDec(scale, 0)))
	return ctor("prim", map[string]T{
		"op":   ctor("decInt", map[string]T{"places": num64(int64(places)), "m": "towardZero"}),
		"args": list([]T{scaled}),
	})
}

// numAncestor: sup is target or one of its declared ancestors (a value of
// `target` widens to it implicitly, R-02-SUBTYPE_ASSIGN-5).
func (t *translator) numAncestor(sup, ti *check.TypeInfo) bool {
	for a := ti; a != nil; a = a.Parent {
		if a == sup || (a.Kind == sup.Kind && t.nameOf(a) == t.nameOf(sup)) {
			return true
		}
	}
	return false
}

// convNumFn: `conv'S'T(x: S) return T is return roundDiv(x, 1)` for two decimal
// types of one scale. The exact division by one has the intermediate type of the
// scale, which fits any decimal type of it, and the result binding is the range
// check of the conversion `T(x)` (R-02-CONV-2), as `convFn` is for integer ranges.
func (t *translator) convNumFn(src, target *check.TypeInfo, at parse.Node) string {
	name := "conv'" + t.nameOf(src) + "'" + t.nameOf(target)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	body := ctor("prim", map[string]T{
		"op": ctor("roundDiv", map[string]T{"dividendPlaces": num64(int64(target.DecScale)), "divisorPlaces": num64(0),
			"places": num64(int64(target.DecScale)), "mode": "halfEven"}),
		"args": list([]T{eVar("x"), eVal(valDec(big.NewInt(1), 0))})})
	t.gen = append(t.gen, fn(name, []T{param("x", t.ty(src, at), false)}, t.ty(target, at), nil, nil, []T{sRet(body)}))
	return name
}

// intToFloat (run mode, R-02-CONV-3): `T(n)` of an integer-valued `n` of a bounded range type
// to a float type `T`, as a generated function over the exact arithmetic of the format: the
// sum of the powers of two of the set binary digits of |n|. Every partial sum and power is an
// integer below 2^p (p = 24 or 53 binary digits of the significand), which the format holds
// exactly, so each step is exact and the result is the nearest float, n itself; the result
// binding is the conversion's range check (R-02-CONV-2). An operand type whose values can
// pass 2^p has no such exact form, and is rejected.
func (t *translator) intToFloat(c *parse.CallExpr, arg parse.Expr, target *check.TypeInfo) (T, bool) {
	at := t.typeOf(arg)
	if at == nil || !isIntLike(at) {
		return nil, false
	}
	name, ok := t.intToFloatFn(c, at, target)
	if !ok {
		return bad, true
	}
	return eCall(name, []T{t.expr(arg)}), true
}

// intToFloatFn: the generated function converting an integer of the type at to target (see intToFloat); ok is false
// (the construct reported) when no exact form exists.
func (t *translator) intToFloatFn(c *parse.CallExpr, at, target *check.TypeInfo) (string, bool) {
	lo, hi, ok := intTypeBounds(at)
	if !ok {
		t.unsupported(c, "a conversion of an integer with no declared range to a float type")
		return "", false
	}
	single := digitsOf(target) <= 6
	p := uint(53)
	if single {
		p = 24
	}
	limit := new(big.Int).Lsh(big.NewInt(1), p)
	m := new(big.Int).Abs(lo)
	if h := new(big.Int).Abs(hi); h.Cmp(m) > 0 {
		m = h
	}
	if m.Cmp(limit) > 0 {
		t.unsupported(c, "a conversion to a float type of an integer type reaching past 2^%d (not exact in the format)", p)
		return "", false
	}
	nbits := m.BitLen()
	if nbits == 0 {
		nbits = 1
	}
	fmtName := "double"
	if single {
		fmtName = "single"
	}
	name := fmt.Sprintf("i2f'%s'%s'%d'%s", fmtName, m.String(), nbits, t.nameOf(target))
	if !t.genDone[name] {
		t.genDone[name] = true
		// the checker proves the source range inside the target's (R-02-CONV-2), so the
		// running sum, bounded by the integer's own bound, fits it; the power of two is the
		// largest weight read, 2^nbits
		bf, _ := new(big.Float).SetInt(m).Float64()
		bb := math.Float64bits(bf)
		inter := tyFloat("", digitsOf(target), bb|1<<63, bb)
		wb := math.Float64bits(math.Ldexp(1, nbits))
		weight := tyFloat("", digitsOf(target), wb|1<<63, wb)
		fl := func(v float64) T { return eVal(valFlt(single, math.Float64bits(v))) }
		zero, one, two := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1))), eVal(valInt(big.NewInt(2)))
		body := []T{
			sDecl("neg", tyBoolean, ePrim("lt", eVar("n"), zero)),
			sDecl("m", tyIntegral, eVar("n")),
			sCond(eVar("neg"), []T{sAssign("m", ePrim("neg", eVar("n")))}, nil),
			sDecl("r", inter, fl(0)),
			sDecl("w", weight, fl(1)),
			sDecl("i", tyIntegral, zero),
			sWhile(eVal(valBool(true)), nil, []T{
				sCond(ePrim("lt", eVal(valInt(big.NewInt(int64(nbits)))), ePrim("add", eVar("i"), one)), []T{sExit}, nil),
				sCond(ePrim("eq", ePrim("rem", eVar("m"), two), one), []T{sAssign("r", ePrim("add", eVar("r"), eVar("w")))}, nil),
				sAssign("w", ePrim("mul", eVar("w"), fl(2))),
				sAssign("m", ePrim("quot", eVar("m"), two)),
				sAssign("i", ePrim("add", eVar("i"), one)),
			}),
			sCond(eVar("neg"), []T{sAssign("r", ePrim("neg", eVar("r")))}, nil),
			sRet(eVar("r")),
		}
		t.gen = append(t.gen, fn(name, []T{param("n", tyIntegral, false)}, t.ty(target, c), nil, nil, body))
	}
	return name, true
}

// intToDecimal (run mode, R-02-CONV-3): `T(n)` of an integer-valued `n` of a bounded range type
// to a `delta` type `T` of scale `s`, as a generated function: the sum, in exact decimal
// arithmetic of `s` places, of the powers of two of the set binary digits of |n|. Decimal
// addition is exact whatever the size, and the result binding is the conversion's range check
// (R-02-CONV-2).
func (t *translator) intToDecimal(c *parse.CallExpr, arg parse.Expr, target *check.TypeInfo) (T, bool) {
	at := t.typeOf(arg)
	if at == nil || !isIntLike(at) {
		return nil, false
	}
	name, ok := t.intToDecimalFn(c, at, target)
	if !ok {
		return bad, true
	}
	return eCall(name, []T{t.expr(arg)}), true
}

// intToDecimalFn: the generated function converting an integer of the type at to target (see intToDecimal); ok is false
// (the construct reported) when no exact form exists.
func (t *translator) intToDecimalFn(c *parse.CallExpr, at, target *check.TypeInfo) (string, bool) {
	lo, hi, ok := intTypeBounds(at)
	if !ok {
		t.unsupported(c, "a conversion of an integer with no declared range to a decimal type")
		return "", false
	}
	m := maxBig(new(big.Int).Abs(lo), new(big.Int).Abs(hi))
	return t.intToDecimalBoundFn(m, target.DecScale, t.nameOf(target), t.ty(target, c)), true
}

func (t *translator) wholeDecimalFactor(e parse.Expr, typ *check.TypeInfo) (T, bool) {
	if typ.Kind != check.TkRange && typ.Kind != check.TkIntegral {
		return nil, false
	}
	bounds, ok := check.IntIntervalOf(t.cr, e)
	if !ok {
		return nil, false
	}
	if t.proof {
		return eConv(tyDecimal("", 0, bounds.Lo, bounds.Hi), t.expr(e), 0), true
	}
	m := maxBig(new(big.Int).Abs(bounds.Lo), new(big.Int).Abs(bounds.Hi))
	if m.BitLen() > 128 {
		return nil, false
	}
	return eCall(t.intToDecimalBoundFn(m, 0, "", nil), []T{t.expr(e)}), true
}

func (t *translator) intToDecimalBoundFn(m *big.Int, scale int, typeName string, result T) string {
	nbits := m.BitLen()
	if nbits == 0 {
		nbits = 1
	}
	unit := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(scale)), nil)
	name := fmt.Sprintf("i2d'%d'%s'%d'%s", scale, m.String(), nbits, typeName)
	if !t.genDone[name] {
		t.genDone[name] = true
		// The bit count is already fixed by the source domain. Emit one
		// step per bit so each partial exact sum retains its known bound.
		maximum := new(big.Int).Lsh(big.NewInt(1), uint(nbits))
		maximum.Sub(maximum, big.NewInt(1))
		bound := new(big.Int).Mul(maximum, unit)
		inter := tyDecimal("", scale, new(big.Int).Neg(bound), bound)
		if result == nil {
			result = inter
		}
		zero, one, two := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1))), eVal(valInt(big.NewInt(2)))
		body := []T{
			sDecl("neg", tyBoolean, ePrim("lt", eVar("n"), zero)),
			sDecl("m", tyIntegral, eVar("n")),
			sCond(eVar("neg"), []T{sAssign("m", ePrim("neg", eVar("m")))}, nil),
			sDecl("r", inter, eVal(valDec(big.NewInt(0), scale))),
		}
		for i := 0; i < nbits; i++ {
			weight := eVal(valDec(new(big.Int).Lsh(unit, uint(i)), scale))
			body = append(body,
				sCond(ePrim("eq", ePrim("rem", eVar("m"), two), one),
					[]T{sAssign("r", ePrim("add", eVar("r"), weight))}, nil),
				sAssign("m", ePrim("quot", eVar("m"), two)),
			)
		}
		body = append(body, sCond(eVar("neg"), []T{sAssign("r", ePrim("neg", eVar("r")))}, nil), sRet(eVar("r")))
		t.gen = append(t.gen, fn(name, []T{param("n", tyIntegral, false)}, result, nil, nil, body))
	}
	return name
}

// tryToReal (run mode, R-02-CONV-6): `T'try(n)` of an integer-valued `n` of a bounded range type to a
// `delta` or `digits` type T is NONE when n lies outside the integers T holds, else the conversion
// `T(n)` (R-02-CONV-3) as the present value: a generated function `try'S'T(n: Integral) return @T`
// compares n with the least and greatest integer of T's range and converts the rest.
func (t *translator) tryToReal(c *parse.CallExpr, target *check.TypeInfo) (T, bool) {
	if t.proof || (target.Kind != check.TkDecimal && !check.IsApproximate(target)) {
		return nil, false
	}
	arg := c.Args[0].Value
	at := t.typeOf(arg)
	if at == nil || !isIntLike(at) || !t.intOperand(arg) {
		return nil, false
	}
	var ilo, ihi *big.Int
	if target.Kind == check.TkDecimal {
		lo, hi := target.DecimalUnits()
		unit := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(target.DecScale)), nil)
		ilo, ihi = ceilDiv(lo, unit), floorDiv(hi, unit)
	} else {
		lb, hb := floatBounds(target)
		lof, _ := new(big.Float).SetFloat64(math.Float64frombits(lb)).Int(nil)
		hif, _ := new(big.Float).SetFloat64(math.Float64frombits(hb)).Int(nil)
		// big.Float.Int truncates toward zero: the least integer is the ceiling of a negative
		// bound, the greatest the floor of a positive one, both exactly the truncation
		ilo, ihi = lof, hif
	}
	var conv string
	var ok bool
	if target.Kind == check.TkDecimal {
		conv, ok = t.intToDecimalFn(c, at, target)
	} else {
		conv, ok = t.intToFloatFn(c, at, target)
	}
	if !ok {
		return bad, true
	}
	name := "try'" + t.nameOf(at) + "'" + t.nameOf(target)
	if !t.genDone[name] {
		t.genDone[name] = true
		body := []T{
			sCond(ePrim("lt", eVar("n"), eVal(valInt(ilo))), []T{sRet(eVal(valNone))}, nil),
			sCond(ePrim("lt", eVal(valInt(ihi)), eVar("n")), []T{sRet(eVal(valNone))}, nil),
			sRet(promoted(eCall(conv, []T{eVar("n")}))),
		}
		t.gen = append(t.gen, fn(name, []T{param("n", tyIntegral, false)}, tyOpt(t.ty(target, c)), nil, nil, body))
	}
	return eCall(name, []T{t.expr(arg)}), true
}

// ceilDiv and floorDiv: the integer quotient of a by a positive b, rounded up and down.
func ceilDiv(a, b *big.Int) *big.Int {
	q, m := new(big.Int).DivMod(a, b, new(big.Int)) // Euclidean: m >= 0
	if m.Sign() != 0 {
		q.Add(q, big.NewInt(1))
	}
	return q
}

func floorDiv(a, b *big.Int) *big.Int {
	q, _ := new(big.Int).DivMod(a, b, new(big.Int))
	return q
}

// tryWithin (run mode, R-02-CONV-6): `T'try(x)` of a value x the core can compare with T's range
// directly: a Boolean to an integer range (0 or 1 is the value), a code point to a glyph subset (its
// number outside the bounds, or in a hole, is NONE), a float to another float type of its format and a
// decimal to another decimal of its scale (outside T's bounds is NONE). The result is the present x
// when it fits; the generated function `try'S'T(x: S) return @T` states it.
func (t *translator) tryWithin(c *parse.CallExpr, target *check.TypeInfo) (T, bool) {
	if t.proof {
		return nil, false
	}
	arg := c.Args[0].Value
	at := t.typeOf(arg)
	if at == nil {
		return nil, false
	}
	var below, above T // the comparisons that leave T
	var holes []int64
	var src T
	srcName := t.nameOf(at)
	switch {
	case at.Kind == check.TkBoolean && isIntLike(target):
		lo, hi, ok := intTypeBounds(target)
		if !ok || check.IsIntegralCourier(target) {
			return nil, false
		}
		src = tyBoolean
		// the Boolean as the integer 0 or 1, then the integer test
		name := "try'bool'" + t.nameOf(target)
		if !t.genDone[name] {
			t.genDone[name] = true
			zero, one := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1)))
			body := []T{
				sDecl("n", tyIntegral, zero),
				sCond(eVar("x"), []T{sAssign("n", one)}, nil),
				sCond(ePrim("lt", eVar("n"), eVal(valInt(lo))), []T{sRet(eVal(valNone))}, nil),
				sCond(ePrim("lt", eVal(valInt(hi)), eVar("n")), []T{sRet(eVal(valNone))}, nil),
				sRet(promoted(eVar("n"))),
			}
			t.gen = append(t.gen, fn(name, []T{param("x", src, false)}, tyOpt(t.ty(target, c)), nil, nil, body))
		}
		return eCall(name, []T{t.expr(arg)}), true
	case at.Kind == check.TkChar && target.Kind == check.TkChar && target.CharSubset:
		src = tyIntegral // a code point is its number; the result binding checks the subset
		below = eVal(valInt(big.NewInt(target.Low)))
		above = eVal(valInt(big.NewInt(target.High)))
		holes = target.CharHoles
	case at.Kind == check.TkReal && target.Kind == check.TkReal && check.IsApproximate(at) && check.IsApproximate(target) &&
		(digitsOf(at) <= 6) == (digitsOf(target) <= 6):
		single := digitsOf(target) <= 6
		// the widest float of the format holds the argument whatever its own range; the result
		// binding checks the target's range
		if single {
			src = tyFloat("", digitsOf(target), maxF32|1<<63, maxF32)
		} else {
			src = tyFloat("", digitsOf(target), maxF64|1<<63, maxF64)
		}
		lb, hb := floatBounds(target)
		below, above = eVal(valFlt(single, lb)), eVal(valFlt(single, hb))
	case at.Kind == check.TkReal && target.Kind == check.TkReal && check.IsApproximate(at) && check.IsApproximate(target):
		// a float of the other binary format: the comparison in the argument's format (the target's
		// bounds are values of both), then the conversion `fconv`, whose rounding is monotone so a
		// value inside the bounds stays inside
		srcSingle := digitsOf(at) <= 6
		if srcSingle {
			src = tyFloat("", digitsOf(at), maxF32|1<<63, maxF32)
		} else {
			src = tyFloat("", digitsOf(at), maxF64|1<<63, maxF64)
		}
		lb, hb := floatBounds(target)
		wide := func() T { return ctor("prim", map[string]T{"op": ctor("fconv", map[string]T{"to": "double"}), "args": list([]T{eVar("x")})}) }
		name := "try'" + srcName + "'" + t.nameOf(target)
		if !t.genDone[name] {
			t.genDone[name] = true
			body := []T{
				sCond(ePrim("lt", wide(), eVal(valFlt(false, lb))), []T{sRet(eVal(valNone))}, nil),
				sCond(ePrim("lt", eVal(valFlt(false, hb)), wide()), []T{sRet(eVal(valNone))}, nil),
				sRet(promoted(t.fconv(eVar("x"), target))),
			}
			t.gen = append(t.gen, fn(name, []T{param("x", src, false)}, tyOpt(t.ty(target, c)), nil, nil, body))
		}
		return eCall(name, []T{t.expr(arg)}), true
	case at.Kind == check.TkDecimal && target.Kind == check.TkDecimal && at.DecScale == target.DecScale:
		lo, hi := target.DecimalUnits()
		slo, shi := at.DecimalUnits()
		src = tyDecimal("", target.DecScale, minBig(lo, slo), maxBig(hi, shi))
		below, above = eVal(valDec(lo, target.DecScale)), eVal(valDec(hi, target.DecScale))
	default:
		return nil, false
	}
	name := "try'" + srcName + "'" + t.nameOf(target)
	if !t.genDone[name] {
		t.genDone[name] = true
		body := []T{
			sCond(ePrim("lt", eVar("x"), below), []T{sRet(eVal(valNone))}, nil),
			sCond(ePrim("lt", above, eVar("x")), []T{sRet(eVal(valNone))}, nil),
		}
		for _, h := range holes { // each excluded code point
			body = append(body, sCond(ePrim("eq", eVar("x"), eVal(valInt(big.NewInt(h)))), []T{sRet(eVal(valNone))}, nil))
		}
		body = append(body, sRet(promoted(eVar("x"))))
		t.gen = append(t.gen, fn(name, []T{param("x", src, false)}, tyOpt(t.ty(target, c)), nil, nil, body))
	}
	return eCall(name, []T{t.expr(arg)}), true
}

func minBig(a, b *big.Int) *big.Int {
	if a.Cmp(b) <= 0 {
		return a
	}
	return b
}

func maxBig(a, b *big.Int) *big.Int {
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}
