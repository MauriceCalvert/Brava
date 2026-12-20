package core

import (
	"fmt"
	"math"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// floatFixed reads the finite digits value's bits through the existing
// hardware bitcast. All scaling and rounding then use exact Core integers.
func (t *translator) floatFixed(call *parse.CallExpr, value parse.Expr, places int64, mode string) T {
	bits := t.fixedFloatBits(value)
	name := fmt.Sprintf("fixed_digits'%d'%s", places, mode)
	if !t.genDone[name] {
		t.genDone[name] = true
		body := t.floatFixedBody(call, places, mode)
		t.gen = append(t.gen, fn(name, []T{param("bits", fixedFloatWord(), false)}, tyString, nil, nil, body))
	}
	return eCall(name, []T{bits})
}

// floatWholeRound rounds a digits value using its exact binary fraction.
// The signed word binding checks the same result range as the native call.
func (t *translator) floatWholeRound(value parse.Expr, mode string) T {
	name := "round_digits'" + mode
	if !t.genDone[name] {
		t.genDone[name] = true
		one := eVal(valInt(big.NewInt(1)))
		negative, q := eVar("negative"), eVar("quotient")
		body := fixedFloatQuotient(one)
		bounds := tyRange("", big.NewInt(math.MinInt64), big.NewInt(math.MaxInt64))
		body = append(body,
			sCond(fixedMagnitudeRoundsUp(mode, negative, q, eVar("remainder"), eVar("divisor")),
				[]T{sAssign("quotient", ePrim("add", q, one))}, nil),
			sCond(negative, []T{sAssign("quotient", ePrim("neg", q))}, nil),
			sDecl("signed", bounds, q),
			sRet(eVar("signed")),
		)
		t.gen = append(t.gen, fn(name, []T{param("bits", fixedFloatWord(), false)}, tyIntegral, nil, nil, body))
	}
	return eCall(name, []T{t.fixedFloatBits(value)})
}
func fixedFloatWord() T {
	return tyRange("", big.NewInt(0), new(big.Int).SetUint64(math.MaxUint64))
}

func (t *translator) fixedFloatBits(value parse.Expr) T {
	asDouble := t.fconv(t.expr(value), &check.TypeInfo{Kind: check.TkReal, FloatDigits: 15})
	return t.floatBits(asDouble)
}

func (t *translator) floatBits(value T) T {
	const bitcast = "Hardware.bitcast_f64_to_i64"
	if _, ok := t.gwSig[bitcast]; !ok {
		input := tyFloat("", 15, math.Float64bits(-math.MaxFloat64), math.Float64bits(math.MaxFloat64))
		t.gatewayStep(bitcast, []T{input}, fixedFloatWord(), nil)
	}
	return eGateway(bitcast, value)
}

// floatFixedBody writes the rounded magnitude without a sign on zero.
func (t *translator) floatFixedBody(call *parse.CallExpr, places int64, mode string) []T {
	unit := eVal(valInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(places), nil)))
	one := eVal(valInt(big.NewInt(1)))
	q, r, d := eVar("quotient"), eVar("remainder"), eVar("divisor")
	negative := eVar("negative")
	body := fixedFloatQuotient(unit)
	body = append(body, sCond(fixedMagnitudeRoundsUp(mode, negative, q, r, d),
		[]T{sAssign("quotient", ePrim("add", q, one))}, nil))
	return append(body, t.fixedMagnitudeText(call, eVal(valInt(big.NewInt(places))), unit, q, negative)...)
}

// fixedFloatQuotient scales the exact dyadic magnitude before any rounding.
func fixedFloatQuotient(unit T) []T {
	num := func(i int64) T { return eVal(valInt(big.NewInt(i))) }
	word := eVar("bits")
	negative, raw := eVar("negative"), eVar("raw")
	exp, sig := eVar("exponent"), eVar("significand")
	n, d := eVar("numerator"), eVar("divisor")
	zero, one, two := num(0), num(1), num(2)
	signBit := eVal(valInt(new(big.Int).Lsh(big.NewInt(1), 63)))
	hiddenBit := num(1 << 52)
	pow2 := func(e T) T { return ePrim("ipow", two, e) }
	return []T{
		sDecl("negative", tyBoolean, ePrim("le", signBit, word)),
		sDecl("raw", tyIntegral, word),
		sCond(negative, []T{sAssign("raw", ePrim("sub", raw, signBit))}, nil),
		sDecl("exponent", tyIntegral, ePrim("quot", raw, hiddenBit)),
		sDecl("significand", tyIntegral, ePrim("rem", raw, hiddenBit)),
		// Subnormals have no implicit leading bit and use exponent -1074.
		sCond(ePrim("eq", exp, zero), []T{sAssign("exponent", one)},
			[]T{sAssign("significand", ePrim("add", sig, hiddenBit))}),
		sAssign("exponent", ePrim("sub", exp, num(1075))),
		sDecl("numerator", tyIntegral, ePrim("mul", sig, unit)),
		sDecl("divisor", tyIntegral, one),
		sCond(ePrim("lt", exp, zero),
			[]T{sAssign("divisor", pow2(ePrim("neg", exp)))},
			[]T{sAssign("numerator", ePrim("mul", n, pow2(exp)))}),
		sDecl("quotient", tyIntegral, ePrim("quot", n, d)),
		sDecl("remainder", tyIntegral, ePrim("rem", n, d)),
	}
}

func fixedMagnitudeRoundsUp(mode string, negative, quotient, remainder, divisor T) T {
	zero := eVal(valInt(big.NewInt(0)))
	two := eVal(valInt(big.NewInt(2)))
	hasRemainder := ePrim("lt", zero, remainder)
	twice := ePrim("mul", two, remainder)
	switch mode {
	case "towardZero":
		return eVal(valBool(false))
	case "awayFromZero":
		return hasRemainder
	case "floor":
		return ePrim("and", negative, hasRemainder)
	case "ceiling":
		return ePrim("and", ePrim("not", negative), hasRemainder)
	case "halfUp":
		return ePrim("le", divisor, twice)
	case "halfDown":
		return ePrim("lt", divisor, twice)
	default: // halfEven
		tieToOdd := ePrim("and", ePrim("eq", divisor, twice),
			ePrim("ne", ePrim("rem", quotient, two), zero))
		return ePrim("or", ePrim("lt", divisor, twice), tieToOdd)
	}
}

func (t *translator) fixedMagnitudeText(call *parse.CallExpr, places, unit, magnitude, negative T) []T {
	intText := t.textFn("int", nil, call)
	format := func(v T) T { return eCall(intText, []T{v}) }
	zero, one := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1)))
	output := eVar("output")
	fraction, padding := eVar("fraction"), eVar("padding")
	return []T{
		sDecl("output", tyString, format(ePrim("quot", magnitude, unit))),
		sCond(ePrim("lt", zero, places), []T{
			sDecl("fraction", tyString, format(ePrim("rem", magnitude, unit))),
			sDecl("padding", tyIntegral, ePrim("sub", places, ePrim("count", fraction))),
			sWhile(ePrim("lt", zero, padding), nil, []T{
				sAssign("fraction", ePrim("concat", t.textLit("0"), fraction)),
				sAssign("padding", ePrim("sub", padding, one)),
			}),
			sAssign("output", ePrim("concat", ePrim("concat", output, t.textLit(".")), fraction)),
		}, nil),
		sCond(ePrim("and", negative, ePrim("ne", zero, magnitude)),
			[]T{sRet(ePrim("concat", t.textLit("-"), output))}, nil),
		sRet(output),
	}
}
