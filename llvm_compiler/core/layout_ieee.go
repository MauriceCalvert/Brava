package core

import (
	"math"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

const (
	ieeeBiasDifference        = 1023 - 127
	ieeeSingleNormalMinDouble = 1023 - 126
	ieeeSingleWireMinDouble   = 1023 - 149
	ieeeFractionDifference    = 52 - 23
)

func layoutSingleWord() T {
	return tyRange("", big.NewInt(0), big.NewInt(math.MaxUint32))
}

func fixedLayoutIeee(part fixedLayoutPart, line check.LayoutLineSpec, field *check.TypeInfo) (fixedLayoutPart, bool) {
	if !check.IsApproximate(field) || line.Signed || line.Offset != nil || line.Scale != nil {
		return fixedLayoutPart{}, false
	}
	width := int64(64)
	if digitsOf(field) <= 6 {
		width = 32
	}
	if line.Kind != check.LyBare && (!line.Ieee || line.Width != width) {
		return fixedLayoutPart{}, false
	}
	part.width, part.field = width, field
	return part, true
}

func (t *translator) encodeLayoutIeee(part fixedLayoutPart, value T) T {
	if part.width == 32 {
		asDouble := t.fconv(value, &check.TypeInfo{Kind: check.TkReal, FloatDigits: 15})
		return t.layoutNarrowIeee(t.floatBits(asDouble))
	}
	return t.floatBits(value)
}

func (t *translator) decodeLayoutIeee(c *parse.CallExpr, part fixedLayoutPart, name string, raw, offset T, path string, reject layoutReject) []T {
	fractionBits, exponentLimit := int64(52), int64(2047)
	if part.width == 32 {
		fractionBits, exponentLimit = 23, 255
	}
	signBit := layoutRadix(part.width - 1)
	magnitude := ePrim("rem", raw, signBit)
	exp := ePrim("quot", magnitude, layoutRadix(fractionBits))
	body := []T{
		reject(ePrim("eq", exp, layoutInt(exponentLimit)), offset, path, "OutOfRange"),
		reject(ePrim("eq", raw, signBit), offset, path, "OutOfRange"),
	}
	if part.width == 32 {
		raw = t.layoutWidenIeee(raw)
	}
	const bitcast = "Hardware.bitcast_i64_to_f64"
	real := tyFloat("", 15, math.Float64bits(-math.MaxFloat64), math.Float64bits(math.MaxFloat64))
	if _, ok := t.gwSig[bitcast]; !ok {
		t.gatewayStep(bitcast, []T{fixedFloatWord()}, real, nil)
	}
	slot := name + "__double"
	value := eVar(slot)
	lo, hi := floatBounds(part.field)
	decoded := value
	if part.width == 32 {
		decoded = t.fconv(value, part.field)
	}
	body = append(body,
		sDecl(slot, real, eGateway(bitcast, raw)),
		reject(ePrim("lt", value, eVal(valFlt(false, lo))), offset, path, "OutOfRange"),
		reject(ePrim("lt", eVal(valFlt(false, hi)), value), offset, path, "OutOfRange"),
		sDecl(name, t.ty(part.field, c), decoded),
	)
	return body
}

// Proof mode keeps the Layout contract for binary32 fields while the
// abstract float-conversion rule cannot propagate a finite interval.
func (layout fixedLayout) needsIeeeConversion() bool {
	isBinary32 := func(p fixedLayoutPart) bool {
		return p.field != nil && p.field.Kind == check.TkReal && p.width == 32
	}
	for _, part := range layout.parts {
		if isBinary32(part) {
			return true
		}
	}
	return layout.list != nil && isBinary32(layout.list.item)
}

// layoutNarrowIeee recovers the binary32 wire bits from a binary32 value
// widened exactly to the binary64 format used by the existing bitcast.
func (t *translator) layoutNarrowIeee(bits T) T {
	const name = "layout'narrowIeee"
	if !t.genDone[name] {
		t.genDone[name] = true
		input := eVar("bits")
		exp, fraction := eVar("exponent"), eVar("fraction")
		shift, sign := eVar("shift"), eVar("sign")
		base := layoutRadix(52)
		magnitude := ePrim("rem", input, layoutRadix(63))
		withSign := func(word T) T {
			return ePrim("rem", ePrim("add", sign, word), layoutRadix(32))
		}
		word := ePrim("add", ePrim("mul", ePrim("sub", exp, layoutInt(ieeeBiasDifference)), layoutRadix(23)),
			ePrim("quot", fraction, layoutRadix(ieeeFractionDifference)))
		body := []T{
			sDecl("sign", tyIntegral, ePrim("mul", ePrim("quot", input, layoutRadix(63)), layoutRadix(31))),
			sDecl("exponent", tyIntegral, ePrim("quot", magnitude, base)),
			sDecl("fraction", tyIntegral, ePrim("rem", magnitude, base)),
			sCond(ePrim("le", layoutInt(ieeeSingleNormalMinDouble), exp), []T{sRet(withSign(word))}, nil),
			// A binary32 subnormal becomes a normal binary64 value.
			// Recover its explicit rather than implicit leading bit.
			sCond(ePrim("lt", exp, layoutInt(ieeeSingleWireMinDouble)), []T{sRet(withSign(layoutInt(0)))}, nil),
			sDecl("shift", tyIntegral, ePrim("sub", layoutInt(ieeeSingleNormalMinDouble), exp)),
			sAssign("fraction", ePrim("quot", ePrim("add", fraction, base), layoutRadix(ieeeFractionDifference))),
			sWhile(ePrim("lt", layoutInt(0), shift), nil, []T{
				sAssign("fraction", ePrim("quot", fraction, layoutInt(2))),
				sAssign("shift", ePrim("sub", shift, layoutInt(1))),
			}),
			sRet(withSign(fraction)),
		}
		t.gen = append(t.gen, fn(name, []T{param("bits", fixedFloatWord(), false)}, layoutSingleWord(), nil, nil, body))
	}
	return eCall(name, []T{bits})
}

// layoutWidenIeee builds the exact binary64 representation of a binary32
// pattern. The caller checks reserved patterns before invoking the bitcast.
func (t *translator) layoutWidenIeee(bits T) T {
	const name = "layout'widenIeee"
	if !t.genDone[name] {
		t.genDone[name] = true
		input := eVar("bits")
		exp, fraction := eVar("exponent"), eVar("fraction")
		sign := eVar("sign")
		base := layoutRadix(23)
		magnitude := ePrim("rem", input, layoutRadix(31))
		word := func(e, f T) T {
			packed := ePrim("add", ePrim("mul", e, layoutRadix(52)), ePrim("mul", f, layoutRadix(ieeeFractionDifference)))
			return ePrim("rem", ePrim("add", sign, packed), layoutRadix(64))
		}
		body := []T{
			sDecl("sign", tyIntegral, ePrim("mul", ePrim("quot", input, layoutRadix(31)), layoutRadix(63))),
			sDecl("exponent", tyIntegral, ePrim("quot", magnitude, base)),
			sDecl("fraction", tyIntegral, ePrim("rem", magnitude, base)),
			sCond(ePrim("lt", layoutInt(0), exp), []T{sRet(word(ePrim("add", exp, layoutInt(ieeeBiasDifference)), fraction))}, nil),
			sCond(ePrim("eq", fraction, layoutInt(0)), []T{sRet(word(layoutInt(0), layoutInt(0)))}, nil),
			// Shift the first significant bit to the hidden-bit position.
			sAssign("exponent", layoutInt(ieeeSingleNormalMinDouble)),
			sWhile(ePrim("lt", fraction, base), nil, []T{
				sAssign("fraction", ePrim("mul", fraction, layoutInt(2))),
				sAssign("exponent", ePrim("sub", exp, layoutInt(1))),
			}),
			sRet(word(exp, ePrim("sub", fraction, base))),
		}
		t.gen = append(t.gen, fn(name, []T{param("bits", layoutSingleWord(), false)}, fixedFloatWord(), nil, nil, body))
	}
	return eCall(name, []T{bits})
}
