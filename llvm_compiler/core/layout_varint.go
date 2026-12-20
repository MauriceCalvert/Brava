package core

import (
	"math/big"

	"bravac/check"
	"bravac/parse"
)

type layoutVarint struct {
	name   string
	field  *check.TypeInfo
	domain check.LayoutDomain
}

func checkedLayoutVarint(field *check.TypeInfo, line check.LayoutLineSpec) (*layoutVarint, bool) {
	if field == nil || field.Kind != check.TkRange && field.Kind != check.TkByte ||
		field.BoundsUnresolved() || check.IsRangeValue(field) ||
		line.Kind != check.LyField || line.Bad != "" || line.Signed || line.Each ||
		line.Times >= 0 || line.ToEnd || line.Until != nil || line.Ieee ||
		line.Sentinel != nil || line.InBytes || line.Offset != nil {
		return nil, false
	}
	domain, issue := check.LayoutStoredDomain(line, field)
	if issue != "" || domain.Lo.Sign() < 0 || !domain.Hi.IsInt64() {
		return nil, false
	}
	return &layoutVarint{name: line.Name, field: field, domain: domain}, true
}

func encodeLayoutVarint(conv string, field T, maximum *big.Int) []T {
	rest, octet := eVar("rest"), eVar("wireOctet")
	base := layoutInt(128)
	digit := ePrim("rem", rest, base)
	// The first quotient can be below the source range's low bound.
	remainderType := tyRange("", big.NewInt(0), maximum)
	return []T{
		sDecl("rest", remainderType, field),
		sWhile(ePrim("le", base, rest), nil, []T{
			sDecl("wireOctet", tyIntegral, ePrim("add", base, digit)),
			layoutAppendByte(conv, octet),
			sAssign("rest", ePrim("quot", rest, base)),
		}),
		layoutAppendByte(conv, rest),
	}
}

// readLayoutVarint reads up to nine data octets. Native consumes one
// more octet before reporting CountTooLarge, so truncation can win there.
func readLayoutVarint(start int64, path string, reject layoutReject, bitExtent T) []T {
	const maxDataOctets = 9
	startOctet := start / 8
	bytes, pos := eVar("bytes"), eVar("varintOctets")
	octet, value := eVar("varintOctet"), eVar("varintValue")
	weight, more := eVar("varintWeight"), eVar("varintMore")
	size, base := ePrim("count", bytes), layoutInt(128)
	offset := ePrim("mul", pos, layoutInt(8))
	next := ePrim("add", pos, layoutInt(1))
	limit := layoutInt(startOctet + maxDataOctets)
	// At a byte boundary, both native bit orders preserve each octet.
	word := ePrim("index", bytes, next)
	redundant := ePrim("and", ePrim("eq", octet, layoutInt(0)), ePrim("lt", layoutInt(startOctet+1), pos))
	indexType := tyRange("", big.NewInt(startOctet), big.NewInt(startOctet+maxDataOctets))
	// Check storage and the exact span separately so the byte guard is
	// available to the prover at the following index operation.
	truncation := func() []T {
		guards := []T{reject(ePrim("le", size, pos), offset, path, "Truncated")}
		if bitExtent != nil {
			end := ePrim("mul", next, layoutInt(8))
			guards = append(guards, reject(ePrim("lt", bitExtent, end), offset, path, "Truncated"))
		}
		return guards
	}
	read := append(truncation(), sDecl("varintOctet", tyIntegral, word))
	if bitExtent != nil {
		read = append(truncation(),
			sDecl("varintOctet", tyIntegral, layoutInt(0)),
			sCase(ePrim("tryPos", bytes, next), []T{patSome("varintPosition"), patNone}, [][]T{
				{sAssign("varintOctet", ePrim("index", bytes, eVar("varintPosition")))},
				{reject(eVal(valBool(true)), offset, path, "Truncated")},
			}),
		)
	}
	return []T{
		sDecl("varintOctets", indexType, layoutInt(startOctet)),
		sDecl("varintValue", tyIntegral, layoutInt(0)),
		sDecl("varintWeight", tyIntegral, layoutInt(1)),
		sDecl("varintMore", tyBoolean, eVal(valBool(true))),
		sWhile(ePrim("and", more, ePrim("lt", pos, limit)), nil, append(read,
			sAssign("varintOctets", next),
			sAssign("varintValue", ePrim("add", value, ePrim("mul", ePrim("rem", octet, base), weight))),
			sCond(ePrim("lt", octet, base), []T{
				reject(redundant, offset, path, "NonMinimalVarint"),
				sAssign("varintMore", eVal(valBool(false))),
			}, []T{sAssign("varintWeight", ePrim("mul", weight, base))}),
		)),
		sCond(more, append(truncation(),
			reject(eVal(valBool(true)), ePrim("add", offset, layoutInt(8)), path, "CountTooLarge"),
		), nil),
	}
}

func (t *translator) decodeLayoutVarint(c *parse.CallExpr, part *layoutVarint, start int64, owner string, record T, reject layoutReject) []T {
	path := owner + "." + part.name
	value, pos, bytes := eVar("varintValue"), eVar("varintOctets"), eVar("bytes")
	body := readLayoutVarint(start, path, reject, nil)
	offset := ePrim("mul", pos, layoutInt(8))
	return append(body,
		reject(ePrim("lt", value, eVal(valInt(part.domain.Lo))), layoutInt(start), path, "OutOfRange"),
		reject(ePrim("lt", eVal(valInt(part.domain.Hi)), value), layoutInt(start), path, "OutOfRange"),
		sDecl("varintField", t.ty(part.field, c), value),
		reject(ePrim("lt", pos, ePrim("count", bytes)), offset, owner, "SizeMismatch"),
		sRet(eInject("Ok", eRecord("Ok", []string{"value"}, []T{record}))),
	)
}
