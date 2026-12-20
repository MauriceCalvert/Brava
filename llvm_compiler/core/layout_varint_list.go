package core

import (
	"fmt"
	"math"
	"math/big"
	"strings"

	"bravac/check"
	"bravac/parse"
)

type layoutVarintList struct {
	field *check.Field
	item  *check.TypeInfo
	width int64
}

func layoutAsciiChar(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkChar && ti.CharSubset &&
		ti.Low == 0 && ti.High == 127 && len(ti.CharHoles) == 0
}

// A sole default Boolean, ASCII or Byte list starts with its varint element
// count, followed by its elements in order and padding to a whole octet.
func defaultLayoutVarintList(gt *check.TypeInfo) *layoutVarintList {
	if gt.Kind != check.TkGroup || gt.Layout != nil || len(gt.Fields) != 1 {
		return nil
	}
	field := &gt.Fields[0]
	ft := field.Type
	if ft == nil || ft.Kind != check.TkSequence || check.IsBounded(ft) {
		return nil
	}
	elem := typeArg(ft, ft.Elem, 0)
	switch {
	case elem != nil && elem.Kind == check.TkBoolean:
		return &layoutVarintList{field: field, item: elem, width: 1}
	case layoutAsciiChar(elem):
		return &layoutVarintList{field: field, item: elem, width: 7}
	case elem != nil && elem.Kind == check.TkByte:
		return &layoutVarintList{field: field, item: elem, width: 8}
	default:
		return nil
	}
}

func layoutPowersOfTwo() T {
	values := make([]T, 9)
	for i := range values {
		values[i] = valInt(big.NewInt(1 << uint(i)))
	}
	return sDecl("bitWeights", tyList(tyIntegral), eVal(valList(values)))
}

func layoutBitWeight(exponent T) T {
	return ePrim("index", eVar("bitWeights"), ePrim("add", exponent, layoutInt(1)))
}

func (t *translator) layoutEncodeVarintList(c *parse.CallExpr, gt *check.TypeInfo, list *layoutVarintList, raw bool) T {
	byteType := check.BuiltinTypes()["Byte"]
	listType, conv := tyList(t.ty(byteType, c)), t.convFn(byteType, c)
	items, pos := eVar("items"), eVar("position")
	used, octet := eVar("usedBits"), eVar("wireOctet")
	count := ePrim("count", items)
	body := []T{
		sDecl("items", t.ty(list.field.Type, c), eField(eVar("record"), list.field.Name)),
		sDecl("bytes", listType, eVal(valList(nil))),
	}
	body = append(body, encodeLayoutVarint(conv, count, big.NewInt(math.MaxInt64))...)
	if list.width == 8 {
		wire := ePrim("concat", eVar("bytes"), items)
		result := listType
		if raw {
			// Both the prefix and each payload element occupy whole octets.
			body = append(body, sDecl("wire", listType, wire))
			bytes := eVar("wire")
			wire = eRecord(byteBackedRawName, []string{"bytes", "bits"},
				[]T{bytes, ePrim("mul", ePrim("count", bytes), layoutInt(8))})
			result = t.rawBytesType(c)
		}
		body = append(body, sRet(wire))
		return t.layoutVarintListCall("layoutEncode", "record", t.ty(gt, c), result, body, t.expr(c.Args[0].Value))
	}
	result := listType
	wire := eVar("bytes")
	if raw {
		prefix := ePrim("mul", ePrim("count", wire), layoutInt(8))
		payload := ePrim("mul", count, layoutInt(list.width))
		body = append(body, sDecl("wireBits", tyIntegral, ePrim("add", prefix, payload)))
		wire = eRecord(byteBackedRawName, []string{"bytes", "bits"}, []T{wire, eVar("wireBits")})
		result = t.rawBytesType(c)
	}
	item := ePrim("index", items, pos)
	if list.item.Kind == check.TkBoolean {
		item = t.boolToInt(item)
	}
	current := ePrim("add", ePrim("mul", octet, layoutRadix(list.width)), item)
	combined := eVar("combinedBits")
	remaining := ePrim("sub", combined, layoutInt(8))
	body = append(body,
		layoutPowersOfTwo(),
		sDecl("position", tyIntegral, layoutInt(1)),
		sDecl("usedBits", tyRange("", big.NewInt(0), big.NewInt(7)), layoutInt(0)),
		sDecl("wireOctet", tyIntegral, layoutInt(0)),
		sWhile(ePrim("le", pos, count), []T{ePrim("le", layoutInt(1), pos)}, []T{
			sDecl("combinedBits", tyIntegral, ePrim("add", used, layoutInt(list.width))),
			sAssign("wireOctet", current),
			sCond(ePrim("le", layoutInt(8), combined), []T{
				layoutAppendByte(conv, ePrim("rem", ePrim("quot", octet, layoutBitWeight(remaining)), layoutInt(256))),
				sAssign("wireOctet", ePrim("rem", octet, layoutBitWeight(remaining))),
				sAssign("usedBits", remaining),
			}, []T{sAssign("usedBits", combined)}),
			sAssign("position", ePrim("add", pos, layoutInt(1))),
		}),
		sCond(ePrim("lt", layoutInt(0), used), []T{
			layoutAppendByte(conv, ePrim("rem", ePrim("mul", octet, layoutBitWeight(ePrim("sub", layoutInt(8), used))), layoutInt(256))),
		}, nil),
		sRet(wire),
	)
	return t.layoutVarintListCall("layoutEncode", "record", t.ty(gt, c), result, body, t.expr(c.Args[0].Value))
}

func (t *translator) layoutDecodeVarintList(c *parse.CallExpr, gt *check.TypeInfo, list *layoutVarintList, raw bool) (T, bool) {
	rt := t.typeOf(c)
	schema, ok := t.layoutErrorResult(rt, true, "Truncated", "NonMinimalVarint", "CountTooLarge", "ReservedNotZero", "SizeMismatch")
	if !ok {
		return nil, false
	}
	reject := func(cond, offset T, path, reason string) T {
		return sCond(cond, []T{schema.reject(t, offset, path, reason)}, nil)
	}
	owner := t.nameOf(gt)
	if sym := t.cr.SymbolForType(gt); sym != nil {
		owner = sym.Name
	} else {
		owner, _, _ = strings.Cut(owner, ".")
	}
	path := owner + "." + list.field.Name
	count, prefix := eVar("varintValue"), eVar("varintOctets")
	pos, bytes, items := eVar("position"), eVar("bytes"), eVar("items")
	inputBits := ePrim("mul", ePrim("count", bytes), layoutInt(8))
	paramName, paramType := "bytes", tyList(t.ty(check.BuiltinTypes()["Byte"], c))
	var input, bitExtent T
	var body []T
	if raw {
		value, ok := t.rawBytesOperand(c.Args[1].Value)
		if !ok {
			return nil, false
		}
		input = value
		paramName = "raw"
		backing := eVar(paramName)
		body = append(body, sDecl("bytes", paramType, eField(backing, "bytes")))
		paramType = t.rawBytesType(c)
		bitExtent = eField(backing, "bits")
		inputBits = bitExtent
	} else {
		input = t.expr(c.Args[1].Value)
	}
	body = append(body, readLayoutVarint(0, path, reject, bitExtent)...)
	start := ePrim("mul", prefix, layoutInt(8))
	payloadBits := ePrim("mul", count, layoutInt(list.width))
	end := ePrim("add", start, payloadBits)
	if list.width == 8 {
		body = append(body,
			reject(ePrim("lt", inputBits, end), start, path, "Truncated"),
			reject(ePrim("lt", end, inputBits), end, owner, "SizeMismatch"),
		)
		body = append(body, readLayoutOctets(t.ty(list.field.Type, c), count, prefix, start, path, reject)...)
		record := eRecord(t.nameOf(gt), []string{list.field.Name}, []T{items})
		body = append(body, sRet(eInject("Ok", eRecord("Ok", []string{"value"}, []T{record}))))
		return t.layoutVarintListCall("layoutDecode", paramName, paramType, t.ty(rt, c), body, input), true
	}
	if list.item.Kind == check.TkBoolean {
		body = append(body,
			reject(ePrim("lt", layoutInt(1<<62-1), count), start, path, "Truncated"),
			reject(ePrim("lt", inputBits, end), start, path, "Truncated"),
		)
	}
	byteType := t.ty(check.BuiltinTypes()["Byte"], c)
	step := ePrim("mul", pos, layoutInt(list.width))
	at := ePrim("add", start, step)
	loop := []T{
		reject(ePrim("lt", inputBits, layoutOffset(list.width, at)), at, path, "Truncated"),
	}
	loop = append(loop, layoutReadPackedElement(byteType, prefix, step, list.width, at, path, reject)...)
	value := eVar("itemWord")
	if list.item.Kind == check.TkBoolean {
		value = ePrim("ne", value, layoutInt(0))
	} else {
		value = ePrim("rem", value, layoutRadix(list.width))
	}
	loop = append(loop,
		sAssign("items", ePrim("append", items, value)),
		sAssign("position", ePrim("add", pos, layoutInt(1))),
	)
	body = append(body,
		layoutPowersOfTwo(),
		sDecl("position", tyIntegral, layoutInt(0)),
		sDecl("items", t.ty(list.field.Type, c), eVal(valList(nil))),
		sWhile(ePrim("lt", pos, count), []T{ePrim("le", layoutInt(0), pos)}, loop),
	)
	if raw {
		// Bits outside the declared Raw span are not part of the message.
		body = append(body, reject(ePrim("lt", end, inputBits), end, owner, "SizeMismatch"))
	} else {
		pad := eVar("padding")
		payloadOctets := ePrim("quot", ePrim("add", payloadBits, layoutInt(7)), layoutInt(8))
		last := ePrim("add", prefix, payloadOctets)
		padding := ePrim("rem", ePrim("index", bytes, eVar("paddingPosition")), layoutBitWeight(pad))
		body = append(body,
			sDecl("padding", tyRange("", big.NewInt(0), big.NewInt(7)), ePrim("rem", ePrim("neg", payloadBits), layoutInt(8))),
			sCond(ePrim("lt", layoutInt(0), pad), []T{
				sCase(ePrim("tryPos", bytes, last), []T{patSome("paddingPosition"), patNone}, [][]T{
					{reject(ePrim("ne", padding, layoutInt(0)), end, owner, "ReservedNotZero")},
					{reject(eVal(valBool(true)), end, owner, "Truncated")},
				}),
			}, nil),
			reject(ePrim("lt", ePrim("add", end, pad), inputBits), ePrim("add", end, pad), owner, "SizeMismatch"),
		)
	}
	record := eRecord(t.nameOf(gt), []string{list.field.Name}, []T{items})
	body = append(body, sRet(eInject("Ok", eRecord("Ok", []string{"value"}, []T{record}))))
	return t.layoutVarintListCall("layoutDecode", paramName, paramType, t.ty(rt, c), body, input), true
}

// layoutReadPackedElement reads an element occupying part of one or
// two octets. Callers have checked the bounds of its complete bit span.
func layoutReadPackedElement(byteType, prefix, step T, width int64, at T, path string, reject layoutReject) []T {
	bytes, first, leading := eVar("bytes"), eVar("firstOctet"), eVar("leadingBits")
	index := eVar("octetIndex")
	firstAt := ePrim("add", ePrim("add", prefix, ePrim("quot", step, layoutInt(8))), layoutInt(1))
	readOctet := func(name string, atIndex T) T {
		return sCase(ePrim("tryPos", bytes, atIndex), []T{patSome("packedPosition"), patNone}, [][]T{
			{sAssign(name, ePrim("index", bytes, eVar("packedPosition")))},
			{reject(eVal(valBool(true)), at, path, "Truncated")},
		})
	}
	leadingBits := ePrim("sub", layoutInt(8), ePrim("rem", step, layoutInt(8)))
	fits := ePrim("le", layoutInt(width), leading)
	trailingBits := ePrim("sub", layoutInt(width), leading)
	high := ePrim("rem", first, layoutBitWeight(leading))
	low := ePrim("quot", eVar("secondOctet"), layoutBitWeight(ePrim("sub", layoutInt(8), trailingBits)))
	return []T{
		sDecl("octetIndex", tyIntegral, firstAt),
		sDecl("firstOctet", byteType, layoutInt(0)),
		readOctet("firstOctet", index),
		sDecl("leadingBits", tyRange("", big.NewInt(1), big.NewInt(8)), leadingBits),
		sDecl("itemWord", tyIntegral, layoutInt(0)),
		sCond(fits, []T{
			sAssign("itemWord", ePrim("rem", ePrim("quot", first, layoutBitWeight(ePrim("sub", leading, layoutInt(width)))), layoutRadix(width))),
		}, []T{
			sDecl("secondOctet", byteType, layoutInt(0)),
			readOctet("secondOctet", ePrim("add", index, layoutInt(1))),
			sAssign("itemWord", ePrim("add", ePrim("mul", high, layoutBitWeight(trailingBits)), low)),
		}),
	}
}

// readLayoutOctets collects the byte-aligned payload after its extent is checked.
func readLayoutOctets(listType, count, prefix, start T, path string, reject layoutReject) []T {
	pos, bytes, items := eVar("position"), eVar("bytes"), eVar("items")
	at := ePrim("add", ePrim("add", prefix, pos), layoutInt(1))
	return []T{
		sDecl("position", tyIntegral, layoutInt(0)),
		sDecl("items", listType, eVal(valList(nil))),
		sWhile(ePrim("lt", pos, count), []T{ePrim("le", layoutInt(0), pos)}, []T{
			sCase(ePrim("tryPos", bytes, at), []T{patSome("payloadPosition"), patNone}, [][]T{
				{sAssign("items", ePrim("append", items, ePrim("index", bytes, eVar("payloadPosition"))))},
				{reject(eVal(valBool(true)), start, path, "Truncated")},
			}),
			sAssign("position", ePrim("add", pos, layoutInt(1))),
		}),
	}
}

func (t *translator) layoutVarintListCall(prefix, paramName string, paramType, result T, body []T, argument T) T {
	key, _ := Encode(map[string]T{"param": paramType, "result": result, "body": list(body)})
	name := fmt.Sprintf("%s'%x", prefix, hashOf(string(key)))
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, []T{param(paramName, paramType, false)}, result, nil, nil, body))
	}
	return eCall(name, []T{argument})
}
