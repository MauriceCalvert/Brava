package core

import (
	"math"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// layoutTextCodec selects a checked private delegate from package Layout,
// which binds the existing standard UTF-8 implementation in its source scope.
func (t *translator) layoutTextCodec(name string) (string, bool) {
	var found *parse.FunctionDecl
	for fd, pkg := range t.libPkg {
		if fd.Name.Name != name || fd.Body == nil || pkg != "Layout" {
			continue
		}
		if found != nil {
			return "", false
		}
		found = fd
	}
	return t.callee(found)
}

// layoutEncodeString writes the UTF-8 byte count before the unchanged payload.
func (t *translator) layoutEncodeString(c *parse.CallExpr, st *check.TypeInfo, raw bool) (T, bool) {
	codec, ok := t.layoutTextCodec("text_bytes")
	if !ok {
		return nil, false
	}
	byteType := check.BuiltinTypes()["Byte"]
	listType, conv := tyList(t.ty(byteType, c)), t.convFn(byteType, c)
	payload, prefix := eVar("payload"), eVar("bytes")
	body := []T{
		sDecl("payload", listType, eCall(codec, []T{eVar("value")})),
		sDecl("bytes", listType, eVal(valList(nil))),
	}
	body = append(body, encodeLayoutVarint(conv, ePrim("count", payload), big.NewInt(math.MaxInt64))...)
	wire := ePrim("concat", prefix, payload)
	result := listType
	if raw {
		body = append(body, sDecl("wire", listType, wire))
		bytes := eVar("wire")
		wire = eRecord(byteBackedRawName, []string{"bytes", "bits"},
			[]T{bytes, ePrim("mul", ePrim("count", bytes), layoutInt(8))})
		result = t.rawBytesType(c)
	}
	body = append(body, sRet(wire))
	return t.layoutVarintListCall("layoutEncodeString", "value", t.ty(st, c), result, body, t.expr(c.Args[0].Value)), true
}

// layoutDecodeString reads the count and validates the complete UTF-8
// payload before checking for trailing bytes, in the native error order.
func (t *translator) layoutDecodeString(c *parse.CallExpr, st *check.TypeInfo, raw bool) (T, bool) {
	result := t.typeOf(c)
	schema, ok := t.layoutErrorResult(result, true, "Truncated", "NonMinimalVarint", "CountTooLarge", "OutOfRange", "SizeMismatch")
	if !ok {
		return nil, false
	}
	codec, ok := t.layoutTextCodec("text_from_bytes")
	if !ok {
		return nil, false
	}
	owner := "value"
	if sym := t.cr.SymbolForType(st); sym != nil {
		owner = sym.Name
	}
	reject := func(cond, offset T, path, reason string) T {
		return sCond(cond, []T{schema.reject(t, offset, path, reason)}, nil)
	}
	listType := tyList(t.ty(check.BuiltinTypes()["Byte"], c))
	consumed, count := eVar("varintOctets"), eVar("varintValue")
	start := ePrim("mul", consumed, layoutInt(8))
	end := ePrim("mul", ePrim("add", consumed, count), layoutInt(8))
	inputBits := ePrim("mul", ePrim("count", eVar("bytes")), layoutInt(8))
	paramName, paramType := "bytes", listType
	var argument, bitExtent T
	var body []T
	if raw {
		value, ok := t.rawBytesOperand(c.Args[1].Value)
		if !ok {
			return nil, false
		}
		argument = value
		paramName, paramType = "raw", t.rawBytesType(c)
		backing := eVar(paramName)
		body = append(body, sDecl("bytes", listType, eField(backing, "bytes")))
		bitExtent = eField(backing, "bits")
		inputBits = bitExtent
	} else {
		argument = t.expr(c.Args[1].Value)
	}
	body = append(body, readLayoutVarint(0, owner, reject, bitExtent)...)
	body = append(body, reject(ePrim("lt", inputBits, end), start, owner, "Truncated"))
	body = append(body, readLayoutOctets(listType, count, consumed, start, owner, reject)...)
	value := eInject("Ok", eRecord("Ok", []string{"value"}, []T{eVar("text")}))
	body = append(body, sCase(eCall(codec, []T{eVar("items")}), []T{patSome("text"), patNone}, [][]T{
		{
			reject(ePrim("lt", end, inputBits), end, owner, "SizeMismatch"),
			sRet(value),
		},
		{schema.reject(t, end, owner, "OutOfRange")},
	}))
	return t.layoutVarintListCall("layoutDecodeString", paramName, paramType, t.ty(result, c), body, argument), true
}

func (t *translator) decodeLayoutText(codec string, field T, name, items string, capacity, payloadStart, prefixStart int64, path string, reject layoutReject) []T {
	text := eVar("decodedText")
	return []T{
		sDecl(name, field, eVal(valList(nil))),
		sCase(eCall(codec, []T{eVar(items)}), []T{patSome("decodedText"), patNone}, [][]T{
			{
				reject(ePrim("lt", layoutInt(capacity), ePrim("count", text)),
					layoutInt(prefixStart), path, "OutOfRange"),
				sAssign(name, text),
			},
			{
				reject(eVal(valBool(true)), layoutOffset(payloadStart, eVar("listBits")), path, "OutOfRange"),
			},
		}),
	}
}
