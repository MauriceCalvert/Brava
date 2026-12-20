package core

import (
	"fmt"
	"math/big"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// layoutDecode visits the checked fields before trailing padding and
// length, so an earlier field failure takes precedence (R-16-LAYOUT-9/11).
func (t *translator) layoutDecode(c *parse.CallExpr) (T, bool) {
	raw := check.HardwareRawOp(t.cr, c) == "decode"
	if len(c.Args) != 2 || !positionalArgs(c) || !raw && check.LayoutCallOp(t.cr, c) != "decode" {
		return nil, false
	}
	gt := t.layoutDomain(c, "decode")
	if gt == nil {
		return nil, false
	}
	if check.IsText(gt) {
		if gt.Layout != nil {
			return nil, false
		}
		return t.layoutDecodeString(c, gt, raw)
	}
	if list := defaultLayoutVarintList(gt); list != nil {
		return t.layoutDecodeVarintList(c, gt, list, raw)
	}
	if !raw {
		if open := checkedLayoutOpenList(gt); open != nil {
			return t.layoutDecodeOpenList(c, gt, open)
		}
	}
	layout, ok := fixedLayoutParts(gt, true)
	parts, total, counted := layout.parts, layout.bits, layout.list
	if !ok || t.proof && layout.needsIeeeConversion() || counted != nil && (counted.times >= 0 || counted.sizeWidth > 0 || counted.item.width%8 != 0 && !counted.readsEachItem()) {
		return nil, false
	}
	var input T
	if raw {
		// Byte-backed Raw uses the fixed-field reader. Its exact
		// bit extent is checked after the fields, without octet padding.
		if !rawFixedLayout(layout) {
			return nil, false
		}
		input, ok = t.rawBytesOperand(c.Args[1].Value)
		if !ok {
			return nil, false
		}
	}
	textCodec := ""
	if counted != nil && counted.textCap != 0 {
		textCodec, ok = t.layoutTextCodec("text_from_bytes")
		if !ok {
			return nil, false
		}
	}
	fields := t.layout(gt)
	bindings := make(map[string]string, len(fields))
	for i, part := range parts {
		if part.field != nil {
			bindings[part.name] = fmt.Sprintf("field%d", i)
		}
	}
	if layout.tagged != nil {
		bindings[layout.tagged.field] = "unionField"
		if layout.tagged.trailer != nil {
			bindings[layout.tagged.trailer.name] = "unionTrailer"
		}
	}
	if layout.varint != nil {
		bindings[layout.varint.name] = "varintField"
	}
	names, values := make([]string, 0, len(fields)), make([]T, 0, len(fields))
	for _, field := range fields {
		name := bindings[field.Name]
		if name == "" {
			return nil, false
		}
		names = append(names, field.Name)
		values = append(values, eVar(name))
	}
	rt := t.typeOf(c)
	schema, ok := t.layoutErrorResult(rt, true, "Truncated", "OutOfRange", "ConstantMismatch", "ReservedNotZero", "SizeMismatch", "UnknownCode", "UnknownTag", "NonMinimalVarint", "CountTooLarge")
	if !ok {
		return nil, false
	}

	var owner string
	if gt.Layout != nil {
		owner = gt.Layout.Name.Name
	} else if sym := t.cr.SymbolForType(gt); sym != nil {
		owner = sym.Name
	} else if layout.scalar {
		owner = "value"
	} else {
		owner, _, _ = strings.Cut(t.nameOf(gt), ".")
	}
	reject := func(cond, bitOffset T, path, reason string) T {
		return sCond(cond, []T{schema.reject(t, bitOffset, path, reason)}, nil)
	}

	readBits := total
	if layout.tagged != nil {
		readBits += layout.tagged.maxBits
	}
	var pos int64
	for _, part := range parts {
		size := part.width
		if part.hasPresenceBit() {
			size = 1
		}
		readBits = max(readBits, pos+size)
		pos += part.consumedWidth()
	}
	if counted != nil {
		readBits += counted.maxCount * counted.item.width
	}
	maxOctets := (readBits + layout.optionalWidth + 7) / 8
	paramName := "bytes"
	paramType := tyList(t.ty(check.BuiltinTypes()["Byte"], c))
	var body []T
	if raw {
		paramName = "raw"
		body = append(body, sDecl("bytes", paramType, eField(eVar("raw"), "bytes")))
		paramType = t.rawBytesType(c)
	}
	body = append(body, t.layoutReadPrefix(maxOctets, counted != nil, layout.lsb)...)
	if layout.optionalWidth != 0 {
		body = append(body, layoutOptionalWidthDecl(layout.optionalWidth))
	}
	bits, bytes := eVar("bits"), eVar("bytes")
	inputBits := ePrim("mul", ePrim("count", bytes), layoutInt(8))
	if raw {
		inputBits = eField(eVar("raw"), "bits")
	}
	var start int64
	var extra T
	for i, part := range parts {
		end := start + part.width
		offset := layoutOffset(start, extra)
		path := owner
		if part.field != nil && !layout.scalar {
			path += "." + part.name
		}
		if part.optional != nil {
			name := bindings[part.name]
			body = append(body, t.decodeLayoutOptional(c, part, name, start, extra, bits, inputBits, maxOctets, path, reject)...)
			if part.hasPresenceBit() {
				extra = eVar("optionalBits")
			}
			start += part.consumedWidth()
			continue
		}
		body = append(body, layoutCheckRead(part, start, extra, inputBits, path, reject)...)
		word := layoutReadWord(bits, extra, maxOctets*8-end, part.width)
		if counted != nil && i == counted.index {
			count := t.layoutBitOrder(word, part.width, part.lsb)
			listBody := t.decodeLayoutList(c, part, counted, bindings[part.name], count, bits, inputBits, end, maxOctets, path, textCodec, reject)
			body = append(body, listBody...)
			extra = eVar("listBits")
		} else {
			name := fmt.Sprintf("field%d", i)
			body = append(body, t.decodeLayoutField(c, part, name, word, offset, path, reject)...)
		}
		start += part.consumedWidth()
	}
	record := eVar("field0")
	if !layout.scalar {
		record = eRecord(t.nameOf(gt), names, values)
	}
	if raw {
		end := layoutInt(total)
		body = append(body, reject(ePrim("ne", end, inputBits), end, owner, "SizeMismatch"),
			sRet(eInject("Ok", eRecord("Ok", []string{"value"}, []T{record}))))
	} else if layout.tagged != nil {
		body = append(body, t.decodeLayoutUnion(c, layout.tagged, start, bits, inputBits, maxOctets, owner, record, schema, reject)...)
	} else if layout.varint != nil {
		body = append(body, t.decodeLayoutVarint(c, layout.varint, total, owner, record, reject)...)
	} else if layout.optionalWidth != 0 {
		body = append(body, sCond(layoutHasOptionalPayload(),
			layoutFinishDecode(total+layout.optionalWidth, maxOctets, nil, bits, inputBits, owner, record, reject),
			layoutFinishDecode(total, maxOctets, nil, bits, inputBits, owner, record, reject)))
	} else if counted != nil && counted.item.width%8 != 0 {
		body = append(body, layoutFinishPackedListDecode(total, maxOctets, extra, bits, inputBits, owner, record, reject)...)
	} else {
		body = append(body, layoutFinishDecode(total, maxOctets, extra, bits, inputBits, owner, record, reject)...)
	}

	result := t.ty(rt, c)
	key, _ := Encode(map[string]T{"type": result, "body": list(body)})
	name := fmt.Sprintf("layoutDecode'%x", hashOf(string(key)))
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, []T{param(paramName, paramType, false)}, result, nil, nil, body))
	}
	if !raw {
		input = t.expr(c.Args[1].Value)
	}
	return eCall(name, []T{input}), true
}

func layoutCheckRead(part fixedLayoutPart, start int64, extra, inputBits T, path string, reject layoutReject) []T {
	var body []T
	end := start + part.width
	offset := layoutOffset(start, extra)
	if part.width != 0 {
		readAt := start
		if part.width > 64 {
			// Native reads the two parts in stream order. A truncation
			// is reported at the start of the missing read.
			readAt = end - 64
			if part.lsb {
				readAt = start + 64
			}
			body = append(body, reject(ePrim("lt", inputBits, layoutOffset(readAt, extra)), offset, path, "Truncated"))
		}
		body = append(body, reject(ePrim("lt", inputBits, layoutOffset(end, extra)), layoutOffset(readAt, extra), path, "Truncated"))
	}
	return body
}

func layoutFinishDecode(total, maxOctets int64, extra, bits, inputBits T, owner string, record T, reject layoutReject) []T {
	var body []T
	octets := (total + 7) / 8
	if pad := octets*8 - total; pad != 0 {
		padding := layoutReadWord(bits, extra, (maxOctets-octets)*8, pad)
		body = append(body, reject(ePrim("ne", padding, layoutInt(0)), layoutOffset(total, extra), owner, "ReservedNotZero"))
	}
	end := layoutOffset(octets*8, extra)
	body = append(body, reject(ePrim("lt", end, inputBits), end, owner, "SizeMismatch"))
	return append(body, sRet(eInject("Ok", eRecord("Ok", []string{"value"}, []T{record}))))
}

// layoutFinishPackedListDecode uses the actual payload width when a
// counted list's elements do not end on octet boundaries.
func layoutFinishPackedListDecode(total, maxOctets int64, extra, bits, inputBits T, owner string, record T, reject layoutReject) []T {
	position := layoutOffset(total, extra)
	octets := ePrim("quot", ePrim("add", position, layoutInt(7)), layoutInt(8))
	end, pad := eVar("wireEnd"), ePrim("rem", ePrim("neg", position), layoutInt(8))
	shift := ePrim("sub", layoutInt(maxOctets*8), end)
	padding := ePrim("rem", ePrim("quot", bits, ePrim("ipow", layoutInt(2), shift)), ePrim("ipow", layoutInt(2), pad))
	return []T{
		sDecl("wireEnd", tyRange("", big.NewInt(0), big.NewInt(maxOctets*8)), ePrim("mul", octets, layoutInt(8))),
		reject(ePrim("ne", padding, layoutInt(0)), position, owner, "ReservedNotZero"),
		reject(ePrim("lt", end, inputBits), end, owner, "SizeMismatch"),
		sRet(eInject("Ok", eRecord("Ok", []string{"value"}, []T{record}))),
	}
}

type layoutReject func(condition, bitOffset T, path, reason string) T

// layoutReadPrefix places the available prefix in the maximum wire width.
// Missing bytes stay zero until the first field that requires them.
func (t *translator) layoutReadPrefix(maxOctets int64, variable, lsb bool) []T {
	bits, bytes := eVar("bits"), eVar("bytes")
	size := ePrim("count", bytes)
	body := []T{sDecl("bits", tyIntegral, layoutInt(0))}
	if !variable {
		for i := int64(1); i <= maxOctets; i++ {
			index := layoutInt(i)
			body = append(body,
				sAssign("bits", ePrim("mul", bits, layoutInt(256))),
				sCond(ePrim("le", index, size), []T{
					sAssign("bits", ePrim("add", bits, t.layoutBitOrder(ePrim("index", bytes, index), 8, lsb))),
				}, nil),
			)
		}
		return body
	}
	maximum, loaded := layoutInt(maxOctets), eVar("loaded")
	body = append(body, sDecl("loaded", tyRange("", big.NewInt(0), big.NewInt(maxOctets)), layoutInt(0)))
	body = append(body, sWhile(ePrim("and", ePrim("lt", loaded, size), ePrim("lt", loaded, maximum)), nil, []T{
		sAssign("loaded", ePrim("add", loaded, layoutInt(1))),
		sAssign("bits", ePrim("add", ePrim("mul", bits, layoutInt(256)), t.layoutBitOrder(ePrim("index", bytes, loaded), 8, lsb))),
	}))
	return append(body, sAssign("bits", ePrim("mul", bits, ePrim("ipow", layoutInt(256), ePrim("sub", maximum, loaded)))))
}

func layoutOffset(static int64, extra T) T {
	if extra == nil {
		return layoutInt(static)
	}
	return ePrim("add", layoutInt(static), extra)
}

func layoutReadWord(bits, extra T, shift, width int64) T {
	divisor := layoutRadix(shift)
	if extra != nil {
		divisor = ePrim("ipow", layoutInt(2), ePrim("sub", layoutInt(shift), extra))
	}
	return ePrim("rem", ePrim("quot", bits, divisor), layoutRadix(width))
}

func (t *translator) decodeLayoutList(c *parse.CallExpr, part fixedLayoutPart, counted *fixedLayoutList, name string, countWord, bits, inputBits T, start, octets int64, path, textCodec string, reject layoutReject) []T {
	count, i, listBits := eVar("items"), eVar("itemIndex"), eVar("listBits")
	width := layoutInt(counted.item.width)
	var body []T
	if counted.bounded {
		raw := eVar("rawCount")
		body = append(body,
			sDecl("rawCount", tyIntegral, countWord),
			reject(ePrim("lt", layoutInt(counted.maxCount), raw), layoutInt(start-part.width), path, "OutOfRange"),
		)
		countWord = raw
	}
	items, itemsType := name, t.ty(part.field, c)
	if counted.textCap != 0 {
		items, itemsType = "textBytes", tyList(t.ty(counted.item.field, c))
	}
	body = append(body,
		sDecl("items", tyRange("", big.NewInt(0), big.NewInt(counted.maxCount)), countWord),
		sDecl("listBits", tyRange("", big.NewInt(0), big.NewInt(counted.maxCount*counted.item.width)), ePrim("mul", count, width)),
	)
	if !counted.readsEachItem() {
		body = append(body, reject(ePrim("lt", inputBits, layoutOffset(start, listBits)), layoutInt(start), path, "Truncated"))
	}
	body = append(body,
		sDecl(items, itemsType, eVal(valList(nil))),
		sDecl("itemIndex", tyRange("", big.NewInt(0), big.NewInt(counted.maxCount)), layoutInt(0)),
	)
	itemOffset := ePrim("mul", i, width)
	word := layoutReadWord(bits, itemOffset, octets*8-start-counted.item.width, counted.item.width)
	var loop []T
	if counted.readsEachItem() {
		loop = layoutCheckRead(counted.item, start, itemOffset, inputBits, path, reject)
	}
	loop = append(loop, t.decodeLayoutField(c, counted.item, "item", word, layoutOffset(start, itemOffset), path, reject)...)
	loop = append(loop,
		sAssign(items, ePrim("append", eVar(items), eVar("item"))),
		sAssign("itemIndex", ePrim("add", i, layoutInt(1))),
	)
	body = append(body, sWhile(ePrim("lt", i, count), nil, loop))
	if counted.textCap != 0 {
		body = append(body, t.decodeLayoutText(textCodec, t.ty(part.field, c), name, items, counted.textCap, start, start-part.width, path, reject)...)
	}
	return body
}

func (t *translator) decodeLayoutField(c *parse.CallExpr, part fixedLayoutPart, name string, word, offset T, path string, reject layoutReject) []T {
	rawName := "raw__" + name
	raw := eVar(rawName)
	var body []T
	body = append(body, sDecl(rawName, tyIntegral, t.layoutBitOrder(word, part.width, part.lsb)))
	if part.reversesBytes() {
		body = append(body, sAssign(rawName, part.reverseBytes(raw)))
	}
	if part.signed {
		body = append(body, sCond(ePrim("le", layoutRadix(part.width-1), raw), []T{
			sAssign(rawName, ePrim("sub", raw, layoutRadix(part.width))),
		}, nil))
	}
	if part.field == nil {
		reason := "ConstantMismatch"
		if part.kind == check.LyReserved {
			reason = "ReservedNotZero"
		}
		body = append(body, reject(ePrim("ne", raw, eVal(valInt(part.constant))), offset, path, reason))
	} else if part.field.Kind == check.TkEnum {
		enum := t.nameOf(part.field)
		matched := "matched__" + name
		body = append(body,
			sDecl(name, t.ty(part.field, c), eVal(valLit(enum, 0))),
			sDecl(matched, tyBoolean, eVal(valBool(false))),
		)
		for ordinal, code := range part.domain.Codes {
			body = append(body, sCond(ePrim("eq", raw, eVal(valInt(code))), []T{
				sAssign(name, eVal(valLit(enum, ordinal))),
				sAssign(matched, eVal(valBool(true))),
			}, nil))
		}
		body = append(body, reject(ePrim("not", eVar(matched)), offset, path, "UnknownCode"))
	} else if part.field.Kind == check.TkReal {
		body = append(body, t.decodeLayoutIeee(c, part, name, raw, offset, path, reject)...)
	} else if part.field.Kind == check.TkDecimal {
		decimalName := "decimal__" + name
		lo, hi := part.field.DecimalUnits()
		scale := part.field.DecScale
		value, valueType := t.layoutDeltaValue(part, raw)
		delta := eVar(decimalName)
		body = append(body,
			sDecl(decimalName, valueType, value),
			reject(ePrim("lt", delta, eVal(valDec(lo, scale))), offset, path, "OutOfRange"),
			reject(ePrim("lt", eVal(valDec(hi, scale)), delta), offset, path, "OutOfRange"),
			sDecl(name, t.ty(part.field, c), delta),
		)
	} else {
		lo, hi := part.storedBounds()
		if part.domain.Lo.Cmp(lo) > 0 {
			body = append(body, reject(ePrim("lt", raw, eVal(valInt(part.domain.Lo))), offset, path, "OutOfRange"))
		}
		if part.domain.Hi.Cmp(hi) < 0 {
			body = append(body, reject(ePrim("lt", eVal(valInt(part.domain.Hi)), raw), offset, path, "OutOfRange"))
		}
		value := raw
		if part.offset != nil && part.offset.Sign() != 0 {
			value = ePrim("add", raw, eVal(valInt(part.offset)))
		}
		switch part.field.Kind {
		case check.TkBoolean:
			value = ePrim("ne", value, layoutInt(0))
		case check.TkChar:
			if part.field.CharSubset {
				break
			}
			// Bind through a checked CodePoint parameter on either side
			// of the gap. The returned type retains the exclusion when
			// the proof joins the two branches.
			checked := t.layoutCheckedCodePoint(value)
			return append(body,
				sDecl(name, tyCodePoint, layoutInt(0)),
				sCond(ePrim("lt", value, layoutInt(0xD800)), []T{sAssign(name, checked)}, []T{
					reject(ePrim("le", value, layoutInt(0xDFFF)), offset, path, "UnknownCode"),
					sAssign(name, checked),
				}),
			)
		}
		body = append(body, sDecl(name, t.ty(part.field, c), value))
	}
	return body
}

func (t *translator) layoutCheckedCodePoint(value T) T {
	const name = "layout'checkedCodePoint"
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, []T{param("value", tyCodePoint, false)}, tyCodePoint,
			nil, nil, []T{sRet(eVar("value"))}))
	}
	return eCall(name, []T{value})
}

// layoutDeltaValue represents every wire code at the field's units so the
// decoder can check the declared decimal bounds before constructing the field.
func (t *translator) layoutDeltaValue(part fixedLayoutPart, raw T) (T, T) {
	lo, hi := part.storedBounds()
	offset := part.offset
	if offset == nil {
		offset = big.NewInt(0)
	}
	lo.Add(lo, offset).Mul(lo, part.multiple)
	hi.Add(hi, offset).Mul(hi, part.multiple)
	limit := maxBig(new(big.Int).Abs(lo), new(big.Int).Abs(hi))
	maximum := new(big.Int).Lsh(big.NewInt(1), uint(max(1, limit.BitLen())))
	maximum.Sub(maximum, big.NewInt(1))
	minimum := new(big.Int).Neg(maximum)
	integral := tyDecimal("", 0, minimum, maximum)
	name := t.intToDecimalBoundFn(limit, 0, "layoutUnits", integral)
	units := ePrim("add", raw, eVal(valInt(offset)))
	if part.multiple.Cmp(big.NewInt(1)) != 0 {
		units = ePrim("mul", units, eVal(valInt(part.multiple)))
	}
	scale := part.field.DecScale
	value := ePrim("mul", eCall(name, []T{units}), eVal(valDec(big.NewInt(1), scale)))
	return value, tyDecimal("", scale, minimum, maximum)
}
