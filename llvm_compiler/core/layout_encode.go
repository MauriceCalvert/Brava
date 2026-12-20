package core

import (
	"fmt"
	"math/big"
	"math/bits"

	"bravac/check"
	"bravac/parse"
)

// layoutEncode translates both Layout encoders and the eligible Raw encoder.
func (t *translator) layoutEncode(c *parse.CallExpr) (T, bool) {
	raw := check.HardwareRawOp(t.cr, c) == "encode"
	op := check.LayoutCallOp(t.cr, c)
	if len(c.Args) != 1 || !positionalArgs(c) || !raw && op != "encode" && op != "encode_checked" {
		return nil, false
	}
	gt := t.layoutDomain(c, "encode")
	if gt == nil {
		return nil, false
	}
	partial := check.LayoutEncodeIsPartial(gt)
	if partial && (t.proof || raw) {
		return nil, false
	}
	if op != "encode_checked" || partial {
		return t.layoutEncodeValue(c, gt, raw, partial)
	}
	result := t.typeOf(c)
	if _, ok := t.layoutErrorResult(result, false); !ok {
		return nil, false
	}
	encoded, ok := t.layoutEncodeValue(c, gt, false, false)
	if !ok {
		return nil, false
	}
	// A total encoding can only return Ok. Keep the result type on the
	// helper so the wrapper can also be used as a case scrutinee.
	resultType := t.ty(result, c)
	key, _ := Encode(resultType)
	name := fmt.Sprintf("layoutEncodeChecked'%x", hashOf(string(key)))
	if !t.genDone[name] {
		t.genDone[name] = true
		bytes := tyList(t.ty(check.BuiltinTypes()["Byte"], c))
		ok := eInject("Ok", eRecord("Ok", []string{"value"}, []T{eVar("bytes")}))
		t.gen = append(t.gen, fn(name, []T{param("bytes", bytes, false)}, resultType, nil, nil, []T{sRet(ok)}))
	}
	return eCall(name, []T{encoded}), true
}

// layoutEncodeValue writes fixed scalar fields and bounded list extents in
// the checked bit and byte order.
func (t *translator) layoutEncodeValue(c *parse.CallExpr, gt *check.TypeInfo, raw, partial bool) (T, bool) {
	if check.IsText(gt) {
		return t.layoutEncodeString(c, gt, raw)
	}
	if list := defaultLayoutVarintList(gt); list != nil && !partial {
		return t.layoutEncodeVarintList(c, gt, list, raw), true
	}
	if open := checkedLayoutOpenList(gt); open != nil && partial {
		return t.layoutEncodeOpenList(c, gt, open)
	}
	layout, ok := fixedLayoutParts(gt, !t.proof)
	if !ok || t.proof && layout.needsIeeeConversion() || raw && !rawFixedLayout(layout) ||
		partial && (layout.varint != nil || layout.optionalWidth != 0 || layout.tagged != nil && layout.tagged.sizeWidth == 0) {
		return nil, false
	}

	parts, total, counted := layout.parts, layout.bits, layout.list
	textCodec := ""
	if counted != nil && counted.textCap != 0 {
		textCodec, ok = t.layoutTextCodec("text_bytes")
		if !ok {
			return nil, false
		}
	}
	byteType := check.BuiltinTypes()["Byte"]
	listType := tyList(t.ty(byteType, c))
	result := listType
	var reject layoutReject
	if raw {
		result = t.rawBytesType(c)
	}
	if partial {
		rt := t.typeOf(c)
		schema, ok := t.layoutErrorResult(rt, false, "CountTooLarge", "SizeMismatch", "OutOfRange")
		if !ok {
			return nil, false
		}
		result = t.ty(rt, c)
		reject = func(cond, _ T, path, reason string) T {
			return sCond(cond, []T{schema.reject(t, nil, path, reason)}, nil)
		}
	}
	owner := t.nameOf(gt)
	if gt.Layout != nil {
		owner = gt.Layout.Name.Name
	}
	body := []T{sDecl("bits", tyIntegral, layoutInt(0))}
	if layout.optionalWidth != 0 {
		body = append(body, layoutOptionalWidthDecl(layout.optionalWidth))
	}
	for i, part := range parts {
		if part.kind == check.LyPeek {
			continue
		}
		name := fmt.Sprintf("field%d", i)
		path := owner + "." + part.name
		field := eVar("record")
		if !layout.scalar {
			field = eField(field, part.name)
		}
		if counted != nil && i == counted.index {
			body = append(body, t.encodeLayoutList(c, part, counted, path, field, textCodec, reject)...)
		} else if part.optional != nil {
			body = append(body, t.encodeLayoutOptional(part, name, path, field, reject))
		} else {
			body = append(body, t.encodeLayoutField(part, name, path, field, reject)...)
		}
	}

	conv := t.convFn(byteType, c)
	var require, ensure []T
	if counted != nil && counted.bounded {
		// The Core List type erases the source capacity. Recover that bound
		// for the count header and the generated loop.
		field := parts[counted.index].name
		count := ePrim("count", eField(eVar("record"), field))
		capacity := counted.maxCount
		if counted.textCap != 0 {
			capacity = counted.textCap
		}
		require = []T{ePrim("le", count, layoutInt(capacity))}
	}
	if layout.tagged != nil {
		arms, commonOctets := t.encodeLayoutUnion(layout.tagged, total, listType, conv, partial)
		body = append(body, arms...)
		if commonOctets >= 0 && !partial {
			ensure = []T{ePrim("eq", ePrim("count", eVar("result")), layoutInt(commonOctets))}
		}
	} else {
		body = append(body, sDecl("bytes", listType, eVal(valList(nil))))
		octets := (total + 7) / 8
		if layout.optionalWidth != 0 {
			body = append(body, sCond(layoutHasOptionalPayload(),
				t.layoutEmitFixedOctets(conv, total+layout.optionalWidth, layout.lsb),
				t.layoutEmitFixedOctets(conv, total, layout.lsb)))
		} else if counted == nil {
			body = append(body, t.layoutEmitFixedOctets(conv, total, layout.lsb)...)
			if layout.varint != nil {
				field := eField(eVar("record"), layout.varint.name)
				body = append(body, encodeLayoutVarint(conv, field, layout.varint.domain.Hi)...)
			}
		} else {
			body = append(body, t.layoutEmitVariableOctets(conv, total, listType, layout.lsb)...)
		}
		answer := eVar("bytes")
		if partial {
			answer = eInject("Ok", eRecord("Ok", []string{"value"}, []T{answer}))
		} else if raw {
			answer = eRecord(byteBackedRawName, []string{"bytes", "bits"}, []T{answer, layoutInt(total)})
			ensure = []T{ePrim("eq", eField(eVar("result"), "bits"), layoutInt(total))}
		} else if counted == nil && layout.varint == nil && layout.optionalWidth == 0 {
			// The fixed body appends exactly one byte per octet. Carry that
			// length to callers using a subscript.
			ensure = []T{ePrim("eq", ePrim("count", eVar("result")), layoutInt(octets))}
		}
		body = append(body, sRet(answer))
	}
	paramType := t.ty(gt, c)
	// Two structurally identical Core records can have different wire layouts.
	key, _ := Encode(map[string]T{"type": paramType, "body": list(body)})
	name := fmt.Sprintf("layoutEncode'%x", hashOf(string(key)))
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, []T{param("record", paramType, false)}, result, require, ensure, body))
	}
	return eCall(name, []T{t.expr(c.Args[0].Value)}), true
}

// layoutDomain reads the checked type witness in the current generic instance.
func (t *translator) layoutDomain(c *parse.CallExpr, op string) *check.TypeInfo {
	gt := check.LayoutCallType(t.cr, c, op)
	if gt != nil && t.subst != nil {
		gt = check.SubstituteInstance(t.cr, gt, t.subst)
	}
	if gt == nil || hasTypeParam(gt, map[*check.TypeInfo]bool{}) {
		return nil
	}
	if check.IsText(gt) && !check.IsBounded(gt) {
		return gt
	}
	switch gt.Kind {
	case check.TkByte:
		return gt
	case check.TkGroup:
		if t.plainGroup(gt) {
			return gt
		}
		// Proof mode represents an imported concrete group structurally.
		// Its checked explicit layout still gives the encoder's field and length facts.
		if t.proof && op == "encode" && gt.Layout != nil && gt.InstanceOf == nil {
			return gt
		}
	case check.TkClass:
		ci := t.classOf(gt)
		if gt.Layout != nil && ci != nil && !ci.releasable && len(ci.decl.Params) == 0 {
			return gt
		}
	}
	return nil
}

func (t *translator) encodeLayoutField(part fixedLayoutPart, name, path string, word T, reject layoutReject) []T {
	var body []T
	if part.field == nil {
		word = eVal(valInt(part.constant))
	} else {
		switch part.field.Kind {
		case check.TkBoolean:
			word = t.boolToInt(word)
		case check.TkReal:
			word = t.encodeLayoutIeee(part, word)
		case check.TkDecimal:
			word = decimalUnitsExpr(word, part.field.DecScale)
			if part.multiple.Cmp(big.NewInt(1)) != 0 {
				slot := name + "__units"
				body = append(body, sDecl(slot, tyIntegral, word))
				unit := eVal(valInt(part.multiple))
				body = append(body, reject(ePrim("ne", ePrim("rem", eVar(slot), unit), layoutInt(0)), nil, path, "OutOfRange"))
				word = ePrim("quot", eVar(slot), unit)
			}
		case check.TkEnum:
			slot := name + "__wire"
			enum := t.nameOf(part.field)
			var patterns []T
			var branches [][]T
			for ordinal, code := range part.domain.Codes {
				patterns = append(patterns, patLit(enum, ordinal))
				branches = append(branches, []T{sAssign(slot, eVal(valInt(code)))})
			}
			body = append(body, sDecl(slot, tyIntegral, layoutInt(0)), sCase(word, patterns, branches))
			word = eVar(slot)
		}
		if part.offset != nil && part.offset.Sign() != 0 {
			word = ePrim("sub", word, eVal(valInt(part.offset)))
		}
	}
	if part.signed {
		word = ePrim("rem", word, layoutRadix(part.width))
	}
	if part.reversesBytes() {
		slot := name + "__stored"
		body = append(body, sDecl(slot, tyIntegral, word))
		word = part.reverseBytes(eVar(slot))
	}
	return append(body, layoutAppendWord(t.layoutBitOrder(word, part.width, part.lsb), part.width))
}

func (t *translator) encodeLayoutList(c *parse.CallExpr, part fixedLayoutPart, list *fixedLayoutList, path string, field T, textCodec string, reject layoutReject) []T {
	items, i := eVar("items"), eVar("itemIndex")
	count := ePrim("count", items)
	maximum := layoutInt(list.maxCount)
	itemsType := t.ty(part.field, c)
	if list.textCap != 0 {
		itemsType = tyList(t.ty(list.item.field, c))
		field = eCall(textCodec, []T{field})
	}
	body := []T{sDecl("items", itemsType, field)}
	if list.times < 0 && !list.bounded {
		body = append(body, reject(ePrim("lt", maximum, count), nil, path, "CountTooLarge"))
	} else if list.times >= 0 {
		body = append(body, reject(ePrim("ne", maximum, count), nil, path, "SizeMismatch"))
	}
	payload := eVar("listBits")
	body = append(body, sDecl("listBits", tyIntegral, ePrim("mul", count, layoutInt(list.item.width))))
	if list.sizeWidth > 0 {
		// The native encoder checks count first and patches this size
		// after the payload. With total elements the size is known here.
		unit := layoutInt(8)
		size := ePrim("quot", payload, unit)
		sizeLimit := layoutInt(1<<uint(list.sizeWidth) - 1)
		body = append(body,
			reject(ePrim("ne", ePrim("rem", payload, unit), layoutInt(0)), nil, path, "SizeMismatch"),
			reject(ePrim("lt", sizeLimit, size), nil, path, "CountTooLarge"),
			layoutAppendWord(t.layoutBitOrder(size, list.sizeWidth, part.lsb), list.sizeWidth),
		)
	}
	if list.times < 0 {
		body = append(body, layoutAppendWord(t.layoutBitOrder(count, part.width, part.lsb), part.width))
	}
	index := tyRange("", big.NewInt(1), big.NewInt(list.maxCount+1))
	var invariant []T
	if list.textCap != 0 {
		index = tyIntegral
		invariant = []T{ePrim("le", layoutInt(1), i)}
	}
	body = append(body, sDecl("itemIndex", index, layoutInt(1)))
	loop := t.encodeLayoutField(list.item, "item", path, ePrim("index", items, i), reject)
	loop = append(loop, sAssign("itemIndex", ePrim("add", i, layoutInt(1))))
	return append(body, sWhile(ePrim("le", i, count), invariant, loop))
}

func layoutAppendWord(word T, width int64) T {
	return sAssign("bits", ePrim("add", ePrim("mul", eVar("bits"), layoutRadix(width)), word))
}

func layoutAppendByte(conv string, word T) T {
	return sAssign("bytes", ePrim("append", eVar("bytes"), eCall(conv, []T{word})))
}

func (t *translator) layoutAppendOctet(conv string, divisor T, lsb bool) T {
	octet := ePrim("rem", ePrim("quot", eVar("bits"), divisor), layoutInt(256))
	return layoutAppendByte(conv, t.layoutBitOrder(octet, 8, lsb))
}

func (t *translator) layoutEmitFixedOctets(conv string, total int64, lsb bool) []T {
	octets := (total + 7) / 8
	var body []T
	if pad := octets*8 - total; pad != 0 {
		body = append(body, sAssign("bits", ePrim("mul", eVar("bits"), layoutRadix(pad))))
	}
	for i := octets; i > 0; i-- {
		body = append(body, t.layoutAppendOctet(conv, layoutRadix(8*(i-1)), lsb))
	}
	return body
}

func (t *translator) layoutEmitVariableOctets(conv string, fixedBits int64, listType T, lsb bool) []T {
	total := ePrim("add", layoutInt(fixedBits), eVar("listBits"))
	octets, bits, bytes := eVar("octets"), eVar("bits"), eVar("bytes")
	n := ePrim("quot", ePrim("add", total, layoutInt(7)), layoutInt(8))
	pad := ePrim("rem", ePrim("neg", total), layoutInt(8))
	base := layoutInt(256)
	word := t.layoutBitOrder(ePrim("rem", bits, base), 8, lsb)
	head := eVar("headOctet")
	// Take each low octet with the same positive divisor.
	return []T{
		sDecl("octets", tyIntegral, n),
		sAssign("bits", ePrim("mul", bits, ePrim("ipow", layoutInt(2), pad))),
		sWhile(ePrim("lt", layoutInt(0), octets), nil, []T{
			sDecl("headOctet", listType, eVal(valList(nil))),
			sAssign("headOctet", ePrim("append", head, eCall(conv, []T{word}))),
			sAssign("bytes", ePrim("concat", head, bytes)),
			sAssign("bits", ePrim("quot", bits, base)),
			sAssign("octets", ePrim("sub", octets, layoutInt(1))),
		}),
	}
}

type layoutOrder struct {
	lsb, little bool
}

func fixedLayoutLines(gt *check.TypeInfo) ([]check.LayoutLineSpec, layoutOrder, bool) {
	if gt.Layout == nil {
		lines := make([]check.LayoutLineSpec, 0, len(gt.Fields))
		for _, field := range gt.Fields {
			lines = append(lines, check.LayoutLineSpec{Kind: check.LyBare, Name: field.Name, Width: -1, Times: -1})
		}
		return lines, layoutOrder{}, true
	}
	var order layoutOrder
	byteOrder := ""
	for _, opt := range gt.Layout.Options {
		switch opt.Name {
		case "little_endian", "big_endian":
			byteOrder = opt.Name
		case "lsb_first":
			order.lsb = true
		case "msb_first":
		default:
			return nil, layoutOrder{}, false
		}
	}
	order.little = byteOrder == "little_endian" || byteOrder == "" && order.lsb
	lines := make([]check.LayoutLineSpec, 0, len(gt.Layout.Lines))
	for _, line := range gt.Layout.Lines {
		lines = append(lines, check.ParseLayoutLine(line))
	}
	return lines, order, true
}

// A part is a scalar field with its checked stored domain, a constant,
// a peek, or reserved bits. Width and offset are shared by the two Core codec directions.
type fixedLayoutPart struct {
	kind     check.LayoutLineKind
	name     string
	width    int64
	constant *big.Int
	field    *check.TypeInfo
	offset   *big.Int
	multiple *big.Int
	domain   check.LayoutDomain
	optional *layoutOptional
	signed   bool
	little   bool
	lsb      bool
}

// fixedLayoutList records fixed-width elements with a count or a fixed repetition.
type fixedLayoutList struct {
	index     int
	item      fixedLayoutPart
	maxCount  int64
	times     int64
	sizeWidth int64
	textCap   int64
	bounded   bool
}

// Native reads an implicit range or character element at a time.
// Its domain error can precede truncation of a later item.
func (ls *fixedLayoutList) readsEachItem() bool {
	return ls.bounded && (ls.item.field.Kind == check.TkRange || layoutAsciiChar(ls.item.field))
}

type fixedLayout struct {
	parts         []fixedLayoutPart
	bits          int64
	list          *fixedLayoutList
	tagged        *fixedLayoutUnion
	varint        *layoutVarint
	optionalWidth int64
	lsb           bool
	scalar        bool
}

func fixedLayoutParts(gt *check.TypeInfo, allowList bool) (fixedLayout, bool) {
	if gt.Kind == check.TkByte {
		line := check.LayoutLineSpec{Kind: check.LyBare, Width: -1, Times: -1}
		part, ok := fixedLayoutWord(gt, line, layoutOrder{})
		return fixedLayout{parts: []fixedLayoutPart{part}, bits: part.width, scalar: true}, ok
	}
	lines, order, ok := fixedLayoutLines(gt)
	if !ok {
		return fixedLayout{}, false
	}
	fields := make(map[string]*check.TypeInfo, len(gt.Fields))
	for _, field := range gt.Fields {
		fields[field.Name] = field.Type
	}
	parts := make([]fixedLayoutPart, 0, len(lines))
	var total, optionalWidth int64
	var counted *fixedLayoutList
	hasOptional := false
	for i := 0; i < len(lines); i++ {
		line := lines[i]
		ft := fields[line.Name]
		if line.Kind == check.LyPresent {
			if i+1 >= len(lines) || counted != nil || order != (layoutOrder{}) {
				return fixedLayout{}, false
			}
			part, ok := checkedLayoutOptional(ft, line, lines[i+1], order)
			if !ok {
				return fixedLayout{}, false
			}
			if part.hasPresenceBit() {
				if optionalWidth != 0 {
					return fixedLayout{}, false
				}
				optionalWidth = part.width
			}
			hasOptional = true
			parts = append(parts, part)
			total += part.consumedWidth()
			i++
			continue
		}
		if line.Kind == check.LyAlign && hasOptional && i == len(lines)-1 &&
			line.Bad == "" && line.Width == 8 {
			continue
		}
		if allowList && !hasOptional && counted == nil && ft != nil && ft.Kind == check.TkSequence {
			var part fixedLayoutPart
			var item fixedLayoutPart
			var times, maxCount, sizeWidth, textCap int64
			bounded := false
			if line.Kind == check.LySize {
				if i+2 >= len(lines) || line.Bad != "" || !line.InBytes || line.Width < 1 || line.Width > 8 ||
					lines[i+1].Kind != check.LyCount || lines[i+1].Name != line.Name {
					return fixedLayout{}, false
				}
				sizeWidth = line.Width
				i++
				line = lines[i]
			}
			switch {
			case line.Kind == check.LyBare && check.IsBounded(ft) && ft.BoundedCap <= 255:
				elem := typeArg(ft, ft.Elem, 0)
				times, maxCount, bounded = -1, ft.BoundedCap, true
				if check.IsText(ft) {
					if ft.BoundedCap > 63 {
						return fixedLayout{}, false
					}
					textCap, maxCount = ft.BoundedCap, 4*ft.BoundedCap
					elem = check.BuiltinTypes()["Byte"]
				}
				if elem == nil || elem.Kind != check.TkByte && elem.Kind != check.TkRange && !layoutAsciiChar(elem) {
					return fixedLayout{}, false
				}
				item, ok = fixedLayoutWord(elem, line, order)
				if !ok || item.width > 8 {
					return fixedLayout{}, false
				}
				part = fixedLayoutPart{
					kind: check.LyCount, name: line.Name, field: ft, lsb: order.lsb,
					width: int64(bits.Len64(uint64(maxCount))),
				}
			case line.Kind == check.LyCount && i+1 < len(lines):
				next := lines[i+1]
				if line.Bad != "" || line.Varint || line.Signed || line.Width < 1 || line.Width > 8 ||
					check.IsBounded(ft) || next.Kind != check.LyField || next.Name != line.Name || !next.Each {
					return fixedLayout{}, false
				}
				next.Each = false
				item, ok = fixedLayoutWord(typeArg(ft, ft.Elem, 0), next, order)
				times, maxCount = -1, 1<<uint(line.Width)-1
				part = fixedLayoutPart{kind: check.LyCount, name: line.Name, width: line.Width, field: ft, lsb: order.lsb}
				i++
			case line.Kind == check.LyField && line.Each && line.Times >= 0 && line.Times <= 255:
				times, maxCount = line.Times, line.Times
				line.Each, line.Times = false, -1
				item, ok = fixedLayoutWord(typeArg(ft, ft.Elem, 0), line, order)
				part = fixedLayoutPart{kind: check.LyField, name: line.Name, field: ft, lsb: order.lsb}
			default:
				return fixedLayout{}, false
			}
			if !ok || item.width == 0 ||
				sizeWidth > 0 && item.multiple != nil && item.multiple.Cmp(big.NewInt(1)) != 0 {
				return fixedLayout{}, false
			}
			counted = &fixedLayoutList{index: len(parts), item: item, maxCount: maxCount, times: times, sizeWidth: sizeWidth, textCap: textCap, bounded: bounded}
			parts = append(parts, part)
			total += part.width + sizeWidth
			continue
		}
		if line.Kind == check.LyTag && i == len(lines)-2 && !hasOptional && counted == nil && order == (layoutOrder{}) &&
			lines[i+1].Kind == check.LyBare && lines[i+1].Name == line.Name {
			tagged, ok := fixedInlineUnionLayout(ft, line, gt.Layout.Name.Name)
			if !ok || tagged.maxBits > 256-total {
				return fixedLayout{}, false
			}
			return fixedLayout{parts: parts, bits: total, tagged: tagged}, true
		}
		if ft != nil && ft.Kind == check.TkUnion && line.Kind == check.LyBare &&
			i == len(lines)-2 && !hasOptional && counted == nil && order == (layoutOrder{}) && total%8 == 0 {
			trailerLine := lines[i+1]
			trailer, ok := fixedLayoutOctet(fields[trailerLine.Name], trailerLine, order)
			if !ok {
				return fixedLayout{}, false
			}
			tagged, ok := fixedSizedUnionLayout(ft, line.Name, trailer)
			if !ok || tagged.maxBits > 256-total {
				return fixedLayout{}, false
			}
			return fixedLayout{parts: parts, bits: total, tagged: tagged}, true
		}
		if ft != nil && ft.Kind == check.TkUnion && line.Kind == check.LyBare &&
			i == len(lines)-1 && !hasOptional && counted == nil && order == (layoutOrder{}) {
			tagged, ok := fixedUnionLayout(ft, line.Name)
			if !ok || tagged.maxBits > 256-total {
				return fixedLayout{}, false
			}
			return fixedLayout{parts: parts, bits: total, tagged: tagged}, true
		}
		if line.Varint {
			varint, ok := checkedLayoutVarint(ft, line)
			if !ok || i != len(lines)-1 || hasOptional || counted != nil || total%8 != 0 {
				return fixedLayout{}, false
			}
			return fixedLayout{parts: parts, bits: total, varint: varint, lsb: order.lsb}, true
		}
		part, ok := fixedLayoutWord(ft, line, order)
		if !ok || part.consumedWidth() > 256-total {
			return fixedLayout{}, false
		}
		parts = append(parts, part)
		total += part.consumedWidth()
	}
	if total+optionalWidth > 256 {
		return fixedLayout{}, false
	}
	return fixedLayout{parts: parts, bits: total, list: counted, optionalWidth: optionalWidth, lsb: order.lsb}, true
}

func fixedLayoutOctet(field *check.TypeInfo, line check.LayoutLineSpec, order layoutOrder) (fixedLayoutPart, bool) {
	if field == nil || field.Kind != check.TkRange && field.Kind != check.TkByte || line.Signed ||
		line.Kind != check.LyField && line.Kind != check.LyBare {
		return fixedLayoutPart{}, false
	}
	part, ok := fixedLayoutWord(field, line, order)
	return part, ok && part.width == 8
}

func fixedLayoutWord(ft *check.TypeInfo, sp check.LayoutLineSpec, order layoutOrder) (fixedLayoutPart, bool) {
	part := fixedLayoutPart{kind: sp.Kind, name: sp.Name, width: sp.Width, signed: sp.Signed, little: order.little, lsb: order.lsb}
	if sp.Bad != "" {
		return fixedLayoutPart{}, false
	}
	switch sp.Endian {
	case "little_endian":
		part.little = true
	case "big_endian":
		part.little = false
	case "":
	default:
		return fixedLayoutPart{}, false
	}
	switch sp.Kind {
	case check.LyReserved:
		part.constant = big.NewInt(0)
		return part, sp.Width > 0 && sp.Width <= 64
	case check.LyConst, check.LyPeek:
		if sp.Value == nil || sp.Value.Sign() < 0 || int64(sp.Value.BitLen()) > sp.Width {
			return fixedLayoutPart{}, false
		}
		part.constant = sp.Value
		return part, sp.Width > 0 && sp.Width <= 64
	case check.LyBare, check.LyField:
	default:
		return fixedLayoutPart{}, false
	}
	if sp.Varint || sp.Each || sp.Times >= 0 || sp.ToEnd || sp.Until != nil || sp.Sentinel != nil || sp.InBytes {
		return fixedLayoutPart{}, false
	}
	if ft == nil {
		return fixedLayoutPart{}, false
	}
	if ft.Kind == check.TkReal {
		return fixedLayoutIeee(part, sp, ft)
	}
	if sp.Ieee {
		return fixedLayoutPart{}, false
	}
	if ft.Kind == check.TkEnum {
		return fixedLayoutEnum(part, sp, ft)
	}
	if ft.Kind == check.TkChar && (ft.CharSubset && !layoutAsciiChar(ft) || sp.Signed || sp.Offset != nil || sp.Width > 64) {
		return fixedLayoutPart{}, false
	}
	switch {
	case ft.Kind == check.TkDecimal:
		if sp.Kind == check.LyBare {
			lo, hi, ok := check.LayoutDecimalBounds(ft)
			if !ok {
				return fixedLayoutPart{}, false
			}
			sp.Offset = lo
			sp.Width = int64(new(big.Int).Sub(hi, lo).BitLen())
			places := big.NewInt(int64(ft.DecScale))
			sp.Scale = new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Exp(big.NewInt(10), places, nil))
		}
		if sp.Scale == nil {
			return fixedLayoutPart{}, false
		}
		var ok bool
		part.multiple, ok = check.LayoutScaleMultiple(sp.Scale, ft.DecScale)
		if !ok {
			return fixedLayoutPart{}, false
		}
	case ft.Kind == check.TkBoolean || ft.Kind == check.TkByte || ft.Kind == check.TkChar ||
		check.IsWide(ft) || check.IsWord(ft) ||
		ft.Kind == check.TkRange && !check.IsRangeValue(ft) && !ft.BoundsUnresolved():
		if sp.Kind == check.LyBare {
			lo, hi, ok := check.LayoutScalarBounds(ft)
			if !ok {
				return fixedLayoutPart{}, false
			}
			sp.Offset = lo
			sp.Width = int64(new(big.Int).Sub(hi, lo).BitLen())
		}
	default:
		return fixedLayoutPart{}, false
	}
	if sp.Width < 0 || sp.Width > 128 || sp.Signed && sp.Width == 0 {
		return fixedLayoutPart{}, false
	}
	domain, problem := check.LayoutStoredDomain(sp, ft)
	if problem != "" || domain.Lo == nil || domain.Hi == nil {
		return fixedLayoutPart{}, false
	}
	part.width, part.field, part.offset, part.domain = sp.Width, ft, sp.Offset, domain
	lo, hi := part.storedBounds()
	if domain.Lo.Cmp(lo) < 0 || domain.Hi.Cmp(hi) > 0 {
		return fixedLayoutPart{}, false
	}
	return part, true
}

func fixedLayoutEnum(part fixedLayoutPart, sp check.LayoutLineSpec, ft *check.TypeInfo) (fixedLayoutPart, bool) {
	domain, problem := check.LayoutStoredDomain(sp, ft)
	if sp.Signed || ft.EnumSubset || problem != "" || len(domain.Codes) == 0 || len(domain.Codes) != len(ft.EnumNames) {
		return fixedLayoutPart{}, false
	}
	var width int64
	for _, code := range domain.Codes {
		if code.Sign() < 0 {
			return fixedLayoutPart{}, false
		}
		width = max(width, int64(code.BitLen()))
	}
	if sp.Kind == check.LyBare {
		part.width = width
	}
	if part.width < width || part.width > 64 {
		return fixedLayoutPart{}, false
	}
	part.field, part.domain = ft, domain
	return part, true
}

func (part fixedLayoutPart) consumedWidth() int64 {
	if part.kind == check.LyPeek {
		return 0
	}
	if part.hasPresenceBit() {
		return 1
	}
	return part.width
}

func (part fixedLayoutPart) storedBounds() (*big.Int, *big.Int) {
	width := part.width
	lo := big.NewInt(0)
	if part.signed {
		width--
		lo.Neg(new(big.Int).Lsh(big.NewInt(1), uint(width)))
	}
	hi := new(big.Int).Lsh(big.NewInt(1), uint(width))
	return lo, hi.Sub(hi, big.NewInt(1))
}

func (part fixedLayoutPart) reversesBytes() bool {
	return part.little != part.lsb && part.width >= 16 && part.width%8 == 0
}

// reverseBytes is its own inverse. The field bytes are reversed when
// byte order differs from the stream's bit order.
func (part fixedLayoutPart) reverseBytes(word T) T {
	reversed := layoutInt(0)
	for shift := int64(0); shift < part.width; shift += 8 {
		octet := ePrim("rem", ePrim("quot", word, layoutRadix(shift)), layoutInt(256))
		reversed = ePrim("add", ePrim("mul", reversed, layoutInt(256)), octet)
	}
	return reversed
}

// layoutBitOrder reverses the field's bits for an LSB-first stream.
// The same operation converts between the packed stream and physical bytes.
func (t *translator) layoutBitOrder(word T, width int64, lsb bool) T {
	if !lsb || width <= 1 {
		return word
	}
	name := fmt.Sprintf("layoutReverseBits'%d", width)
	if !t.genDone[name] {
		t.genDone[name] = true
		maximum := new(big.Int).Lsh(big.NewInt(1), uint(width))
		maximum.Sub(maximum, big.NewInt(1))
		result := tyRange("", big.NewInt(0), maximum)
		reversed, remaining := eVar("reversed"), eVar("remaining")
		two := layoutInt(2)
		body := []T{sDecl("reversed", tyIntegral, layoutInt(0)), sDecl("remaining", tyIntegral, eVar("word"))}
		for i := int64(0); i < width; i++ {
			digit := ePrim("rem", remaining, two)
			body = append(body,
				sAssign("reversed", ePrim("add", ePrim("mul", reversed, two), digit)),
				sAssign("remaining", ePrim("quot", remaining, two)),
			)
		}
		body = append(body, sRet(reversed))
		t.gen = append(t.gen, fn(name, []T{param("word", tyIntegral, false)}, result, nil, nil, body))
	}
	return eCall(name, []T{word})
}

func layoutInt(n int64) T {
	return eVal(valInt(big.NewInt(n)))
}

func layoutRadix(width int64) T {
	return eVal(valInt(new(big.Int).Lsh(big.NewInt(1), uint(width))))
}
