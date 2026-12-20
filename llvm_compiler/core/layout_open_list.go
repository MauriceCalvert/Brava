package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// A layoutOpenList has whole-byte elements ending at the message boundary,
// a disjoint sentinel, or a one-byte size preceding the list.
type layoutOpenList struct {
	name    string
	field   *check.TypeInfo
	item    fixedLayoutPart
	until   *big.Int
	sized   bool
	trailer *fixedLayoutPart
}

func checkedLayoutOpenList(gt *check.TypeInfo) *layoutOpenList {
	if gt.Kind != check.TkGroup || gt.Layout == nil {
		return nil
	}
	lines, order, ok := fixedLayoutLines(gt)
	if !ok || len(lines) == 0 || order != (layoutOrder{}) {
		return nil
	}
	var sized bool
	var size check.LayoutLineSpec
	if lines[0].Kind == check.LySize {
		size, lines, sized = lines[0], lines[1:], true
		if size.Bad != "" || !size.InBytes || size.Width != 8 || len(lines) == 0 {
			return nil
		}
	}
	line := lines[0]
	fields := make(map[string]*check.TypeInfo, len(gt.Fields))
	for _, f := range gt.Fields {
		fields[f.Name] = f.Type
	}
	field := fields[line.Name]
	if line.Kind != check.LyField || !line.Each || line.Times >= 0 ||
		line.ToEnd == (line.Until != nil) || field == nil || field.Kind != check.TkSequence ||
		check.IsBounded(field) || check.IsText(field) || len(lines) != len(fields) ||
		sized && (size.Name != line.Name || !line.ToEnd) || !sized && len(lines) != 1 || len(lines) > 2 {
		return nil
	}
	until := line.Until
	line.Each, line.ToEnd, line.Until = false, false, nil
	item, ok := fixedLayoutOctet(typeArg(field, field.Elem, 0), line, order)
	if !ok || until != nil && (until.Sign() < 0 || until.BitLen() > 8 ||
		item.domain.Lo.Cmp(until) <= 0 && item.domain.Hi.Cmp(until) >= 0) {
		return nil
	}
	open := &layoutOpenList{name: line.Name, field: field, item: item, until: until, sized: sized}
	if len(lines) == 2 {
		trailer, ok := fixedLayoutOctet(fields[lines[1].Name], lines[1], order)
		if !ok || trailer.name == open.name {
			return nil
		}
		open.trailer = &trailer
	}
	return open
}

func (t *translator) layoutEncodeOpenList(c *parse.CallExpr, gt *check.TypeInfo, open *layoutOpenList) (T, bool) {
	rt := t.typeOf(c)
	schema, ok := t.layoutErrorResult(rt, false, "CountTooLarge")
	if !ok {
		return nil, false
	}
	byteType := check.BuiltinTypes()["Byte"]
	listType := tyList(t.ty(byteType, c))
	conv := t.convFn(byteType, c)
	items, pos := eVar("items"), eVar("itemIndex")
	count := ePrim("count", items)
	field := eField(eVar("record"), open.name)
	body := []T{
		sDecl("items", t.ty(open.field, c), field),
		sDecl("bytes", listType, eVal(valList(nil))),
	}
	if open.sized {
		path := gt.Layout.Name.Name + "." + open.name
		body = append(body,
			sCond(ePrim("lt", layoutInt(255), count), []T{schema.reject(t, nil, path, "CountTooLarge")}, nil),
			layoutAppendByte(conv, count),
		)
	}
	body = append(body,
		sDecl("bits", tyIntegral, layoutInt(0)),
		sDecl("itemIndex", tyIntegral, layoutInt(1)),
	)
	loop := t.encodeLayoutField(open.item, "item", "", ePrim("index", items, pos), nil)
	loop = append(loop,
		t.layoutAppendOctet(conv, layoutInt(1), false),
		sAssign("bits", layoutInt(0)),
		sAssign("itemIndex", ePrim("add", pos, layoutInt(1))),
	)
	body = append(body, sWhile(ePrim("le", pos, count), []T{ePrim("le", layoutInt(1), pos)}, loop))
	if open.until != nil {
		body = append(body, layoutAppendByte(conv, eVal(valInt(open.until))))
	}
	if open.trailer != nil {
		field := eField(eVar("record"), open.trailer.name)
		body = append(body, t.encodeLayoutField(*open.trailer, "trailer", "", field, nil)...)
		body = append(body, t.layoutAppendOctet(conv, layoutInt(1), false))
	}
	answer := eInject("Ok", eRecord("Ok", []string{"value"}, []T{eVar("bytes")}))
	body = append(body, sRet(answer))
	paramType, result := t.ty(gt, c), t.ty(rt, c)
	key, _ := Encode(map[string]T{"type": paramType, "body": list(body)})
	name := fmt.Sprintf("layoutEncode'%x", hashOf(string(key)))
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, []T{param("record", paramType, false)}, result, nil, nil, body))
	}
	return eCall(name, []T{t.expr(c.Args[0].Value)}), true
}

func (t *translator) layoutDecodeOpenList(c *parse.CallExpr, gt *check.TypeInfo, open *layoutOpenList) (T, bool) {
	rt := t.typeOf(c)
	schema, ok := t.layoutErrorResult(rt, true, "Truncated", "OutOfRange", "SizeMismatch")
	if !ok {
		return nil, false
	}
	reject := func(cond, offset T, path, reason string) T {
		return sCond(cond, []T{schema.reject(t, offset, path, reason)}, nil)
	}
	owner := gt.Layout.Name.Name
	path := owner + "." + open.name
	bytes, pos := eVar("bytes"), eVar("itemIndex")
	items, complete := eVar("items"), eVar("complete")
	size := ePrim("count", bytes)
	wireOctet := ePrim("index", bytes, pos)
	offset := ePrim("mul", ePrim("sub", pos, layoutInt(1)), layoutInt(8))
	start, end := layoutInt(1), size
	var body []T
	if open.sized {
		start, end = layoutInt(2), eVar("extentEnd")
		body = append(body,
			reject(ePrim("lt", size, layoutInt(1)), layoutInt(0), path, "Truncated"),
			sDecl("extentEnd", tyIntegral, ePrim("add", layoutInt(1), ePrim("index", bytes, layoutInt(1)))),
			reject(ePrim("lt", size, end), layoutInt(8), path, "Truncated"),
		)
	}
	body = append(body,
		sDecl("items", t.ty(open.field, c), eVal(valList(nil))),
		sDecl("itemIndex", tyIntegral, start),
	)
	more := ePrim("le", pos, end)
	invariants := []T{ePrim("le", start, pos), ePrim("le", end, size), ePrim("le", pos, ePrim("add", end, layoutInt(1)))}
	loop := t.decodeLayoutField(c, open.item, "item", wireOctet, offset, path, reject)
	loop = append(loop, sAssign("items", ePrim("append", items, eVar("item"))))
	if open.until != nil {
		body = append(body, sDecl("complete", tyBoolean, eVal(valBool(false))))
		more = ePrim("and", ePrim("not", complete), more)
		isTerminator := ePrim("eq", wireOctet, eVal(valInt(open.until)))
		loop = []T{sCond(isTerminator, []T{sAssign("complete", eVal(valBool(true)))}, loop)}
	}
	loop = append(loop, sAssign("itemIndex", ePrim("add", pos, layoutInt(1))))
	body = append(body, sWhile(more, invariants, loop))
	if open.until != nil {
		body = append(body, reject(ePrim("not", complete), offset, path, "Truncated"))
	}
	if open.trailer != nil {
		trailerPath := owner + "." + open.trailer.name
		body = append(body, reject(ePrim("lt", size, pos), offset, trailerPath, "Truncated"))
		body = append(body, t.decodeLayoutField(c, *open.trailer, "trailer", wireOctet, offset, trailerPath, reject)...)
		body = append(body, sAssign("itemIndex", ePrim("add", pos, layoutInt(1))))
	}
	body = append(body, reject(ePrim("le", pos, size), offset, owner, "SizeMismatch"))
	var names []string
	var values []T
	for _, f := range t.layout(gt) {
		names = append(names, f.Name)
		if f.Name == open.name {
			values = append(values, items)
		} else {
			values = append(values, eVar("trailer"))
		}
	}
	record := eRecord(t.nameOf(gt), names, values)
	body = append(body, sRet(eInject("Ok", eRecord("Ok", []string{"value"}, []T{record}))))
	byteType := check.BuiltinTypes()["Byte"]
	paramType, result := tyList(t.ty(byteType, c)), t.ty(rt, c)
	key, _ := Encode(map[string]T{"type": result, "body": list(body)})
	name := fmt.Sprintf("layoutDecode'%x", hashOf(string(key)))
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, []T{param("bytes", paramType, false)}, result, nil, nil, body))
	}
	return eCall(name, []T{t.expr(c.Args[1].Value)}), true
}
