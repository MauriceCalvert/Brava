package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// A fixedLayoutUnion is an MSB-first union with fixed scalar variants.
// Its checked tags select scalar-only arms with individually fixed lengths.
type fixedLayoutUnion struct {
	field      string
	owner      string
	ty         *check.TypeInfo
	head, tail []fixedLayoutPart
	arms       []fixedLayoutArm
	tagWidth   int64
	sizeWidth  int64
	sizeUnit   int64 // bits per unit in the size field
	trailer    *fixedLayoutPart
	maxBits    int64
}

type fixedLayoutArm struct {
	tag   string
	code  *big.Int
	parts []fixedLayoutPart
	bits  int64
}

func fixedUnionLayout(ut *check.TypeInfo, field string) (*fixedLayoutUnion, bool) {
	if ut.Layout == nil || len(ut.Cases) == 0 {
		return nil, false
	}
	lines, order, ok := fixedLayoutLines(ut)
	if !ok || order != (layoutOrder{}) {
		return nil, false
	}
	tagged := &fixedLayoutUnion{field: field, owner: ut.Layout.Name.Name, ty: ut}
	var tag check.LayoutLineSpec
	var variant bool
	var shared int64
	for _, line := range lines {
		switch line.Kind {
		case check.LyTag:
			if tag.Width != 0 || variant || line.Width < 1 || line.Width > 64 {
				return nil, false
			}
			tag = line
			shared += tag.Width
		case check.LyVariant:
			if tag.Width == 0 || variant {
				return nil, false
			}
			variant = true
		case check.LyConst, check.LyReserved:
			part, ok := fixedLayoutWord(nil, line, order)
			if !ok || tag.Width != 0 && !variant {
				return nil, false
			}
			shared += part.width
			if variant {
				tagged.tail = append(tagged.tail, part)
			} else {
				tagged.head = append(tagged.head, part)
			}
		default:
			return nil, false
		}
	}
	if tag.Width == 0 || !variant {
		return nil, false
	}
	return fixedLayoutUnionArms(tagged, tag, shared)
}

// fixedInlineUnionLayout uses a tag written by the containing group immediately
// before its terminal field, with the variant fields in their default layouts.
func fixedInlineUnionLayout(ut *check.TypeInfo, tag check.LayoutLineSpec, owner string) (*fixedLayoutUnion, bool) {
	if ut == nil || ut.Kind != check.TkUnion || ut.Layout != nil ||
		len(ut.Cases) == 0 || tag.Bad != "" || tag.Width < 1 || tag.Width > 64 {
		return nil, false
	}
	tagged := &fixedLayoutUnion{field: tag.Name, owner: owner + "." + tag.Name, ty: ut}
	return fixedLayoutUnionArms(tagged, tag, tag.Width)
}

func fixedSizedUnionLayout(ut *check.TypeInfo, field string, trailer fixedLayoutPart) (*fixedLayoutUnion, bool) {
	if ut.Layout == nil || len(ut.Cases) == 0 {
		return nil, false
	}
	lines, order, ok := fixedLayoutLines(ut)
	if !ok || order != (layoutOrder{}) || len(lines) != 3 {
		return nil, false
	}
	tag, size, variant := lines[0], lines[1], lines[2]
	owner := ut.Layout.Name.Name
	if tag.Kind != check.LyTag || tag.Bad != "" || tag.Name != owner || tag.Width < 1 || tag.Width > 8 ||
		size.Kind != check.LySize || size.Bad != "" || size.Name != owner || size.Width < 1 || size.Width > 8 ||
		variant.Kind != check.LyVariant || variant.Bad != "" {
		return nil, false
	}
	unit := int64(1)
	if size.InBytes {
		unit = 8
	}
	tagged := &fixedLayoutUnion{field: field, owner: owner, ty: ut, sizeWidth: size.Width, sizeUnit: unit, trailer: &trailer}
	tagged, ok = fixedLayoutUnionArms(tagged, tag, tag.Width+size.Width+trailer.width)
	if !ok {
		return nil, false
	}
	for _, arm := range tagged.arms {
		if arm.bits%unit != 0 || arm.bits/unit >= 1<<uint(size.Width) {
			return nil, false
		}
	}
	return tagged, true
}

func fixedLayoutUnionArms(tagged *fixedLayoutUnion, tag check.LayoutLineSpec, shared int64) (*fixedLayoutUnion, bool) {
	ut := tagged.ty
	var names []string
	for _, arm := range ut.Cases {
		if arm.Member || arm.Type != nil {
			return nil, false
		}
		names = append(names, arm.Name)
	}
	codes, problems := check.LayoutCodesFor(tag, names, nil)
	if len(problems) != 0 || len(codes) != len(names) {
		return nil, false
	}
	tagged.tagWidth = tag.Width
	for i, variant := range ut.Cases {
		code := codes[i]
		if code.Sign() < 0 || int64(code.BitLen()) > tag.Width {
			return nil, false
		}
		arm := fixedLayoutArm{tag: variant.Name, code: code}
		for _, payload := range variant.Fields {
			implicit := check.LayoutLineSpec{Kind: check.LyBare, Name: payload.Name, Width: -1, Times: -1}
			part, ok := fixedLayoutWord(payload.Type, implicit, layoutOrder{})
			if !ok || part.field.Kind == check.TkReal {
				return nil, false
			}
			arm.parts = append(arm.parts, part)
			arm.bits += part.width
		}
		tagged.maxBits = max(tagged.maxBits, shared+arm.bits)
		tagged.arms = append(tagged.arms, arm)
	}
	return tagged, true
}

func (t *translator) encodeLayoutUnion(tagged *fixedLayoutUnion, start int64, listType T, conv string, partial bool) ([]T, int64) {
	var body []T
	for i, part := range tagged.head {
		body = append(body, t.encodeLayoutField(part, fmt.Sprintf("head%d", i), tagged.owner, nil, nil)...)
		start += part.width
	}
	width := start + tagged.tagWidth + tagged.sizeWidth
	for _, part := range tagged.tail {
		width += part.width
	}
	if tagged.trailer != nil {
		width += tagged.trailer.width
	}
	commonOctets := (width + tagged.arms[0].bits + 7) / 8
	var patterns []T
	var branches [][]T
	for _, arm := range tagged.arms {
		patterns = append(patterns, patTag(arm.tag, "payload"))
		branch := []T{layoutAppendWord(eVal(valInt(arm.code)), tagged.tagWidth)}
		if tagged.sizeWidth != 0 {
			branch = append(branch, layoutAppendWord(layoutInt(arm.bits/tagged.sizeUnit), tagged.sizeWidth))
		}
		for i, part := range arm.parts {
			field := eField(eVar("payload"), part.name)
			branch = append(branch, t.encodeLayoutField(part, fmt.Sprintf("part%d", i), tagged.owner, field, nil)...)
		}
		for i, part := range tagged.tail {
			branch = append(branch, t.encodeLayoutField(part, fmt.Sprintf("tail%d", i), tagged.owner, nil, nil)...)
		}
		if tagged.trailer != nil {
			field := eField(eVar("record"), tagged.trailer.name)
			branch = append(branch, t.encodeLayoutField(*tagged.trailer, "unionTrailer", tagged.owner, field, nil)...)
		}
		end := width + arm.bits
		branch = append(branch, sDecl("bytes", listType, eVal(valList(nil))))
		branch = append(branch, t.layoutEmitFixedOctets(conv, end, false)...)
		answer := eVar("bytes")
		if partial {
			answer = eInject("Ok", eRecord("Ok", []string{"value"}, []T{answer}))
		}
		branches = append(branches, append(branch, sRet(answer)))
		if (end+7)/8 != commonOctets {
			commonOctets = -1
		}
	}
	return append(body, sCase(eField(eVar("record"), tagged.field), patterns, branches)), commonOctets
}

func (t *translator) decodeLayoutUnion(c *parse.CallExpr, tagged *fixedLayoutUnion, start int64, bits, inputBits T, octets int64, owner string, record T, schema layoutErrorSchema, reject layoutReject) []T {
	readPart := func(part fixedLayoutPart, pos int64, limit T, name, path string) []T {
		body := layoutCheckRead(part, pos, nil, limit, path, reject)
		word := layoutReadWord(bits, nil, octets*8-pos-part.width, part.width)
		return append(body, t.decodeLayoutField(c, part, name, word, layoutInt(pos), path, reject)...)
	}
	var body []T
	for i, part := range tagged.head {
		body = append(body, readPart(part, start, inputBits, fmt.Sprintf("head%d", i), tagged.owner)...)
		start += part.width
	}
	tagAt := start
	body = append(body, layoutCheckRead(fixedLayoutPart{width: tagged.tagWidth}, tagAt, nil, inputBits, tagged.owner, reject)...)
	start += tagged.tagWidth
	tag := layoutReadWord(bits, nil, octets*8-start, tagged.tagWidth)
	body = append(body, sDecl("unionTag", tyIntegral, tag))
	armLimit := inputBits
	if tagged.sizeWidth != 0 {
		size := fixedLayoutPart{width: tagged.sizeWidth}
		body = append(body, layoutCheckRead(size, start, nil, inputBits, tagged.owner, reject)...)
		start += size.width
		count := layoutReadWord(bits, nil, octets*8-start, size.width)
		armLimit = eVar("variantEnd")
		body = append(body,
			sDecl("variantEnd", tyIntegral, layoutOffset(start, ePrim("mul", count, layoutInt(tagged.sizeUnit)))),
			// Establish the extent before selecting the tag, as native
			// does. A truncated extent takes precedence over an unknown tag.
			reject(ePrim("lt", inputBits, armLimit), layoutInt(start), tagged.owner, "Truncated"),
		)
	}
	for _, arm := range tagged.arms {
		var branch []T
		var names []string
		var values []T
		pos := start
		for i, part := range arm.parts {
			name := fmt.Sprintf("variant%d", i)
			path := tagged.owner + "." + arm.tag + "." + part.name
			branch = append(branch, readPart(part, pos, armLimit, name, path)...)
			pos += part.width
			names = append(names, part.name)
			values = append(values, eVar(name))
		}
		if tagged.sizeWidth != 0 {
			branch = append(branch, reject(ePrim("ne", layoutInt(pos), armLimit), layoutInt(pos), tagged.owner, "SizeMismatch"))
		}
		for i, part := range tagged.tail {
			branch = append(branch, readPart(part, pos, inputBits, fmt.Sprintf("tail%d", i), tagged.owner)...)
			pos += part.width
		}
		if tagged.trailer != nil {
			path := owner + "." + tagged.trailer.name
			branch = append(branch, readPart(*tagged.trailer, pos, inputBits, "unionTrailer", path)...)
			pos += tagged.trailer.width
		}
		payload := eRecord(arm.tag, names, values)
		branch = append(branch, sDecl("unionField", t.ty(tagged.ty, c), eInject(arm.tag, payload)))
		branch = append(branch, layoutFinishDecode(pos, octets, nil, bits, inputBits, owner, record, reject)...)
		body = append(body, sCond(ePrim("eq", eVar("unionTag"), eVal(valInt(arm.code))), branch, nil))
	}
	return append(body, schema.reject(t, layoutInt(tagAt), tagged.owner, "UnknownTag"))
}
