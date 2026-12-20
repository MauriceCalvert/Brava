package core

import (
	"math/big"

	"bravac/check"
	"bravac/parse"
)

type layoutOptional struct {
	ty       *check.TypeInfo
	sentinel *big.Int
}

func checkedLayoutOptional(field *check.TypeInfo, present, value check.LayoutLineSpec, order layoutOrder) (fixedLayoutPart, bool) {
	if field == nil || field.Kind != check.TkRef || field.Elem == nil || present.Bad != "" ||
		value.Kind != check.LyField || value.Name != present.Name || value.Signed || value.Endian != "" ||
		field.Elem.Kind != check.TkRange && field.Elem.Kind != check.TkByte {
		return fixedLayoutPart{}, false
	}
	part, ok := fixedLayoutWord(field.Elem, value, order)
	if !ok || part.width < 1 || part.width > 64 {
		return fixedLayoutPart{}, false
	}
	sentinel := present.Sentinel
	if sentinel == nil {
		if present.Width != 1 {
			return fixedLayoutPart{}, false
		}
	} else if sentinel.Sign() < 0 || int64(sentinel.BitLen()) > part.width ||
		part.domain.Lo.Cmp(sentinel) <= 0 && part.domain.Hi.Cmp(sentinel) >= 0 {
		return fixedLayoutPart{}, false
	}
	part.optional = &layoutOptional{ty: field, sentinel: sentinel}
	return part, true
}

func (part fixedLayoutPart) hasPresenceBit() bool {
	return part.optional != nil && part.optional.sentinel == nil
}

func layoutOptionalWidthDecl(width int64) T {
	return sDecl("optionalBits", tyRange("", big.NewInt(0), big.NewInt(width)), layoutInt(0))
}

func layoutHasOptionalPayload() T {
	return ePrim("lt", layoutInt(0), eVar("optionalBits"))
}

func (t *translator) encodeLayoutOptional(part fixedLayoutPart, name, path string, field T, reject layoutReject) T {
	payload := name + "__present"
	yes := t.encodeLayoutField(part, name, path, eVar(payload), reject)
	var no []T
	if part.hasPresenceBit() {
		yes = append([]T{layoutAppendWord(layoutInt(1), 1), sAssign("optionalBits", layoutInt(part.width))}, yes...)
		no = []T{layoutAppendWord(layoutInt(0), 1)}
	} else {
		no = []T{layoutAppendWord(eVal(valInt(part.optional.sentinel)), part.width)}
	}
	return sCase(field, []T{patSome(payload), patNone}, [][]T{yes, no})
}

func (t *translator) decodeLayoutOptional(c *parse.CallExpr, part fixedLayoutPart, name string, start int64, extra, bits, inputBits T, octets int64, path string, reject layoutReject) []T {
	body := []T{sDecl(name, t.ty(part.optional.ty, c), eVal(valNone))}
	var present T
	var yes []T
	if part.hasPresenceBit() {
		body = append(body, layoutCheckRead(fixedLayoutPart{width: 1}, start, nil, inputBits, path, reject)...)
		flag := layoutReadWord(bits, nil, octets*8-start-1, 1)
		present = ePrim("eq", flag, layoutInt(1))
		start++
		yes = append(yes, layoutCheckRead(part, start, nil, inputBits, path, reject)...)
		yes = append(yes, sAssign("optionalBits", layoutInt(part.width)))
	} else {
		body = append(body, layoutCheckRead(part, start, extra, inputBits, path, reject)...)
	}
	word := layoutReadWord(bits, extra, octets*8-start-part.width, part.width)
	if !part.hasPresenceBit() {
		present = ePrim("ne", word, eVal(valInt(part.optional.sentinel)))
	}
	value := name + "__value"
	yes = append(yes, t.decodeLayoutField(c, part, value, word, layoutOffset(start, extra), path, reject)...)
	yes = append(yes, sAssign(name, ePrim("some", eVar(value))))
	return append(body, sCond(present, yes, nil))
}
