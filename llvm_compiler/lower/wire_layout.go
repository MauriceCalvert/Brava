package lower

import (
	"crypto/sha256"
	"fmt"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// A frame reserves one byte for the marker. Cap the computation at the
// framing limit so that multiplication of nested collection bounds cannot
// wrap around and admit an oversized frame.
const wireLimitBits = int64(2_147_483_646 * 8)

func wireBitsAdd(a, b int64) int64 {
	return min(wireLimitBits, a+min(wireLimitBits, b))
}

func wireBitsMultiply(n, width int64) int64 {
	if width == 0 {
		return 0
	}
	if n > wireLimitBits/width {
		return wireLimitBits
	}
	return n * width
}

// wireLayout describes the wire layout, independent of source identifiers
// and target storage. It reads the same normalized scalar and union encodings
// as the byte codec. The description is versioned with the link handshake.
type wireLayout struct {
	l    *lowerer
	text strings.Builder
}

type wirePlacement struct {
	field    *check.LayoutLineSpec
	count    bool
	presence bool
	tag      *check.LayoutLineSpec
}

func (w *wireLayout) emit(format string, args ...any) {
	fmt.Fprintf(&w.text, format, args...)
}

func (w *wireLayout) describe(t *check.TypeInfo, c lyCtx, placement wirePlacement) int64 {
	if lyIsString(t) {
		capacity := check.AsList(t).BoundedCap
		w.emit("text(%d,%t)", capacity, placement.count)
		width := wireBitsMultiply(capacity, 32)
		if !placement.count {
			width = wireBitsAdd(width, lyCapWidth(4*capacity))
		}
		return width
	}
	switch t.Kind {
	case check.TkRef:
		w.emit("optional(%t,", placement.presence)
		bits := w.describe(t.Elem, c, wirePlacement{field: placement.field})
		w.emit(")")
		if !placement.presence {
			bits = wireBitsAdd(bits, 1)
		}
		return bits
	case check.TkSequence:
		return w.describeList(t, c, placement)
	case check.TkGroup:
		return w.describeGroup(t)
	case check.TkUnion:
		return w.describeUnion(t, c, placement.tag)
	}
	return w.describeScalar(t, c, placement.field)
}

func (w *wireLayout) describeScalar(t *check.TypeInfo, c lyCtx, field *check.LayoutLineSpec) int64 {
	s := lyScalarFor(t, field, c)
	// Include the stored domain and the logical scaling, even when two
	// different ranges have the same field width.
	w.emit("scalar(%d,%t,%t,%t,%t,%t,%v,%v,%v,%v,", s.width, s.signed,
		s.varint, s.ieee, s.little, s.lsb, s.offset, s.lo, s.hi, s.mult)
	for _, code := range s.codes {
		w.emit("%s,", code)
	}
	w.emit(")")
	if s.varint {
		return 80
	}
	return s.width
}

func (w *wireLayout) describeList(t *check.TypeInfo, c lyCtx, p wirePlacement) int64 {
	capacity := t.BoundedCap
	maximum := capacity
	extra := int64(0)
	var elemPlacement wirePlacement
	if p.field != nil {
		if p.field.Each {
			elemPlacement.field = p.field
		}
		if p.field.Times >= 0 {
			maximum = min(capacity, p.field.Times)
		}
		if p.field.Until != nil {
			extra = 1 // the terminating element
		}
	}
	prefix := int64(0)
	if !p.count && (p.field == nil || (p.field.Times < 0 && p.field.Until == nil && !p.field.ToEnd)) {
		prefix = lyCapWidth(capacity)
	}
	w.emit("list(%d,%d,%d,%d,", capacity, maximum, extra, prefix)
	width := w.describe(seqElemTI(t), c, elemPlacement)
	w.emit(")")
	return wireBitsAdd(prefix, wireBitsMultiply(maximum+extra, width))
}

func (w *wireLayout) describeGroup(t *check.TypeInfo) int64 {
	c := lyCtxFor(t, "", "")
	lines := lyGroupLines(t)
	indexes := make(map[string]int, len(t.Fields))
	for i, f := range t.Fields {
		indexes[f.Name] = i
	}
	placements := make(map[string]wirePlacement)
	for _, s := range lines {
		p := placements[s.Name]
		switch s.Kind {
		case check.LyCount:
			p.count = true
		case check.LyPresent:
			p.presence = true
		case check.LyTag:
			line := s
			p.tag = &line
		}
		placements[s.Name] = p
	}
	w.emit("group(%d,%d,%t,", len(t.Fields), c.lsb, c.little)
	var bits int64
	for _, s := range lines {
		w.describeLine(s, indexes[s.Name])
		switch s.Kind {
		case check.LyField, check.LyBare:
			p := placements[s.Name]
			if s.Kind == check.LyField {
				p.field = &s
			}
			bits = wireBitsAdd(bits, w.describe(lyFieldType(t, s.Name), c, p))
		case check.LyTag:
			width, _ := w.l.lyUnionCodes(lyFieldType(t, s.Name), &s)
			bits = wireBitsAdd(bits, width)
		default:
			bits = wireBitsAdd(bits, wireLineBits(s))
		}
	}
	w.emit(")")
	return bits
}

func (w *wireLayout) describeUnion(t *check.TypeInfo, parent lyCtx, externalTag *check.LayoutLineSpec) int64 {
	c := parent
	var header int64
	width, codes := w.l.lyUnionCodes(t, externalTag)
	if externalTag == nil {
		c = lyCtxFor(t, "", "")
		if t.Layout == nil {
			header = width
		} else {
			for _, s := range lyUnionLines(t) {
				w.describeLine(s, 0)
				header = wireBitsAdd(header, wireLineBits(s))
			}
		}
	}
	w.emit("union(%d,%t,%d,%t,", width, externalTag != nil, c.lsb, c.little)
	var payload int64
	for i, arm := range t.Cases {
		w.emit("variant(%s,", codes[i])
		var bits int64
		for _, field := range arm.Fields {
			bits = wireBitsAdd(bits, w.describe(field.Type, c, wirePlacement{}))
		}
		if arm.Member && len(arm.Fields) == 0 && arm.Type != nil {
			bits = w.describe(arm.Type, c, wirePlacement{})
		}
		payload = max(payload, bits)
		w.emit(")")
	}
	w.emit(")")
	return wireBitsAdd(header, payload)
}

func (w *wireLayout) describeLine(s check.LayoutLineSpec, field int) {
	w.emit("line(%d,%d,%d,%t,%v,%v,%t,%d,%t,%v,%t,%t,%v,%v,%t,%s)",
		s.Kind, field, s.Width, s.Signed, s.Offset, s.Scale, s.Each, s.Times,
		s.ToEnd, s.Until, s.Varint, s.Ieee, s.Sentinel, s.Value, s.InBytes, s.Endian)
}

func wireLineBits(s check.LayoutLineSpec) int64 {
	switch s.Kind {
	case check.LyAlign:
		return s.Width - 1
	case check.LyCount, check.LySize, check.LyPresent, check.LyTag, check.LyConst, check.LyReserved:
		if s.Varint {
			return 80
		}
		return max(0, s.Width)
	default:
		return 0
	}
}

func (e *oirEmitter) wireLayoutCall(in *oir.Instr, call *parse.CallExpr, op string) {
	if len(in.T) != 1 || len(in.Pos) != 1 || e.witness[in.Pos[0]] == nil {
		e.refuse("wire-layout-operand")
	}
	t := e.witness[in.Pos[0]].Type
	if t == nil || openTI(t, 0) {
		e.refuse("wire-layout-type-%s", check.DisplayName(e.l.cr, t))
	}
	if issue := check.WireEncodingIssue(e.l.cr, t); issue != "" {
		e.refuse("wire-layout: %s %s", check.DisplayName(e.l.cr, t), issue)
	}
	shape := wireLayout{l: e.l}
	shape.emit("Brava wire layout 1:")
	bits := shape.describe(t, lyCtx{}, wirePlacement{})
	result := in.T[0]
	if op == "maximum_size_of" {
		e.store(result, value{reg: fmt.Sprint((bits + 7) / 8), ty: e.ll[result]})
		return
	}
	digest := sha256.Sum256([]byte(shape.text.String()))
	list := e.reg()
	e.l.emitSeqNewRawFor(list, e.ti[result])
	for _, octet := range digest {
		e.l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %d)", list, octet)
	}
	e.store(result, value{reg: list, ty: "ptr"})
}
