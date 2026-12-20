package lower

import (
	"fmt"
	"sort"
	"strings"

	"bravac/check"
)

// debugVariantType describes a tagged union from the compiler's own layouts.
// The pointer is to the discriminator, after any store ownership header.
func (e *oirEmitter) debugVariantType(ti *check.TypeInfo, name string, depth int) string {
	var ordered []variantLayout
	if resultInst(ti) {
		for i := range 2 {
			layout, ok := e.l.resultVariant(ti, i) // the instance's (inst_layout.go)
			if !ok {
				return "null"
			}
			ordered = append(ordered, layout)
		}
	} else {
		layouts := e.l.unionLayouts[e.l.countedUnion(ti)]
		for _, layout := range layouts {
			ordered = append(ordered, layout)
		}
	}
	if len(ordered) == 0 {
		return "null"
	}
	sort.Slice(ordered, func(i, j int) bool { return ordered[i].tag < ordered[j].tag })
	d := e.l.debug
	var fields, views []string
	size := 0
	for _, layout := range ordered {
		payload, bytes := e.debugVariantPayload(ti, layout, depth)
		if payload == "" {
			return "null"
		}
		fields = append(fields, d.unique(fmt.Sprintf("!DIDerivedType(tag: DW_TAG_member, name: %s, baseType: %s, size: %d, extraData: i64 %d)",
			debugQuote(layout.variantName), payload, bytes*8, layout.tag)))
		views = append(views, d.debugMember(fmt.Sprintf("v%d_%s", layout.tag, layout.variantName), payload, bytes*8, 0))
		size = max(size, bytes)
	}
	// the tag at its narrow width (design 2.2; unionTagTypeN)
	tagBits := 8
	if ordered[0].tagType() == "i32" {
		tagBits = 32
	}
	word := d.unique(fmt.Sprintf("!DIBasicType(name: \"u%d\", size: %d, encoding: DW_ATE_unsigned)", tagBits, tagBits))
	discriminator := d.debugMember("tag", word, tagBits, 0)
	alternatives := d.unique("!{" + strings.Join(fields, ", ") + "}")
	part := d.unique(fmt.Sprintf("!DICompositeType(tag: DW_TAG_variant_part, discriminator: %s, elements: %s)", discriminator, alternatives))
	// LLDB's Clang type system ignores variant parts for DW_LANG_C. Give
	// the Brava provider an overlapping union of the same case layouts.
	viewList := d.unique("!{" + strings.Join(views, ", ") + "}")
	view := d.unique(fmt.Sprintf("!DICompositeType(tag: DW_TAG_union_type, name: %s, size: %d, elements: %s)",
		debugQuote("__BravaCases "+name), size*8, viewList))
	return d.debugStruct(debugQuote("__BravaVariant "+name), size*8,
		part, d.debugMember("cases", view, size*8, 0))
}

func (e *oirEmitter) debugVariantPayload(ti *check.TypeInfo, layout variantLayout, depth int) (string, int) {
	d := e.l.debug
	storage := e.debugObjectStorage(layout.typeName)
	parts := splitAggregate(storage)
	if len(parts) < 1+len(layout.fieldNames) || parts[0] != layout.tagType() || len(layout.fieldTypeInfos) != len(layout.fieldNames) {
		return "", 0
	}
	// the payload's members at their offsets in the cell's order (the
	// discriminator at its narrow width at offset 0; cell_layout.go), listed in
	// declaration order
	offsets := make([]int, 1+len(layout.fieldNames))
	offset := 0
	for k, part := range parts[:1+len(layout.fieldNames)] {
		size, align := llvmSizeAlign(part)
		offset = (offset + align - 1) / align * align
		offsets[k] = offset
		offset += size
	}
	var fields []string
	for i, name := range layout.fieldNames {
		k := layout.slot(i)
		llvm := parts[k]
		field := e.l.instFieldType(ti, layout.fieldTypeInfos[i])
		typ, bits := e.debugFieldType(field, llvm, depth+1, len(ti.Params) != 0)
		if typ == "" {
			return "", 0
		}
		fields = append(fields, d.debugMember(name, typ, bits, offsets[k]*8))
	}
	size, _ := llvmSizeAlign(storage)
	return d.debugStruct(debugQuote(e.debugTypeName(ti, 0)+"."+layout.variantName), size*8, fields...), size
}
