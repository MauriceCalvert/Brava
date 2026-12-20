package lower

import (
	"fmt"

	"bravac/check"
	"bravac/lower/ir"
)

// The tag of a union value (value-representation design 2.2, plan step
// 7): the narrowest storage holding the number of members, u8 up to 256
// members, u32 beyond, at offset 0 of the value. A load zero-extends it
// to the i64 every comparison works in; a store writes the member's
// number at the tag's width. Every read and write of a tag goes through
// these helpers, so no site assumes a word.

// unionTagTypeN is the LLVM type of the tag of a union of n members.
func unionTagTypeN(n int) string {
	if n > 256 {
		return "i32"
	}
	return "i8"
}

// tagType is the LLVM type of vl's tag.
func (vl variantLayout) tagType() string {
	if vl.tagTy == "" {
		panic(fmt.Sprintf("lower: the variant layout %s has no tag type (value-representation step 7)", vl.typeName))
	}
	return vl.tagTy
}

// unionTagType is the LLVM type of the tag of the union ut: its
// registered layouts', else its members' count (Core's Result: two).
func (l *lowerer) unionTagType(ut *check.TypeInfo) string {
	if resultInst(ut) {
		return unionTagTypeN(2)
	}
	if base := l.countedUnion(ut); base != nil {
		for _, vl := range l.unionLayouts[base] {
			return vl.tagType()
		}
	}
	for _, vl := range l.unionLayouts[ut] {
		return vl.tagType()
	}
	if ut != nil && ut.Kind == check.TkUnion && len(ut.Cases) > 0 {
		return unionTagTypeN(len(ut.Cases))
	}
	panic(fmt.Sprintf("lower: the tag of %s, which is no union with layouts (value-representation step 7)", check.DisplayName(l.cr, ut)))
}

// loadTag emits the load of the tag of type ty at obj and returns it
// zero-extended to i64.
func (l *lowerer) loadTag(ty, obj string) string {
	raw := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: raw, Ty: ty, Addr: obj})
	r := l.b.FreshReg()
	l.b.Emit("%s = zext %s %s to i64", r, ty, raw)
	return r
}

// loadTagText is loadTag for a function written as text: the lines that
// load the tag of type ty at obj into dst (an i64).
func loadTagText(dst, ty, obj string) string {
	return ir.LoadLine(ir.Load{Dst: dst + ".n", Ty: ty, Addr: obj}) + "\n  " +
		fmt.Sprintf("%s = zext %s %s.n to i64", dst, ty, dst)
}
