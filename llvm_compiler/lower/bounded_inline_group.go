package lower

import (
	"bravac/lower/ir"
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// Finding #839 stage 4: a group field of a BoundedList type of
// non-holding elements is stored inside the group. The group's struct
// keeps the field's ptr slot and gains one [5+Capacity x i64] block per
// such field after its declared fields; the slot always points at the
// block, laid out as an inline seq (emitInlineHeader), so every read
// that loads the slot (equality, hash, format, layout encoding, the
// holder walk, which skips the field as it holds no ends) works on the
// block unchanged. Every write copies slots into the block: a
// construction, a field assignment (`g.f = append(g.f, e)` and
// `g.f = clear(g.f)` in place), a template copy, a layout decode. A
// read of the field outside an in-place use (count / length /
// contains / first / last / is_empty, a subscript, iteration over a
// field the loop does not reassign) is an escape and reads a fresh heap
// copy, so no value outlives or aliases the group's block.

// inlineGroupCaps returns the inline capacities of the fields of the
// group d (nil when none is inline). The predicate depends on the
// declaration alone, so every module agrees on the layout.
func (l *lowerer) inlineGroupCaps(d *parse.GroupDecl, ti *check.TypeInfo) []int64 {
	// A generic declaration's field whose type names no type parameter
	// has one layout for every instance (finding #852).
	return l.inlineFieldCaps(ti)
}

// inlineClassCaps is inlineGroupCaps for a class (finding #847): a
// class constructor desugars to a construction call, so its fields
// take the group's inline writes.
func (l *lowerer) inlineClassCaps(d *parse.ClassDecl, ti *check.TypeInfo) []int64 {
	// A generic declaration's field whose type names no type parameter
	// has one layout for every instance (finding #852).
	return l.inlineFieldCaps(ti)
}

// inlineFieldCaps returns the inline capacities of ti's fields.
func (l *lowerer) inlineFieldCaps(ti *check.TypeInfo) []int64 {
	var caps []int64
	any := false
	for _, f := range ti.Fields {
		c := l.inlineFieldSlots(f.Type)
		if c != 0 {
			any = true
		}
		caps = append(caps, c)
	}
	if !any {
		return nil
	}
	return caps
}

// inlineFieldTags returns the slot tags of ti's fields' element types
// (finding #1540), parallel to inlineFieldCaps.
func (l *lowerer) inlineFieldTags(ti *check.TypeInfo) []int {
	var tags []int
	for _, f := range ti.Fields {
		tags = append(tags, listSlotTag(f.Type))
	}
	return tags
}

// inlineTag returns the slot tag of the inline field idx of gl.
func (gl groupLayout) inlineTag(idx int) int {
	if idx < 0 || idx >= len(gl.inlineTags) {
		return check.SlotTagWord
	}
	return gl.inlineTags[idx]
}

// inlineTag returns the slot tag of payload field i of vl.
func (vl variantLayout) inlineTag(i int) int {
	if i < 0 || i >= len(vl.inlineTags) {
		return check.SlotTagWord
	}
	return vl.inlineTags[i]
}

// inlineCap returns the inline capacity of field idx of gl (0: none).
func (gl groupLayout) inlineCap(idx int) int64 {
	if idx < 0 || idx >= len(gl.inlineCaps) {
		return 0
	}
	return gl.inlineCaps[idx]
}

// inlineBlockBase returns the address of field idx's block in obj.
func (l *lowerer) inlineBlockBase(gl groupLayout, obj string, idx int) string {
	at := len(gl.fieldTypes)
	for i := 0; i < idx; i++ {
		if gl.inlineCaps[i] != 0 {
			at++
		}
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 %d", r, gl.typeName, obj, at)
	return r
}

// inlineBlock returns the value field idx's block holds in obj
// (inlineValueOf).
func (l *lowerer) inlineBlock(gl groupLayout, obj string, idx int) string {
	return l.inlineValueOf(l.inlineBlockBase(gl, obj, idx), gl.inlineCap(idx))
}

// inlineValueOf returns the value inside the block at base of inline
// code c: a seq-backed block's value follows its Store header, a
// BoundedString block is the String itself.
func (l *lowerer) inlineValueOf(base string, c int64) string {
	if c <= 0 {
		return base
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", r, base, inlineHeaderWords)
	return r
}

// inlineFieldInit sets up every inline field of the fresh object obj:
// an empty block and the field's slot pointing at it.
func (l *lowerer) inlineFieldInit(gl groupLayout, obj string) {
	for i, c := range gl.inlineCaps {
		if c == 0 {
			continue
		}
		blk := l.initInlineBlock(l.inlineBlockBase(gl, obj, i), c, gl.inlineTag(i))
		fp := l.fieldGEP(gl, obj, i)
		l.b.Emit("store ptr %s, ptr %s", blk, fp)
	}
}

// inlineFieldStoreValue copies the seq v into field idx's block.
func (l *lowerer) inlineFieldStoreValue(gl groupLayout, obj string, idx int, v value) bool {
	return l.inlineFieldStoreValueAs(gl, obj, idx, v, true)
}

// inlineFieldStoreValueAs is inlineFieldStoreValue; check false omits the
// capacity check of a v whose fit inlineCheckFits made before (a
// construction checks every argument first, while it still owns them all,
// so no later check raises with an earlier argument already dropped,
// finding #1470) or whose type is the field's own bounded type.
func (l *lowerer) inlineFieldStoreValueAs(gl groupLayout, obj string, idx int, v value, check bool) bool {
	c := gl.inlineCap(idx)
	if c == 0 {
		return false
	}
	blk := l.inlineBlock(gl, obj, idx)
	l.inlineCopyFromTag(blk, coerce(l.b, v, "ptr"), c, check, gl.inlineTag(idx))
	return true
}

// inlineCheckFits panics RangeOverflow unless the seq v fits an inline
// block of code c (R-17-BOUNDED-3): the capacity check inlineCopyFrom
// makes, taken ahead of the copy.
func (l *lowerer) inlineCheckFits(v value, c int64) {
	n := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: n, Ty: "i64", Addr: coerce(l.b, v, "ptr")})
	l.emitInlineFull(n, "sgt", c)
}

// inlineFieldType returns the declared type of field idx of gl.
func (l *lowerer) inlineFieldType(gl groupLayout, idx int) *check.TypeInfo {
	if ft := groupFieldType(l.layoutOwner[gl.typeName], gl.fieldNames[idx]); ft != nil {
		return ft
	}
	panic(fmt.Sprintf("lower: inline field %s of %s has no type (finding #839)", gl.fieldNames[idx], gl.typeName))
}

// inlineSlotRead returns the value of a read r of an inline field of
// code c (inlineFieldSlots): r itself in place, else a fresh heap copy
// (a seq clone).
func (l *lowerer) inlineSlotRead(c int64, r string, inPlace bool) string {
	if c == 0 || inPlace {
		return r
	}
	l.ensureExtern("@brava_rt_seq_clone")
	cl := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_seq_clone(ptr %s)", cl, r)
	return cl
}

// inlineCapOf returns the inline storage slots of a field of type ft: a
// BoundedList, BoundedSet or BoundedMap of non-holding parts within
// maxInlineCap (finding #861: C slots for a List or Set, 2C for a Map;
// 0: none).
func (l *lowerer) inlineCapOf(ft *check.TypeInfo) int64 {
	ft = check.AsList(ft)
	if ft != nil && check.IsBounded(ft) && !hasTypeParam(ft) && ft.BoundedCap > 0 &&
		inlineWords(ft) > 0 && inlineWords(ft) <= maxInlineCap && !l.collPartsHold(ft) {
		return inlineWords(ft)
	}
	return 0
}

// Finding #852 (d): a BoundedList payload field of a variant is stored
// in the variant's block like a group's inline field: the field's slot
// points at the value in its [5+Capacity x i64] block after the payload fields. A
// decoded variant's slot may hold a heap List instead; every read works
// on either.

// inlineCap returns the inline capacity of payload field i of vl.
func (vl variantLayout) inlineCap(i int) int64 {
	if i < 0 || i >= len(vl.inlineCaps) {
		return 0
	}
	return vl.inlineCaps[i]
}

// variantInlineBlock returns the address of payload field i's block (its
// base: the value follows the Store header, initInlineBlock).
func (l *lowerer) variantInlineBlock(vl variantLayout, obj string, i int) string {
	at := 1 + len(vl.fieldTypes)
	for k := 0; k < i; k++ {
		if vl.inlineCaps[k] != 0 {
			at++
		}
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 %d", r, vl.typeName, obj, at)
	return r
}

// inlineFieldSlots returns the inline code of a field of type ft: the
// storage slots of a seq-backed bounded collection (> 0; a BoundedString
// is a BoundedList(CodePoint, N), R-03-STRING-4), or 0 when the field is
// a heap value.
func (l *lowerer) inlineFieldSlots(ft *check.TypeInfo) int64 {
	return l.inlineCapOf(ft)
}

// inlineBlockType is the LLVM type of the block of inline code c.
func inlineBlockType(c int64) string {
	return fmt.Sprintf("[%d x i64]", inlineSeqWords+c)
}

// initInlineBlock initialises the empty block at base of inline code c
// and returns its value: an empty seq behind its immortal Store header.
func (l *lowerer) initInlineBlock(base string, c int64, tag int) string {
	return l.emitInlineHeader(base, c, tag)
}

// inlineFieldRead returns the value of a read r of field idx of gl:
// r itself for an in-place use of x, a fresh heap copy otherwise.
func (l *lowerer) inlineFieldRead(gl groupLayout, idx int, r string, x *parse.MemberExpr) string {
	return l.inlineSlotRead(gl.inlineCap(idx), r, false)
}

// variantInlineRead returns the value of a read r of payload field i:
// r itself for an in-place use x, a fresh heap copy otherwise.
func (l *lowerer) variantInlineRead(vl variantLayout, i int, r string, x *parse.MemberExpr) string {
	return l.inlineSlotRead(vl.inlineCap(i), r, false)
}
