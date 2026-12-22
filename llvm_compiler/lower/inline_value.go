package lower

// Inline values held by value, sub-step 7.1 (plumbing; value-representation
// plan step 7, docs/spec/design/value_representation_design.md 8): the
// decision of which types are held by value (inlineHeld) and the helpers
// that move such a value between its two forms, a block in the frame and
// a Store cell: box, unbox, copy, drop and dup. Nothing calls them yet:
// with the testing knob off (Options.TestInlineValues 0) inlineHeld is
// false for every type and the emitted IR is what it was.
//
// A block is the cell's payload struct `%T` (groupLayout, the form steps 4
// and 5 gave every group and class cell), so a pointer to a block is
// ABI-identical to a cell pointer for any callee that only reads fields.
// The helpers are driven by the inline layout, check.LayoutOf: the one
// reference of a value of k = 1 is at Layout.RefOffset, present only when
// the union tag named by Layout.RefWhen marks it; a value of k = 0 holds
// none and drop and dup emit nothing. inlineHeld admits a type only when
// the inline layout and the cell layout (check.CellLayoutOf) agree on every
// component's offset and size and on which one is the reference, so that
// the bytes of a block and the payload of a cell are one and the same and
// a box or an unbox is a memcpy of the payload.
//
// A union (sub-step 7.6, level 3 of the knob) is held by value too, but has no
// one cell struct to be congruent with: its helpers work by the tag, member by
// member (inline_value_union.go; inlineInfo.un).
//
// Ownership: boxBlock moves the block's reference into the cell (the
// caller stops owning it: the slot that held it is nulled); unboxBlock and
// copyBlock leave the source and give the destination a reference of its
// own (a retain).

import (
	"fmt"

	"bravac/check"
)

// inlineInfo is what the helpers need of a type held by value.
type inlineInfo struct {
	ti  *check.TypeInfo
	gl  groupLayout // the cell: its struct is the block's type
	lay *check.Layout
	// refTI is the type of the one reference, nil for k = 0
	refTI *check.TypeInfo
	// un is set for a union held by value (sub-step 7.6, inline_value_union.go):
	// gl, lay and refTI are then unset, every helper works by the tag
	un *unionBlock
}

// inlineHeld reports whether a value of type ti is held by value, and what
// the helpers need of it. The exclusions of sub-step 7.1: debug mode, the
// runtime units, Releasable (linear) types, a type parameter, a Hardware
// group, a bounded collection held in the object, a node of a linked
// structure (linkedNode), and a type whose inline layout is not its cell's.
// The knob gives the level: 1 admits k = 0, 2
// also k = 1.
func (l *lowerer) inlineHeld(ti *check.TypeInfo) (*inlineInfo, bool) {
	if l.testInlineValues <= 0 || ti == nil || l.debugMode || l.runtime || (l.cr != nil && l.cr.RuntimeUnit) {
		return nil, false
	}
	if ti.Kind != check.TkGroup && ti.Kind != check.TkClass {
		return nil, false
	}
	if hasTypeParam(ti) || check.IsHardwareRaw(ti) || l.implementsReleasable(ti) {
		return nil, false
	}
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok || gl.generic || !gl.counted {
		return nil, false
	}
	for _, c := range gl.inlineCaps {
		if c != 0 {
			return nil, false
		}
	}
	owner := ti
	if o := l.layoutOwner[gl.typeName]; o != nil {
		owner = o
	}
	lay := check.LayoutOf(owner, cellTarget)
	if lay.Form != check.Inline || !lay.HasStaticSize || lay.Kind == "hardware" || lay.Refs > 1 || (lay.Refs == 1 && l.testInlineValues < 2) {
		return nil, false
	}
	if lay.Refs == 1 && lay.RefOffset < 0 {
		return nil, false
	}
	if !congruentWithCell(lay, check.CellLayoutOf(owner, cellTarget)) {
		return nil, false
	}
	info := &inlineInfo{ti: ti, gl: gl, lay: lay}
	if lay.Refs == 1 {
		info.refTI = refComponentType(lay)
		if info.refTI == nil || l.linkedNode(info) {
			return nil, false
		}
	}
	return info, true
}

// linkedNode reports whether the one reference of the group info describes is
// of the group's own type: a node of a list or a tree (`next: @Node`). Its
// values are the nodes of a structure the program walks and shares, and a
// node held by value is a copy of one that exists: a function stepping to a
// node (`return node.next`) wrote its bytes into the caller's block, retained
// what they hold and released the original, and every loop that walked a list
// did it per step (finding #3340: List was 74% slower than by reference). A
// node stays a cell, which is what a node is built into.
func (l *lowerer) linkedNode(info *inlineInfo) bool {
	el := unopt(info.refTI)
	if el == info.ti {
		return true
	}
	gl, ok := l.layoutForTypeInfo(el)
	return ok && gl.typeName == info.gl.typeName
}

// congruentWithCell reports whether the inline layout lay and the cell
// layout cell put every component at one offset, with one size, and agree
// on which is a reference. A component that is an inline aggregate in lay
// and plain bytes in the cell (an optional scalar, a Range value) is the
// same bytes when it holds no reference.
func congruentWithCell(lay, cell *check.Layout) bool {
	if len(lay.Components) != len(cell.Components) {
		return false
	}
	byName := make(map[string]check.Component, len(cell.Components))
	for _, c := range cell.Components {
		byName[c.Name] = c
	}
	for _, c := range lay.Components {
		cc, ok := byName[c.Name]
		if !ok || c.Offset != cc.Offset || c.Size != cc.Size || c.Count != 0 || cc.Count != 0 || c.Ref != cc.Ref {
			return false
		}
		if c.Layout != nil && (c.Layout.Refs != 0 || cc.Layout != nil || cc.Ref) {
			return false
		}
		if c.Layout == nil && cc.Layout != nil {
			return false
		}
	}
	return true
}

// refComponentType is the type of the one counted reference lay holds
// (found through nested inline components), nil when there is none.
func refComponentType(lay *check.Layout) *check.TypeInfo {
	for _, c := range lay.Components {
		switch {
		case c.Ref:
			return c.Type
		case c.Layout != nil && c.Layout.Refs > 0:
			return refComponentType(c.Layout)
		}
	}
	return nil
}

// blockAlloca allocates a block of the value's cell struct in the entry
// of the function being built and returns its address, aligned as the
// layout asks (the cell's payload sits on that boundary, design 3.2).
func (l *lowerer) blockAlloca(info *inlineInfo) string {
	l.layoutSlots++
	name := fmt.Sprintf("%%iv.slot%d", l.layoutSlots)
	entry := l.b.Fn.Blocks[0]
	if info.un != nil {
		line := fmt.Sprintf("  %s = alloca [%d x i8], align %d", name, info.un.size, info.un.align)
		entry.Lines = append([]string{line}, entry.Lines...)
		return name
	}
	line := fmt.Sprintf("  %s = alloca %%%s, align %d", name, info.gl.typeName, max(info.gl.align, info.lay.Align, 1))
	entry.Lines = append([]string{line}, entry.Lines...)
	return name
}

// emitBlockCopy copies the payload of the cell struct of info from src to
// dst (two addresses of that struct that do not overlap).
func (l *lowerer) emitBlockCopy(info *inlineInfo, dst, src string) {
	if info.un != nil {
		l.unionBlockCopy(info.un, dst, src)
		return
	}
	size := l.emitSizeof(info.gl.typeName)
	l.ensureLLVMDecl("@llvm.memcpy.p0.p0.i64", "void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)")
	l.b.Emit("call void @llvm.memcpy.p0.p0.i64(ptr %s, ptr %s, i64 %s, i1 false)", dst, src, size)
}

// boxBlock acquires a cell for the value in block and returns its address
// (a payload address, as every cell value): the payload is copied in and
// the block's reference, if any, becomes the cell's. The caller gives up
// the block's reference (it nulls the slot that owns it).
func (l *lowerer) boxBlock(info *inlineInfo, block string) string {
	if info.un != nil {
		return l.boxUnion(info.un, block)
	}
	cell := l.allocObject(info.gl)
	l.emitBlockCopy(info, cell, block)
	return cell
}

// unboxBlock copies the value of cell into block and retains its
// reference: the cell keeps its own.
func (l *lowerer) unboxBlock(info *inlineInfo, block, cell string) {
	if info.un != nil {
		l.unboxUnion(info.un, block, cell)
		return
	}
	l.emitBlockCopy(info, block, cell)
	l.dupRef(info, block)
}

// boxBlockCopy is boxBlock for a block that keeps its value: the cell gets
// a reference of its own (a retain), the block's stays the block's.
func (l *lowerer) boxBlockCopy(info *inlineInfo, block string) string {
	cell := l.boxBlock(info, block)
	l.dupRef(info, cell)
	return cell
}

// dropRefClear releases the reference the block holds and clears the word
// (the variable's drop: the block is reused by the next definition, and a
// release of it from a landing finds none).
func (l *lowerer) dropRefClear(info *inlineInfo, block string) {
	l.dropRef(info, block)
	l.storeNullRef(info, block)
}

// storeNullRef clears the reference word of the value at block (nothing
// for k = 0): the block's ownership of its reference ended, because it was
// released, or moved into another block or a cell.
func (l *lowerer) storeNullRef(info *inlineInfo, block string) {
	if info.un != nil {
		l.unionStoreNone(info.un, block)
		return
	}
	if info.lay.Refs == 0 {
		return
	}
	addr := block
	if info.lay.RefOffset != 0 {
		addr = l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 %d", addr, block, info.lay.RefOffset)
	}
	l.b.Emit("store ptr null, ptr %s", addr)
}

// copyBlock copies the value of the block src into the block dst and
// retains its reference: both own one.
func (l *lowerer) copyBlock(info *inlineInfo, dst, src string) {
	l.emitBlockCopy(info, dst, src)
	l.dupRef(info, dst)
}

// dupRef retains the reference the value at block holds (nothing for k =
// 0), when it is there.
func (l *lowerer) dupRef(info *inlineInfo, block string) {
	if info.un != nil {
		l.unionDupRef(info.un, block)
		return
	}
	l.withRef(info.lay, block, func(r string) {
		l.walkHeld("retain", value{reg: r, ty: "ptr"}, info.refTI)
	})
}

// dropRef releases the reference the value at block holds (nothing for k
// = 0), when it is there.
func (l *lowerer) dropRef(info *inlineInfo, block string) {
	if info.un != nil {
		l.unionDropRef(info.un, block)
		return
	}
	l.withRef(info.lay, block, func(r string) {
		l.walkHeld("release", value{reg: r, ty: "ptr"}, info.refTI)
	})
}

// withRef emits use(r) for r, the reference word of the value at block,
// guarded by lay.RefWhen when the reference is there only for some members
// of a union; nothing when lay holds no reference.
func (l *lowerer) withRef(lay *check.Layout, block string, use func(r string)) {
	if lay.Refs == 0 {
		return
	}
	if lay.Refs != 1 || lay.RefOffset < 0 {
		panic(fmt.Sprintf("lower: a by-value %s with %d references, the one at %d (value-representation step 7)", check.DisplayName(l.cr, lay.Type), lay.Refs, lay.RefOffset))
	}
	var then, done string
	if w := lay.RefWhen; w != nil {
		present := l.emitRefPresent(block, w)
		then, done = l.b.FreshLabel("iv_ref"), l.b.FreshLabel("iv_noref")
		l.b.Emit("br i1 %s, label %%%s, label %%%s", present, then, done)
		l.b.StartBlock(then)
	}
	addr := block
	if lay.RefOffset != 0 {
		addr = l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 %d", addr, block, lay.RefOffset)
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = load ptr, ptr %s", r, addr)
	use(r)
	if done != "" {
		l.b.Emit("br label %%%s", done)
		l.b.StartBlock(done)
	}
}

// emitRefPresent is the condition i1 that the union tag w names, at its
// offset in the value at block, marks a member that holds the reference.
func (l *lowerer) emitRefPresent(block string, w *check.RefPresence) string {
	ty := fmt.Sprintf("i%d", w.TagBytes*8)
	addr := block
	if w.TagOffset != 0 {
		addr = l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 %d", addr, block, w.TagOffset)
	}
	tag := l.b.FreshReg()
	l.b.Emit("%s = load %s, ptr %s", tag, ty, addr)
	acc := ""
	for m, marked := range w.Members {
		if !marked {
			continue
		}
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq %s %s, %d", eq, ty, tag, m)
		if acc == "" {
			acc = eq
			continue
		}
		or := l.b.FreshReg()
		l.b.Emit("%s = or i1 %s, %s", or, acc, eq)
		acc = or
	}
	if acc == "" {
		return "false"
	}
	return acc
}

// heldAsEnd reports whether the reference of type ti is one whose release
// is more than a count (a channel end, a task handle, a Releasable value, a
// type that holds ends): such a value stays by reference, where the cell's
// descriptor and the `with` and task walks own its release.
func (l *lowerer) heldAsEnd(ti *check.TypeInfo) bool {
	return l.chanEndSide(ti) >= 0 || l.taskHandle(ti) || l.implementsReleasable(ti) || l.holdsChanEnd(ti) || l.panicRecordTree(ti)
}

// byValueGroup is inlineHeld narrowed to what a variable or a result is
// held as by value today: a group (a class keeps its identity), whose one
// reference, if it has one, is not a union member and not an end (heldAsEnd).
func (l *lowerer) byValueGroup(ti *check.TypeInfo) (*inlineInfo, bool) {
	if ti == nil || ti.Kind != check.TkGroup {
		return nil, false
	}
	info, ok := l.inlineHeld(ti)
	if !ok || info.lay.RefWhen != nil || len(info.gl.fieldTypes) == 0 || (info.refTI != nil && l.heldAsEnd(info.refTI)) {
		return nil, false
	}
	return info, true
}

// vretInfo is byValueGroup for a function's result type (sub-step 7.4):
// the result of such a type has a result-slot variant, `<name>.sret`, that
// writes the layout bytes into a block the caller provides, in place of a
// cell (sretEligible).
func (l *lowerer) vretInfo(rt *check.TypeInfo) (*inlineInfo, bool) {
	return l.heldVar(rt) // (a data union too, and an optional of either, at level 3: sub-step 7.6)
}

// sameCellLayout reports whether two types are held in the same cell
// struct (one layout), the condition for copying the bytes of one into a
// block of the other.
func (l *lowerer) sameCellLayout(a, b *check.TypeInfo) bool {
	ga, ok1 := l.layoutForTypeInfo(a)
	gb, ok2 := l.layoutForTypeInfo(b)
	return ok1 && ok2 && ga.typeName == gb.typeName
}

// vretByValue reports whether a function result of type rt is written into
// the caller's block.
func (l *lowerer) vretByValue(rt *check.TypeInfo) bool {
	_, ok := l.vretInfo(rt)
	return ok
}

// byValueVar is the by-value form of a variable's type: a group's
// (byValueGroup) or, at level 3 of the knob, a data union's (byValueUnion,
// inline_value_union.go).
func (l *lowerer) byValueVar(ti *check.TypeInfo) (*inlineInfo, bool) {
	if unionLike(ti) {
		return l.byValueUnion(ti)
	}
	return l.byValueGroup(ti)
}

// sameInlineType reports whether two by-value variables hold one type: the
// same cell struct for a group, the same union.
func (l *lowerer) sameInlineType(a, b *check.TypeInfo) bool {
	if unionLike(a) {
		return sameUnionType(a, b) || l.sameResultInst(a, b)
	}
	return l.sameCellLayout(a, b)
}
