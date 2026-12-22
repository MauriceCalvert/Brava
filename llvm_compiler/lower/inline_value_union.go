package lower

// Unions held by value, sub-step 7.6 (value-representation plan step 7;
// knob level 3 of -test-inline-values): a local or temporary of a data union
// (`type Shape is (Circle(r: Small), Rect(w, h: Small), Label(text: String),
// Empty)`) lives in a block of the frame, as the groups of sub-steps 7.2 and
// 7.3 do, instead of in a variant cell of the Store.
//
// A union has no one cell struct: each member has its own, `%Shape_Rect_var =
// { tag, payload fields in cell order }`, sized to its payload, and the tag at
// offset 0 is all they share. The block is therefore a byte area as large as
// the largest member's cell struct, aligned as the most aligned member's, and
// every access to it is a GEP of one member's cell struct over the same
// address that the cell's code uses (variantGEP, loadPayload, unionTag): a
// pointer to the block reads as a pointer to the cell of whichever member the
// tag names, for any code that only reads. The layouts of check.LayoutOf (one
// payload offset for every member) and the cells' are not made congruent:
// nothing here needs a memcpy between a block and a cell of a member other
// than the one the tag names, and that copy is made by a switch on the tag
// over the members' own sizes (boxUnion).
//
// What the helpers of inline_value.go do for a group they do here by tag:
//
//	drop     the references the member named by the tag holds are released
//	         (every field of the member that holds one, walkHeld), then the
//	         tag is set to none (below);
//	copy     the bytes are copied and each such field is retained;
//	move     the bytes are copied and the source's tag set to none;
//	box      a cell of the member named by the tag is acquired and the
//	         member's bytes copied in, its references moving with them;
//	none     the tag a block holds while it holds no value: every block starts
//	         with it and a drop returns to it (the counterpart of the null
//	         reference word of a k = 1 group), so a landing before the first
//	         definition, and a drop of a moved-from value, release nothing.
//	         It is the all-ones value of the tag's width, which no member has
//	         (a union held by value has at most unionByValueMembers members).
//
// The block carries the Store's immortal header (frameGroupBlocks) like every
// frame group, so a retain or release of its address is a no-op; the
// references its payload holds are the block's, given back by the drop.
//
// Eligible: a union declared by the program (no type parameter, no member
// union `A | B`, not the all-nullary ordinal union that is a bare word, not a
// Releasable), whose every member's references are plain counted pointers in
// pointer slots (not ends, handles or word slots) and whose members hold no
// bounded collection inline (their blocks point into the cell itself).

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// unionByValueMembers is the most members of a union held by value: the box
// and the walks are a switch with one arm per member.
const unionByValueMembers = 16

// unionBlock is what the helpers need of a union held by value.
type unionBlock struct {
	members []variantLayout // by tag
	refs    [][]int         // refs[tag]: the payload fields that hold a counted reference
	sizes   []int           // sizes[tag]: bytes of the member's cell struct
	size    int             // the block's bytes: the largest member's
	align   int             // the block's alignment: the most aligned member's
	tagTy   string          // the tag's LLVM type (i8)
	none    int             // the tag of a block that holds no value
}

// variantStructBody is the LLVM struct body of the cell of vl: its tag and
// its payload fields in cell order (preregister.go declares the type so).
func variantStructBody(vl variantLayout) string {
	return "{ " + strings.Join(append([]string{vl.tagType()}, cellStructTypes(vl.slots, vl.storeTypes, 1)...), ", ") + " }"
}

// byValueMemberLayouts is the member layouts of the union type ti by tag: those a
// declared union has registered, or the two of a concrete instance of the
// built-in Result(T, E), whose structs are per instance (resultVariant). False
// for a type that is neither, or whose members are not all of a data union.
func (l *lowerer) byValueMemberLayouts(ti *check.TypeInfo) ([]variantLayout, bool) {
	if resultInst(ti) {
		a, found0 := l.resultVariant(ti, 0)
		b, found1 := l.resultVariant(ti, 1)
		return []variantLayout{a, b}, found0 && found1
	}
	if ti.Kind != check.TkUnion || len(ti.Params) != 0 || hasTypeParam(ti) || l.ordinalUnion(ti) || l.implementsReleasable(ti) {
		return nil, false
	}
	byName := l.unionLayouts[ti]
	if len(byName) != len(ti.Cases) {
		return nil, false
	}
	out := make([]variantLayout, len(ti.Cases))
	for i, c := range ti.Cases {
		vl, found := byName[c.Name]
		if !found || c.Member != vl.member || vl.builtinResult {
			return nil, false
		}
		out[i] = vl
	}
	return out, true
}

// byValueUnion reports whether a value of the union type ti (a declared data
// union or an instance of Result) is held by value, and what the helpers need
// of it.
func (l *lowerer) byValueUnion(ti *check.TypeInfo) (info *inlineInfo, ok bool) {
	if l.testInlineValues < 3 || ti == nil || l.debugMode || l.runtime || (l.cr != nil && l.cr.RuntimeUnit) {
		return nil, false
	}
	defer func() {
		if recover() != nil {
			info, ok = nil, false // a payload type whose size the layout code does not know
		}
	}()
	members, found := l.byValueMemberLayouts(ti)
	n := len(members)
	if !found || n == 0 || n > unionByValueMembers {
		return nil, false
	}
	un := &unionBlock{
		members: members, refs: make([][]int, n), sizes: make([]int, n),
		align: 1, tagTy: unionTagTypeN(n), none: 255,
	}
	for i, vl := range members {
		if vl.generic || !vl.counted || int(vl.tag) != i || vl.tagType() != un.tagTy {
			return nil, false
		}
		refs, fine := l.unionMemberRefs(vl)
		if !fine {
			return nil, false
		}
		un.refs[i] = refs
		sz, al := llvmSizeAlign(variantStructBody(vl))
		un.sizes[i] = sz
		un.size, un.align = max(un.size, sz), max(un.align, al, vl.align)
	}
	return &inlineInfo{ti: ti, un: un}, true
}

// unionMemberRefs is the payload fields of the member vl that hold a counted
// reference, and whether the member can be held in a block: its fields are all
// known, none is an inline bounded collection (its block points into the cell
// itself), and each reference is a plain counted pointer in a pointer slot.
func (l *lowerer) unionMemberRefs(vl variantLayout) ([]int, bool) {
	if len(vl.fieldTypeInfos) != len(vl.fieldNames) || len(vl.fieldTypes) != len(vl.fieldNames) {
		return nil, false
	}
	var refs []int
	for j := range vl.fieldNames {
		fti := vl.fieldTypeInfos[j]
		if vl.inlineCap(j) != 0 || fti == nil || hasTypeParam(fti) {
			return nil, false
		}
		if !l.holdsEnds(fti, 0) {
			continue
		}
		if vl.fieldTypes[j] != "ptr" || vl.storeTy(j) != "ptr" || l.heldAsEnd(fti) || fti.Kind == check.TkUnion && l.ordinalUnion(fti) {
			return nil, false
		}
		refs = append(refs, j)
	}
	return refs, true
}

// unionEach emits, for the value at block (a block or a cell), a switch on its
// tag with an arm for each member that holds references (every member when all
// is set), where use(tag) emits the member's work; nothing when no arm. The
// other tags, none among them, go straight on.
func (l *lowerer) unionEach(un *unionBlock, block string, all bool, use func(tag int)) {
	var arms []int
	for i := range un.members {
		if all || len(un.refs[i]) > 0 {
			arms = append(arms, i)
		}
	}
	if len(arms) == 0 {
		return
	}
	tag := l.b.FreshReg()
	l.b.Emit("%s = load %s, ptr %s", tag, un.tagTy, block)
	done := l.b.FreshLabel("iu_done")
	labels := make([]string, len(arms))
	cases := make([]string, len(arms))
	for k, i := range arms {
		labels[k] = l.b.FreshLabel("iu_m")
		cases[k] = fmt.Sprintf("%s %d, label %%%s", un.tagTy, i, labels[k])
	}
	l.b.Emit("switch %s %s, label %%%s [ %s ]", un.tagTy, tag, done, strings.Join(cases, " "))
	for k, i := range arms {
		l.b.StartBlock(labels[k])
		use(i)
		l.b.Emit("br label %%%s", done)
	}
	l.b.StartBlock(done)
}

// unionEachRef emits fn(r) for each reference the value at block holds, r the
// loaded pointer of the field.
func (l *lowerer) unionEachRef(un *unionBlock, block string, fn func(r string, fti *check.TypeInfo)) {
	l.unionEach(un, block, false, func(tag int) {
		vl := un.members[tag]
		for _, j := range un.refs[tag] {
			fp := l.variantGEP(vl, block, j)
			r := l.b.FreshReg()
			l.b.Emit("%s = load ptr, ptr %s", r, fp)
			fn(r, vl.fieldTypeInfos[j])
		}
	})
}

// unionDupRef retains each reference the union value at block holds.
func (l *lowerer) unionDupRef(un *unionBlock, block string) {
	l.unionEachRef(un, block, func(r string, fti *check.TypeInfo) {
		l.walkHeld("retain", value{reg: r, ty: "ptr"}, fti)
	})
}

// unionDropRef releases each reference the union value at block holds.
func (l *lowerer) unionDropRef(un *unionBlock, block string) {
	l.unionEachRef(un, block, func(r string, fti *check.TypeInfo) {
		l.walkHeld("release", value{reg: r, ty: "ptr"}, fti)
	})
}

// unionStoreNone sets the tag of the block to none: it holds no value.
func (l *lowerer) unionStoreNone(un *unionBlock, block string) {
	l.b.Emit("store %s %d, ptr %s", un.tagTy, un.none, block)
}

// unionBlockCopy copies the bytes of the block src into the block dst (the
// largest member's size: the bytes past the member the tag names are not
// meaningful and are copied with it).
func (l *lowerer) unionBlockCopy(un *unionBlock, dst, src string) {
	l.ensureLLVMDecl("@llvm.memcpy.p0.p0.i64", "void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)")
	l.b.Emit("call void @llvm.memcpy.p0.p0.i64(ptr %s, ptr %s, i64 %d, i1 false)", dst, src, un.size)
}

// boxUnion acquires the cell of the member the tag of the block names and
// copies the member's bytes into it: the block's references become the cell's
// (the caller gives them up). Each member's acquisition is an arm of a switch
// on the tag; the cell's address is carried out of it in a slot of the frame.
func (l *lowerer) boxUnion(un *unionBlock, block string) string {
	slot := l.unionTemp()
	tag := l.b.FreshReg()
	l.b.Emit("%s = load %s, ptr %s", tag, un.tagTy, block)
	done := l.b.FreshLabel("iu_boxed")
	bad := l.b.FreshLabel("iu_none")
	labels := make([]string, len(un.members))
	cases := make([]string, len(un.members))
	for i := range un.members {
		labels[i] = l.b.FreshLabel("iu_box")
		cases[i] = fmt.Sprintf("%s %d, label %%%s", un.tagTy, i, labels[i])
	}
	l.b.Emit("switch %s %s, label %%%s [ %s ]", un.tagTy, tag, bad, strings.Join(cases, " "))
	l.b.StartBlock(bad)
	l.b.Emit("%s", pUnreachProven) // a block that holds no value is never boxed (the variable is defined at every use)
	for i, vl := range un.members {
		l.b.StartBlock(labels[i])
		cell := l.allocVariant(vl)
		l.ensureLLVMDecl("@llvm.memcpy.p0.p0.i64", "void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)")
		l.b.Emit("call void @llvm.memcpy.p0.p0.i64(ptr %s, ptr %s, i64 %d, i1 false)", cell, block, un.sizes[i])
		l.b.Emit("store ptr %s, ptr %s", cell, slot)
		l.b.Emit("br label %%%s", done)
	}
	l.b.StartBlock(done)
	r := l.b.FreshReg()
	l.b.Emit("%s = load ptr, ptr %s", r, slot)
	return r
}

// unionTemp allocates a pointer slot in the entry of the function being built
// (the cell address a box carries out of its switch).
func (l *lowerer) unionTemp() string {
	l.layoutSlots++
	name := fmt.Sprintf("%%iv.box%d", l.layoutSlots)
	entry := l.b.Fn.Blocks[0]
	entry.Lines = append([]string{fmt.Sprintf("  %s = alloca ptr", name)}, entry.Lines...)
	return name
}

// unionFieldRead reports whether the field read in is the payload field of
// the union a `case` arm narrowed (variantField): a GEP and a load of the
// member's cell struct, which the block serves in place.
func (e *oirEmitter) unionFieldRead(in *oir.Instr) bool {
	x, ok := in.Src.(*parse.MemberExpr)
	if !ok {
		return false
	}
	_, narrowed := e.narrowF[x]
	return narrowed
}

// unionCaseSubject reports whether operand k of in is the subject of a `case`
// arm's tag test (caseMatch): the tag at offset 0, read in place.
func (e *oirEmitter) unionCaseSubject(in *oir.Instr, k int) bool {
	return k == 0 && in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "case-match" && in.Args[k].M == oir.Val
}

// unionNarrowRead reports whether operand k of in is the union a `case` arm
// narrowed to one of its member types, whose payload word narrowRead reads in
// place (an owned read: the member is retained).
func (e *oirEmitter) unionNarrowRead(in *oir.Instr, k int) bool {
	return k == 0 && in.Op == oir.IOp && in.Class == oir.CGet && in.What == "narrow" && in.Args[k].M == oir.Val
}

// variantTarget is where a variant constructed to define the variable t is
// written: the block of a union held by value (sub-step 7.6), else a cell
// acquired from the Store.
func (e *oirEmitter) variantTarget(t int, vl variantLayout) string {
	if fg := e.fgroup[t]; fg != nil && fg.inl != nil && fg.inl.un != nil {
		return fg.value
	}
	return e.l.allocVariant(vl)
}

// unboxUnion copies the value of the cell into the block and retains the
// references of the member the cell's tag names: the cell keeps its own (a
// result by value, whose callee's cell is released after: the references are
// the cell's and the block's one more each). Each member's copy is an arm of a
// switch on the tag, the cell being smaller than the block.
func (l *lowerer) unboxUnion(un *unionBlock, block, cell string) {
	tag := l.b.FreshReg()
	l.b.Emit("%s = load %s, ptr %s", tag, un.tagTy, cell)
	done := l.b.FreshLabel("iu_unboxed")
	bad := l.b.FreshLabel("iu_nocell")
	labels := make([]string, len(un.members))
	cases := make([]string, len(un.members))
	for i := range un.members {
		labels[i] = l.b.FreshLabel("iu_unbox")
		cases[i] = fmt.Sprintf("%s %d, label %%%s", un.tagTy, i, labels[i])
	}
	l.b.Emit("switch %s %s, label %%%s [ %s ]", un.tagTy, tag, bad, strings.Join(cases, " "))
	l.b.StartBlock(bad)
	l.b.Emit("%s", pUnreachProven) // a cell's tag names one of the members
	l.ensureLLVMDecl("@llvm.memcpy.p0.p0.i64", "void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)")
	for i, vl := range un.members {
		l.b.StartBlock(labels[i])
		l.b.Emit("call void @llvm.memcpy.p0.p0.i64(ptr %s, ptr %s, i64 %d, i1 false)", block, cell, un.sizes[i])
		for _, j := range un.refs[i] {
			fp := l.variantGEP(vl, block, j)
			r := l.b.FreshReg()
			l.b.Emit("%s = load ptr, ptr %s", r, fp)
			l.walkHeld("retain", value{reg: r, ty: "ptr"}, vl.fieldTypeInfos[j])
		}
		l.b.Emit("br label %%%s", done)
	}
	l.b.StartBlock(done)
}

// unionLike reports a type held as a tagged cell of variants: a union or a
// concrete instance of the built-in Result.
func unionLike(ti *check.TypeInfo) bool {
	return ti != nil && (ti.Kind == check.TkUnion || resultInst(ti))
}

// sameUnionType reports whether a and b are the one declared union.
func sameUnionType(a, b *check.TypeInfo) bool { return a == b && a != nil && a.Kind == check.TkUnion }

// sameResultInst reports whether a and b are instances of Result at the same
// type arguments (each use of an instance is a fresh TypeInfo). The names
// are the types' own (instanceBaseName: no variable's name stands for a
// type, finding #3261), so one type is one name however it is spelled.
func (l *lowerer) sameResultInst(a, b *check.TypeInfo) bool {
	if !resultInst(a) || !resultInst(b) {
		return false
	}
	for i := range a.Cases {
		if l.instanceTypeName(a.Cases[i].Fields[0].Type) != l.instanceTypeName(b.Cases[i].Fields[0].Type) {
			return false
		}
	}
	return true
}
