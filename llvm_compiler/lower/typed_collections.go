package lower

import (
	"bravac/lower/facts"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Typed collection operations (docs/notes/collections_monomorphisation.md, sections
// 11 and 12). The package RuntimeCollections holds generic Brava
// implementations of the List / Set / Map operations; the lowerer asks
// for one instance per element type and calls it in place of the untyped
// `brava_rt_seq_*` runtime function. An instance is lowered into the
// consuming module against the package's CheckResult (lowerGenericInstance,
// the #544 path), so it owns what its slots hold at compile time, with
// no run-time tag.
//
// A build whose roots do not supply RuntimeCollections keeps the untyped
// runtime calls (typedCollFn returns nil).

// TypedCollPackage is the standard-library package of typed collection
// operations; the driver loads it for every unit and grants it the
// runtime carve-outs when it comes from the shipped root (finding #904).
const TypedCollPackage = "RuntimeCollections"

// typedCollFn returns the generic function name of package
// RuntimeCollections and the package's CheckResult, or nil.
func (l *lowerer) typedCollFn(name string) (*parse.FunctionDecl, *check.CheckResult) {
	for _, ext := range l.externs {
		if ext.Pkg == nil || ext.Pkg.Name != TypedCollPackage || ext.CR == nil {
			continue
		}
		for _, e := range ext.Pkg.Public {
			if fd, ok := e.Decl.(*parse.FunctionDecl); ok && fd.Name.Name == name && fd.Body != nil {
				return fd, ext.CR
			}
		}
	}
	return nil, nil
}

func typedWordElem(ti *check.TypeInfo) (llvmTy string, ok bool) {
	if ti == nil || isBoxedElem(ti) {
		return "", false
	}
	switch check.AsList(ti).Kind {
	case check.TkGroup, check.TkClass, check.TkSequence,
		check.TkSet, check.TkCollection, check.TkUnion, check.TkTypeParam, check.TkBad:
		return "", false
	}
	switch t := ir.LLVMType(ti); t {
	case "i64", "i32", "i16", "i8", "double":
		return t, true
	}
	return "", false
}

// typedInstanceFor returns the mangled name of the instance of the
// generic function `name` of RuntimeCollections for element type elem,
// queueing it the first time.
func (l *lowerer) typedInstanceFor(name string, elem *check.TypeInfo) (string, bool) {
	fd, cr := l.typedCollFn(name)
	if fd == nil {
		return "", false
	}
	tn := sanitizeTypeName(l.instanceTypeName(elem))
	mangled := "@rcoll_" + name + "__T_" + tn
	if l.genericInstances == nil {
		l.genericInstances = map[string]bool{}
	}
	if l.instCopyNames == nil {
		l.instCopyNames = map[*check.TypeInfo]string{}
	}
	if !l.genericInstances[mangled] {
		c := *elem
		l.instCopyNames[&c] = tn
		l.genericInstances[mangled] = true
		l.genericQueue = append(l.genericQueue, genericInstance{
			fd: fd, pkg: l.pkg, mangled: mangled,
			subst: map[string]*check.TypeInfo{"T": &c},
			names: map[string]string{"T": tn},
			cr:    cr,
		})
	}
	return mangled, true
}

// emitInlineSeqSlot emits, for a Word or Real element (typedWordElem),
// the bounds check of the 0-based index idx against the length of the
// seq seq and returns the address of its slot; ok=false (nothing emitted)
// for any other element. The layout is Runtime/sequences.brava's
// ([length@0, capacity@8, data@16]); a frame block's is the same. Out of
// range (idx < 0 reads as a large unsigned value) raises IndexOutOfRange
// in the frame itself, as a range check does: the old path's noreturn
// form, which propagation by return continues to the instruction's
// panic edge. The access itself is then a plain load or store, no call:
// the typed instances seq_at_typed / seq_set_typed were calls the
// optimizer inlined, but a frame under propagation by return tested the
// word after each, on the path where nothing raised (finding #1165).
func (l *lowerer) emitInlineSeqSlot(seq, idx string, elem *check.TypeInfo) (slotRef, bool) {
	return l.emitInlineSeqSlotK(seq, idx, elem, false)
}

// emitInlineSeqSlotK is emitInlineSeqSlot; known says seq is the block of
// a frame local of the element type, so its tag is the type's and the slot
// is accessed at that width without reading the seq's own (finding #1774).
func (l *lowerer) emitInlineSeqSlotK(seq, idx string, elem *check.TypeInfo, known bool) (slotRef, bool) {
	if _, ok := typedWordElem(elem); !ok {
		return slotRef{}, false
	}
	if fd, _ := l.typedCollFn("seq_at_typed"); fd == nil {
		return slotRef{}, false // (a build without RuntimeCollections keeps the runtime's calls)
	}
	return l.emitSeqSlotCheckedK(seq, idx, slotTagOf(elem), known), true
}

// emitSeqSlotChecked is emitInlineSeqSlot's check and address for a slot
// of any element: the slot is a word whatever it holds (a scalar, a
// reference, a box), or, for an element type of a narrow range, the
// narrower slot of the tag tag (finding #1540: the access is slotLoad /
// slotStore of that tag), so reading it in the frame is the runtime's
// seq_at without the call (R12, #1165: the call's status slot cost more
// than the read).
func (l *lowerer) emitSeqSlotChecked(seq, idx string, tag int) slotRef {
	return l.emitSeqSlotCheckedK(seq, idx, tag, false)
}

// emitSeqSlotCheckedK is emitSeqSlotChecked; known: the seq is a frame
// block of the element type (its tag is the static one), so the access
// needs no run-time width test.
func (l *lowerer) emitSeqSlotCheckedK(seq, idx string, tag int, known bool) slotRef {
	in := l.b.FreshReg()
	okL, badL := l.b.FreshLabel("seq_in"), l.b.FreshLabel("seq_out")
	n := l.seqWord(seq, 0, "i64")
	// the data and capacity words before the test: a seq's three words
	// are always readable (its payload holds at least them, L4), so the
	// loads sit where every iteration of a loop runs them and LICM can
	// hoist them out of it (F7b)
	ref := l.seqSlotInRange(seq, idx, tag, known, false)
	l.b.Emit("%s = icmp ult i64 %s, %s", in, idx, n)
	l.checkBranch(facts.CheckIndex, in, true, okL, badL, failIndex)
	l.b.StartBlock(okL)
	return ref
}

// emitSeqPositionCheck panics IndexOutOfRange unless the 0-based idx is a
// slot of seq, 0 <= idx < count(seq): the 1-based position idx + 1 is in
// 1..count(seq). It is `insert`'s bound (R-17-LIST-3, finding #2095): the
// runtime's insert routines also serve `prepend`, at slot 0 of a list that
// may be empty, so they accept idx = count and the position is checked here.
func (l *lowerer) emitSeqPositionCheck(seq, idx string) {
	in := l.b.FreshReg()
	okL, badL := l.b.FreshLabel("pos_in"), l.b.FreshLabel("pos_out")
	n := l.seqWord(seq, 0, "i64")
	l.b.Emit("%s = icmp ult i64 %s, %s", in, idx, n)
	l.checkBranch(facts.CheckIndex, in, true, okL, badL, failIndex)
	l.b.StartBlock(okL)
}

// seqPin is a list's words kept in frame slots for a loop (oir
// hoistUnique, oirEmitter.makeUnique; finding #2178): its length, its
// data block and its tag word, which the loop's element accesses read
// from the frame instead of the list's header.
type seqPin struct{ n, data, word string }

// storePin writes the words of the list seq into the pin's slots.
func (l *lowerer) storePin(seq string, p seqPin) {
	n := l.seqWord(seq, 0, "i64")
	l.b.Emit("store i64 %s, ptr %s", n, p.n)
	data := l.seqWord(seq, 16, "ptr")
	l.b.Emit("store ptr %s, ptr %s", data, p.data)
	word := l.seqWord(seq, 8, "i64")
	l.b.Emit("store i64 %s, ptr %s", word, p.word)
}

// seqWord reads the word at byte offset off (0 the length, 8 the capacity
// word with the slot tag, 16 the data pointer) of the seq seq, as ty,
// with the seq words' TBAA tag (F7b, L6). The address is an explicit
// getelementptr, offset 0 included, so the validator sees the offset.
func (l *lowerer) seqWord(seq string, off int, ty string) string {
	p, r := l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 %d", p, seq, off)
	ld := ir.Load{Dst: r, Ty: ty, Addr: p, Align: pAl8}
	if m := l.tbaaMark(ir.TbaaSeq); m != "" {
		ld.Promises = []string{m}
	}
	l.b.EmitLoad(ld)
	return r
}

// pinnedSlotChecked is emitSeqSlotCheckedK over a pinned list's words:
// the length test (IndexOutOfRange), then the slot idx of the data block,
// at the width the tag word gives.
func (l *lowerer) pinnedSlotChecked(p seqPin, idx string, tag int) slotRef {
	n, in, data := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	okL, badL := l.b.FreshLabel("seq_in"), l.b.FreshLabel("seq_out")
	l.b.Emit("%s = load i64, ptr %s", n, p.n)
	l.b.Emit("%s = icmp ult i64 %s, %s", in, idx, n)
	l.checkBranch(facts.CheckIndex, in, true, okL, badL, failIndex)
	l.b.StartBlock(okL)
	l.b.Emit("%s = load ptr, ptr %s", data, p.data)
	ref := slotRef{l: l, data: data, idx: idx, tag: tag}
	if tag != check.SlotTagWord {
		l.ensureSlotHelpers()
		w := l.b.FreshReg()
		l.b.Emit("%s = load i64, ptr %s", w, p.word)
		ref.dyn = l.b.FreshReg()
		l.b.Emit("%s = lshr i64 %s, %d", ref.dyn, w, check.SlotTagShift)
	}
	return ref
}

// seqSlotInRange is the slot idx of seq, an index the caller has checked
// against the length: the data block and, unless known, the seq's own tag
// (the width test of slotRef). anyTag: the test is made for a word tag too
// (a body over an erased element type reads whatever width its caller's
// List has, finding #1540; a Set built from a narrow source had its own).
func (l *lowerer) seqSlotInRange(seq, idx string, tag int, known, anyTag bool) slotRef {
	data := l.seqWord(seq, 16, "ptr")
	ref := slotRef{l: l, data: data, idx: idx, tag: tag}
	if (tag != check.SlotTagWord || anyTag) && !known {
		l.ensureSlotHelpers()
		cw := l.seqWord(seq, 8, "i64")
		ref.dyn = l.b.FreshReg()
		l.b.Emit("%s = lshr i64 %s, %d", ref.dyn, cw, check.SlotTagShift)
	}
	return ref
}

// emitTypedSeqVoid is the funnel of the void collection operations
// (Phase A, docs/notes/collections_monomorphisation.md section 13): it calls the
// instance `<op>_typed` of RuntimeCollections for the element type `elem`
// with the already-coerced operands `ops` ("ptr %x" / "i64 %y" texts),
// and returns false when the element is not of a typed kind or the
// package is absent, leaving the caller to emit the untyped call.
func (l *lowerer) emitTypedSeqVoid(op string, elem *check.TypeInfo, ops ...string) bool {
	wty, ok := typedWordElem(elem)
	if !ok {
		return false
	}
	mangled, ok := l.typedInstanceFor(op+"_typed", elem)
	if !ok {
		return false
	}
	zero := "0"
	if wty == "double" {
		zero = "0.0"
	}
	ops = append(ops, wty+" "+zero)
	l.b.Emit("call void %s(%s)", mangled, strings.Join(ops, ", "))
	return true
}

// listElemOfArg returns the element type of the List the call's first
// argument has, or nil when it is not a List.
func (l *lowerer) listElemOfArg(x *parse.CallExpr) *check.TypeInfo {
	if x == nil || len(x.Args) < 1 {
		return nil
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	if !ok || ti == nil || ti.Kind != check.TkSequence {
		return nil
	}
	return setElemType(ti)
}

// emitTypedSeqPtr is emitTypedSeqVoid for an operation returning a seq
// pointer: it returns the result register, or ok=false (nothing emitted)
// when the element is not of a typed kind or the package is absent.
func (l *lowerer) emitTypedSeqPtr(op string, elem *check.TypeInfo, ops ...string) (string, bool) {
	wty, ok := typedWordElem(elem)
	if !ok {
		return "", false
	}
	mangled, ok := l.typedInstanceFor(op+"_typed", elem)
	if !ok {
		return "", false
	}
	zero := "0"
	if wty == "double" {
		zero = "0.0"
	}
	ops = append(ops, wty+" "+zero)
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(%s)", r, mangled, strings.Join(ops, ", "))
	return r, true
}

// listElem returns the element type of a List type, or nil.
func listElem(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil || ti.Kind != check.TkSequence {
		return nil
	}
	return setElemType(ti)
}

// emitTypedSeqI64 is emitTypedSeqVoid for an operation returning a slot.
func (l *lowerer) emitTypedSeqI64(op string, elem *check.TypeInfo, ops ...string) (string, bool) {
	wty, ok := typedWordElem(elem)
	if !ok {
		return "", false
	}
	mangled, ok := l.typedInstanceFor(op+"_typed", elem)
	if !ok {
		return "", false
	}
	zero := "0"
	if wty == "double" {
		zero = "0.0"
	}
	ops = append(ops, wty+" "+zero)
	r := l.b.FreshReg()
	l.b.Emit("%s = call i64 %s(%s)", r, mangled, strings.Join(ops, ", "))
	return r, true
}

// setElem returns the element type of a Set type, or nil.
func setElem(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil || ti.Kind != check.TkSet {
		return nil
	}
	return setElemType(ti)
}

// emitTypedSeqBool is emitTypedSeqVoid for an operation returning an i1.
func (l *lowerer) emitTypedSeqBool(op string, elem *check.TypeInfo, ops ...string) (string, bool) {
	wty, ok := typedWordElem(elem)
	if !ok {
		return "", false
	}
	mangled, ok := l.typedInstanceFor(op+"_typed", elem)
	if !ok {
		return "", false
	}
	zero := "0"
	if wty == "double" {
		zero = "0.0"
	}
	ops = append(ops, wty+" "+zero)
	r := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(%s)", r, mangled, strings.Join(ops, ", "))
	return r, true
}

// typedMapKinds reports whether a Map's key and value are both held in
// their slots as the plain machine word (the Word and Real kinds), and
// returns their LLVM types.
func typedMapKinds(ti *check.TypeInfo) (k, v *check.TypeInfo, kw, vw string, ok bool) {
	if ti == nil || ti.Kind != check.TkCollection {
		return nil, nil, "", "", false
	}
	k, v = collKeyType(ti), collValueType(ti)
	var okK, okV bool
	kw, okK = typedWordElem(k)
	vw, okV = typedWordElem(v)
	return k, v, kw, vw, okK && okV
}

// typedInstanceFor2 is typedInstanceFor for a generic function over a
// key type K and a value type V (a Map operation).
func (l *lowerer) typedInstanceFor2(name string, k, v *check.TypeInfo) (string, bool) {
	fd, cr := l.typedCollFn(name)
	if fd == nil {
		return "", false
	}
	kn := sanitizeTypeName(l.instanceTypeName(k))
	vn := sanitizeTypeName(l.instanceTypeName(v))
	mangled := "@rcoll_" + name + "__K_" + kn + "__V_" + vn
	if l.genericInstances == nil {
		l.genericInstances = map[string]bool{}
	}
	if l.instCopyNames == nil {
		l.instCopyNames = map[*check.TypeInfo]string{}
	}
	if !l.genericInstances[mangled] {
		kc, vc := *k, *v
		l.instCopyNames[&kc] = kn
		l.instCopyNames[&vc] = vn
		l.genericInstances[mangled] = true
		l.genericQueue = append(l.genericQueue, genericInstance{
			fd: fd, pkg: l.pkg, mangled: mangled,
			subst: map[string]*check.TypeInfo{"K": &kc, "V": &vc},
			names: map[string]string{"K": kn, "V": vn},
			cr:    cr,
		})
	}
	return mangled, true
}

// emitTypedColl calls the Map operation `<op>_typed` for the Map type ti
// when its key and value are Word / Real kinds; ret is "void", "ptr",
// "i64" or "i1". It returns the result register ("" for void) and
// ok=false (nothing emitted) otherwise.
func (l *lowerer) emitTypedColl(op, ret string, ti *check.TypeInfo, ops ...string) (string, bool) {
	k, v, kw, vw, ok := typedMapKinds(ti)
	if !ok {
		return "", false
	}
	mangled, ok := l.typedInstanceFor2(op+"_typed", k, v)
	if !ok {
		return "", false
	}
	ops = append(ops, kw+" "+zeroOf(kw), vw+" "+zeroOf(vw))
	if ret == "void" {
		l.b.Emit("call void %s(%s)", mangled, strings.Join(ops, ", "))
		return "", true
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call %s %s(%s)", r, ret, mangled, strings.Join(ops, ", "))
	return r, true
}

// emitAppendSlot appends the existing slot word `raw` (an element read
// out of another collection) to the seq `res`: by the typed append of the
// element type ti when it is a typed kind, so the copy runs the kind's
// copy hook; by the untyped runtime append otherwise, and the slot takes
// res's own reference (dupSlot).
func (l *lowerer) emitAppendSlot(res, raw string, ti *check.TypeInfo) {
	if l.emitTypedSeqVoid("seq_append", ti, "ptr "+res, "i64 "+raw) {
		return
	}
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", res, raw)
	l.emitRTCall("void @brava_rt_seq_dup_last(ptr %s)", res) // res's own reference (phase P3)
}

// seqSlotFromWords is seqSlotInRange over a list's data pointer and
// capacity word read once (a `for x in xs` walk holds them in frame slots,
// LR2 of finding #2331): the slot idx at the width the static tag says,
// tested against the word's own tag unless the element type fixes the
// width (anyTag false and the tag a word's).
func (l *lowerer) seqSlotFromWords(data, capWord, idx string, tag int, anyTag bool) slotRef {
	ref := slotRef{l: l, data: data, idx: idx, tag: tag}
	if tag != check.SlotTagWord || anyTag {
		l.ensureSlotHelpers()
		ref.dyn = l.b.FreshReg()
		l.b.Emit("%s = lshr i64 %s, %d", ref.dyn, capWord, check.SlotTagShift)
	}
	return ref
}
