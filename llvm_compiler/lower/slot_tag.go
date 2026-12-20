package lower

import (
	"bravac/lower/ir"
	"fmt"
	"strconv"
	"strings"

	"bravac/check"
)

// The slot width of a List (finding #1540): every List stores its elements
// in slots of the width its element type gives (check.SlotTag), a one-byte
// tag in the top byte of the seq's capacity word. This file holds the
// lowerer's side: the load and store of a slot of a tag, as constants (a
// site that knows its element type) or through the runtime-only intrinsics
// brava.slot_load / brava.slot_store (the runtime's own code, whose tag is
// the seq's word), the capacity word of a header the lowerer writes, and
// the width of a static element.

// slotHelperText defines the two functions the intrinsics lower to: the
// slot `i` of the data block `d` read or written at the width of the tag
// `t` (0 the 8-byte word; 1, 2, 3 the 4, 2, 1-byte slots zero-extended; 5,
// 6, 7 the same sign-extended). They are inlined; a constant tag folds the
// dispatch away. The tests run in the order of the likely cases, the word
// first (mdLikely, one test and a branch), then the width, bytes before
// code points before the 2-byte slots (the sign is a
// select, not a branch): a chain of compares LLVM keeps as compares,
// where a switch over the seven tags became a jump table, an indirect
// branch that mispredicts when several tags share one site (finding
// #1774).
var slotHelperText = `define internal i64 @brava_slot_load(ptr %d, i64 %i, i64 %t) alwaysinline {
entry:
  %w = and i64 %t, 3
  %wide = icmp eq i64 %w, 0
  br i1 %wide, label %w64, label %n, !prof LIKELY
w64:
  %wp = getelementptr ` + pInb + ` i64, ptr %d, i64 %i
  %wv = load i64, ptr %wp, ` + pAl8 + `SLOTTBAA
  ret i64 %wv
n:
  %sg = and i64 %t, 4
  %neg = icmp ne i64 %sg, 0
  %is8 = icmp eq i64 %w, 3
  br i1 %is8, label %u8, label %n2
n2:
  %is32 = icmp eq i64 %w, 1
  br i1 %is32, label %u32, label %u16
u32:
  %p32 = getelementptr ` + pInb + ` i32, ptr %d, i64 %i
  %v32 = load i32, ptr %p32, ` + pAl4 + `SLOTTBAA
  %z32 = zext i32 %v32 to i64
  %e32 = sext i32 %v32 to i64
  %r32 = select i1 %neg, i64 %e32, i64 %z32
  ret i64 %r32
u16:
  %p16 = getelementptr ` + pInb + ` i16, ptr %d, i64 %i
  %v16 = load i16, ptr %p16, ` + pAl2 + `SLOTTBAA
  %z16 = zext i16 %v16 to i64
  %e16 = sext i16 %v16 to i64
  %r16 = select i1 %neg, i64 %e16, i64 %z16
  ret i64 %r16
u8:
  %p8 = getelementptr ` + pInb + ` i8, ptr %d, i64 %i
  %v8 = load i8, ptr %p8, ` + pAl1 + `SLOTTBAA
  %z8 = zext i8 %v8 to i64
  %e8 = sext i8 %v8 to i64
  %r8 = select i1 %neg, i64 %e8, i64 %z8
  ret i64 %r8
}

define internal void @brava_slot_store(ptr %d, i64 %i, i64 %t, i64 %v) alwaysinline {
entry:
  %w = and i64 %t, 3
  %wide = icmp eq i64 %w, 0
  br i1 %wide, label %b64, label %n, !prof LIKELY
n:
  %is8 = icmp eq i64 %w, 3
  br i1 %is8, label %b8, label %n2
n2:
  %is32 = icmp eq i64 %w, 1
  br i1 %is32, label %b32, label %b16
b64:
  %p64 = getelementptr ` + pInb + ` i64, ptr %d, i64 %i
  store i64 %v, ptr %p64, ` + pAl8 + `SLOTTBAA
  ret void
b32:
  %p32 = getelementptr ` + pInb + ` i32, ptr %d, i64 %i
  %t32 = trunc i64 %v to i32
  store i32 %t32, ptr %p32, ` + pAl4 + `SLOTTBAA
  ret void
b16:
  %p16 = getelementptr ` + pInb + ` i16, ptr %d, i64 %i
  %t16 = trunc i64 %v to i16
  store i16 %t16, ptr %p16, ` + pAl2 + `SLOTTBAA
  ret void
b8:
  %p8 = getelementptr ` + pInb + ` i8, ptr %d, i64 %i
  %t8 = trunc i64 %v to i8
  store i8 %t8, ptr %p8, ` + pAl1 + `SLOTTBAA
  ret void
}`

// slotLoopMD marks the back edge of a copy loop over the few slots of an
// inline block (at most inlineCap, a handful): not vectorised, whose
// run-time overlap and trip-count tests cost more than the loop (finding
// #1774).
func (l *lowerer) slotLoopMD() string { return "!llvm.loop " + l.mdNoVectorLoop() }

// ensureSlotHelpers adds the slot functions to the module once.
func (l *lowerer) ensureSlotHelpers() {
	if l.slotHelpers {
		return
	}
	l.slotHelpers = true
	// (its branch weights from the module's registry: `LIKELY`)
	// and each slot access's TBAA tag (F7b, L6: the helpers read and
	// write a slot of a seq's data block, nothing else)
	l.b.Mod.AddGlobal(strings.NewReplacer("!prof LIKELY", "!prof "+l.mdLikely(), "SLOTTBAA", l.tbaaAttach(ir.TbaaSlot)).Replace(slotHelperText))
}

// slotTagOf is the width tag of a List whose element type is elem; a type
// the lowerer cannot see (nil, an unbound type parameter) is the word.
func slotTagOf(elem *check.TypeInfo) int {
	if elem == nil || hasTypeParam(elem) {
		return check.SlotTagWord
	}
	return check.SlotTag(elem)
}

// slotWidthKnown reports whether the slot width of the collection type ti
// is fixed by its static type: ti is a List (a String among them) whose
// element type is bound. Every seq of such a type has the width
// slotTagOf(element) at run time: a typed producer takes it from the static
// type, an untyped one copies the source's, and a List of another element
// type is not bound to it (R-02-VAR-1, finding #2401). A Set or a Map is
// read through the seq's own tag (a Set built from a narrow source keeps
// its slots), and a body over an element type parameter is erased: it
// steps whatever width its caller's List has (finding #1540).
func slotWidthKnown(ti *check.TypeInfo) bool {
	ti = check.AsList(ti)
	if ti == nil || ti.Kind != check.TkSequence {
		return false
	}
	el := setElemType(ti)
	if el == nil {
		return false
	}
	switch el.Kind {
	case check.TkTypeParam, check.TkBad, check.TkContract:
		return false
	}
	return !hasTypeParam(el)
}

// listSlotTag is the tag of the seq of the collection type ti: a List's by
// its element; a Set's and a Map's slots are words.
func listSlotTag(ti *check.TypeInfo) int {
	ti = check.AsList(ti)
	if ti == nil || ti.Kind != check.TkSequence {
		return check.SlotTagWord
	}
	return slotTagOf(setElemType(ti))
}

// inlineTagOf is the slot tag of an inline block of type ti, or -1 when
// ti is not a List (a Set's or a Map's block reads its tag at run time).
func inlineTagOf(ti *check.TypeInfo) int {
	ti = check.AsList(ti)
	if ti == nil || ti.Kind != check.TkSequence {
		return -1
	}
	return listSlotTag(ti)
}

// capWord is the capacity word of a header of capacity c and tag t, as the
// LLVM constant (an i64 literal).
func capWord(c int64, tag int) int64 {
	return c | int64(tag)<<check.SlotTagShift
}

// slotRef is a checked slot of a List in the frame: the data block, the
// index and the tag of the element type. A word slot is read and written
// as a word; a narrow one at the width the seq's own capacity word says
// (dyn), taken inline, on the likely edge, when it is the element type's
// (a seq an erased generic body built holds words, whatever its static
// type, finding #1540), so an access never misreads a seq of another tag.
// A frame block's tag is its type's by construction: its slotRef has no
// dyn and the access is the plain load or store (finding #1774).
type slotRef struct {
	l         *lowerer
	data, idx string
	dyn       string
	tag       int
}

// load reads the slot as the i64 its type gives.
func (r slotRef) load() string {
	l := r.l
	if r.dyn == "" {
		return slotLoadP(l.b.Emit, l.b.FreshReg, slotAddr(l.b.Emit, l.b.FreshReg, r.data, r.idx, r.tag), r.tag, l.tbaaMark(ir.TbaaSlot))
	}
	fast, slow, join := l.b.FreshLabel("slot_fast"), l.b.FreshLabel("slot_dyn"), l.b.FreshLabel("slot_join")
	same := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, %d", same, r.dyn, r.tag)
	l.b.Emit("br i1 %s, label %%%s, label %%%s, !prof %s", same, fast, slow, l.mdLikely())
	l.b.StartBlock(fast)
	fv := slotLoadP(l.b.Emit, l.b.FreshReg, slotAddr(l.b.Emit, l.b.FreshReg, r.data, r.idx, r.tag), r.tag, l.tbaaMark(ir.TbaaSlot))
	l.b.Emit("br label %%%s", join)
	l.b.StartBlock(slow)
	sv := l.b.FreshReg()
	l.b.Emit("%s = call i64 @brava_slot_load(ptr %s, i64 %s, i64 %s)", sv, r.data, r.idx, r.dyn)
	l.b.Emit("br label %%%s", join)
	l.b.StartBlock(join)
	res := l.b.FreshReg()
	l.b.Emit("%s = phi i64 [ %s, %%%s ], [ %s, %%%s ]", res, fv, fast, sv, slow)
	return res
}

// store writes the i64 v to the slot.
func (r slotRef) store(v string) {
	l := r.l
	if r.dyn == "" {
		slotStoreP(l.b.Emit, l.b.FreshReg, slotAddr(l.b.Emit, l.b.FreshReg, r.data, r.idx, r.tag), v, r.tag, l.tbaaAttach(ir.TbaaSlot))
		return
	}
	// the element type's width inline, any other tag through the helper
	fast, slow, join := l.b.FreshLabel("slot_sfast"), l.b.FreshLabel("slot_sdyn"), l.b.FreshLabel("slot_sjoin")
	same := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, %d", same, r.dyn, r.tag)
	l.b.Emit("br i1 %s, label %%%s, label %%%s, !prof %s", same, fast, slow, l.mdLikely())
	l.b.StartBlock(fast)
	slotStoreP(l.b.Emit, l.b.FreshReg, slotAddr(l.b.Emit, l.b.FreshReg, r.data, r.idx, r.tag), v, r.tag, l.tbaaAttach(ir.TbaaSlot))
	l.b.Emit("br label %%%s", join)
	l.b.StartBlock(slow)
	l.b.Emit("call void @brava_slot_store(ptr %s, i64 %s, i64 %s, i64 %s)", r.data, r.idx, r.dyn, v)
	l.b.Emit("br label %%%s", join)
	l.b.StartBlock(join)
}

// widenListSlots is the List of type dst (a List, a String among them) with
// the elements of the List v: v's own reference when v's slots already have
// dst's width, else a new List of dst's width holding the same elements
// (the runtime's seq_widen). The widening of a List of a subset
// (R-02-SUBSET-3: an Ascii, 1-byte slots, where a String is expected, 4-byte
// slots) is a conversion of the representation, never an alias: a store of a
// code point into a narrow List would drop its high bits (R-17-LIST-15). The
// width is read from the seq's own capacity word, so a seq of any producer is
// judged by what it holds, not by its static type. The result is an owned
// reference; v is only read.
func (l *lowerer) widenListSlots(v value, dst *check.TypeInfo) value {
	seq := coerce(l.b, v, "ptr")
	tag := slotTagOf(setElemType(check.AsList(dst)))
	desc := fmt.Sprint(storeKindCollection)
	if d := l.collDescriptor(dst); d != "" {
		desc = "ptrtoint (ptr " + d + " to i64)"
	}
	res := l.b.FreshReg()
	l.emitRTCallAssign(res, "ptr @brava_rt_seq_widen(ptr %s, i64 %s, i64 %d)", seq, desc, tag)
	return value{reg: res, ty: "ptr"}
}

// emitCopySlots copies n slots (an i64 operand) of the width of tag from
// src to dst, forward, in the current block: one load and one store of the
// slot's own type per slot, a loop LLVM neither turns into a call nor
// vectorises (slotLoopMD: the blocks are a handful of slots, where the
// vector loop's run-time overlap and trip-count tests cost more than the
// loop; finding #1774). A block's data is its own and aligned to its width.
func (l *lowerer) emitCopySlots(dst, src, n string, tag int) {
	pre := l.b.Block.Label
	ty := slotIntType(tag)
	head, body, end := l.b.FreshLabel("cpy_h"), l.b.FreshLabel("cpy_b"), l.b.FreshLabel("cpy_end")
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(head)
	i, i1, more := "%"+head+".i", "%"+head+".i1", "%"+head+".more"
	l.b.Emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, i1, body)
	l.b.Emit("%s = icmp ult i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, body, end)
	l.b.StartBlock(body)
	sp, dp, v := "%"+body+".sp", "%"+body+".dp", "%"+body+".v"
	l.b.Emit("%s = getelementptr "+pInb+" %s, ptr %s, i64 %s", sp, ty, src, i)
	l.b.EmitLoad(ir.Load{Dst: v, Ty: ty, Addr: sp, Align: pAl1})
	l.b.Emit("%s = getelementptr "+pInb+" %s, ptr %s, i64 %s", dp, ty, dst, i)
	l.b.Emit("store %s %s, ptr %s, "+pAl1+"", ty, v, dp)
	l.b.Emit("%s = add i64 %s, 1", i1, i)
	l.b.Emit("br label %%%s, %s", head, l.slotLoopMD())
	l.b.StartBlock(end)
}

// slotIntType is the LLVM integer type of a slot of the tag's width.
func slotIntType(tag int) string {
	switch slotShift(tag) {
	case 3:
		return "i64"
	case 2:
		return "i32"
	case 1:
		return "i16"
	}
	return "i8"
}

// slotShift is the log2 of the slot width of the tag.
func slotShift(tag int) int {
	switch check.SlotBytes(tag) {
	case 8:
		return 3
	case 4:
		return 2
	case 2:
		return 1
	}
	return 0
}

// slotAddr is the address of slot idx (an i64 operand, or a constant) of
// the data block data whose slots have the tag tag.
func slotAddr(emit func(string, ...any), reg func() string, data, idx string, tag int) string {
	p := reg()
	switch check.SlotBytes(tag) {
	case 8:
		emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %s", p, data, idx)
	case 4:
		emit("%s = getelementptr "+pInb+" i32, ptr %s, i64 %s", p, data, idx)
	case 2:
		emit("%s = getelementptr "+pInb+" i16, ptr %s, i64 %s", p, data, idx)
	default:
		emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 %s", p, data, idx)
	}
	return p
}

// slotLoad emits the read of the slot at address p (slotAddr) of the tag
// tag and returns its i64 value, extended as the tag says.
func slotLoad(emit func(string, ...any), reg func() string, p string, tag int) string {
	return slotLoadP(emit, reg, p, tag, "")
}

// slotLoadP is slotLoad with the access's TBAA promise prom ("" for none).
func slotLoadP(emit func(string, ...any), reg func() string, p string, tag int, prom string) string {
	var ps []string
	if prom != "" {
		ps = []string{prom}
	}
	r := reg()
	w := check.SlotBytes(tag)
	if w == 8 {
		emit("%s", ir.LoadLine(ir.Load{Dst: r, Ty: "i64", Addr: p, Align: pAl8, Promises: ps}))
		return r
	}
	n := reg()
	emit("%s", ir.LoadLine(ir.Load{Dst: n, Ty: fmt.Sprintf("i%d", w*8), Addr: p, Align: pAlign(w), Promises: ps}))
	ext := "zext"
	if check.SlotSigned(tag) {
		ext = "sext"
	}
	emit("%s = %s i%d %s to i64", r, ext, w*8, n)
	return r
}

// slotStore emits the write of the i64 value v to the slot at address p
// (slotAddr) of the tag tag, truncated to its width.
func slotStore(emit func(string, ...any), reg func() string, p, v string, tag int) {
	slotStoreP(emit, reg, p, v, tag, "")
}

// slotStoreP is slotStore with the access's TBAA attachment attach
// (", !tbaa …", or "" for none).
func slotStoreP(emit func(string, ...any), reg func() string, p, v string, tag int, attach string) {
	w := check.SlotBytes(tag)
	if w == 8 {
		emit("store i64 %s, ptr %s, "+pAl8+"%s", v, p, attach)
		return
	}
	t := reg()
	emit("%s = trunc i64 %s to i%d", t, v, w*8)
	emit("store i%d %s, ptr %s, %s%s", w*8, t, p, pAlign(w), attach)
}

// slotLLVMType is the LLVM element type of a static data array of slots of
// the tag tag.
func slotLLVMType(tag int) string {
	return fmt.Sprintf("i%d", check.SlotBytes(tag)*8)
}

// packSlots lays the integer slot values slots (decimal literals) out at the
// width of the tag as the little-endian bytes of n i64 words, zero-padded:
// the storage of a static inline List whose block is an array of words.
func packSlots(slots []string, tag int, n int64) []string {
	w := check.SlotBytes(tag)
	buf := make([]byte, 8*n)
	for i, s := range slots {
		v, err := strconv.ParseInt(s, 10, 64)
		if err != nil {
			panic(fmt.Sprintf("lower: the static slot %q of a List of %d-byte slots is not an integer (finding #1540)", s, w))
		}
		for k := 0; k < w; k++ {
			buf[i*w+k] = byte(uint64(v) >> (8 * uint(k)))
		}
	}
	out := make([]string, n)
	for i := range out {
		var x uint64
		for k := 0; k < 8; k++ {
			x |= uint64(buf[i*8+k]) << (8 * uint(k))
		}
		out[i] = strconv.FormatInt(int64(x), 10)
	}
	return out
}
