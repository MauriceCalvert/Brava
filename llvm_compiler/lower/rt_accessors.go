package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/facts"
	"bravac/lower/ir"
)

// Reads of the layouts the compiler builds (a seq's words and slots, a
// union's tag word, a Store header) are inline instructions, never calls
// into the runtime. Each runtime function below only reads or writes such a
// layout; its call cost more than its load, hid the value from every
// per-unit pass (LICM, GVN, the vectoriser: a call may write anything),
// and made LTO's inliner the only way to the load. The lowerer emits the
// instructions of the helpers in this file instead, and the validator
// refuses a call to any of these functions outside the runtime unit
// (ir.Module.Denied, set from runtimeAccessors at module creation): a new
// accessor goes into this list and gets its helper here.
//
// The layouts (Runtime/sequences.brava, Runtime/memory.brava):
//
//	seq:   [0] length i64 | [8] capacity (low 40 bits), Map tail (40..55),
//	       slot tag (top byte) | [16] data ptr (slots of the tag's width)
//	union: [0] variant tag i64 (a boxed union's payload)
//	Store: [-16] descriptor (low 56 bits) and tag | [-8] holder count
var runtimeAccessors = map[string]string{
	"seq_length":           "seq word 0: the length (seqCount)",
	"os_list_length":       "seq word 0: the length (seqCount)",
	"seq_capacity":         "seq word 8, low 40 bits (seqCapacity)",
	"seq_tag":              "seq word 8, top byte (seqTagWord)",
	"seq_data_inline":      "seq word 16 against the address past the words",
	"net_bytes_data":       "seq word 16: the data pointer (seqData)",
	"net_bytes_set_length": "seq word 0 written (seqSetCount)",
	"coll_tail":            "seq word 8, bits 40..55 (a Map's pending run)",
	"seq_slot":             "a slot in range at the seq's tag (seqSlotRead)",
	"seq_slot_set":         "a slot in range written at the seq's tag (seqSlotWrite)",
	"seq_at":               "a slot after the bounds check (seqAt)",
	"seq_set":              "a slot written after the bounds check (seqSet)",
	"seq_first":            "slot 0 after the count(s) >= 1 check (seqEnd)",
	"seq_last":             "slot count-1 after the count(s) >= 1 check (seqEnd)",
	"layout_raw_bits":      "slot 0 after the bounds check (seqAt)",
	"store_descriptor":     "Store header word -16, low 56 bits (brava_store_descriptor)",
	"unique":               "Store header word -8 = 1 (brava_store_unique)",
}

// deniedAccessors is runtimeAccessors as the validator's deny-list: each
// symbol and its no-raise twin.
func deniedAccessors() map[string]string {
	out := make(map[string]string, 2*len(runtimeAccessors))
	for name, what := range runtimeAccessors {
		out["@brava_rt_"+name] = what
		out["@brava_rt_"+name+SuffixNR] = what
	}
	return out
}

// mustNotCallAccessor panics (the lowerer's loud failure) when line, a
// runtime call the lowerer is about to emit, calls an accessor: the
// emission site must use the inline helper.
func mustNotCallAccessor(line string) {
	i := strings.Index(line, "@brava_rt_")
	if i < 0 {
		return
	}
	name := line[i+len("@brava_rt_"):]
	if k := strings.IndexAny(name, "(. "); k >= 0 {
		name = name[:k]
	}
	if what, ok := runtimeAccessors[name]; ok {
		panic(fmt.Sprintf("lower: a call of the runtime accessor brava_rt_%s (%s): emit the inline read (rt_accessors.go): %s", name, what, line))
	}
}

// seqCount is the length of the seq s (word 0): a List, Set, Map or
// String. No null test, as the runtime's seq_length had none.
func (l *lowerer) seqCount(s string) string {
	return l.seqWord(s, 0, "i64")
}

// seqData is the data pointer of the seq s (word 16).
func (l *lowerer) seqData(s string) string {
	return l.seqWord(s, 16, "ptr")
}

// seqSetCount writes the length word of the seq s (a write of a seq's
// words carries no TBAA tag, 3.4a).
func (l *lowerer) seqSetCount(s, n string) {
	l.b.Emit("store i64 %s, ptr %s, "+pAl8, n, s)
}

// seqSlotRead is slot idx of the seq s, an index the caller knows to be
// below its length (a loop's step after its test against the length it
// read, a cell of a pack): the runtime's seq_slot, at the width the seq's
// own tag gives, through the module's slot helper (alwaysinline). One
// block: a loop whose back edge names its body block stays well formed.
func (l *lowerer) seqSlotRead(s, idx string) string {
	l.ensureSlotHelpers()
	data := l.seqData(s)
	cw := l.seqWord(s, 8, "i64")
	tag, r := l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = lshr i64 %s, %d", tag, cw, check.SlotTagShift)
	l.b.Emit("%s = call i64 @brava_slot_load(ptr %s, i64 %s, i64 %s)", r, data, idx, tag)
	return r
}

// seqSlotWrite writes v into slot idx of s, an index known in range, at
// the width the seq's own tag gives: the module's @brava_seq_slot_put
// (alwaysinline), which W3 reads as the runtime's seq_set it replaces (an
// update in place: the sole holding; the cell moves into the slot).
func (l *lowerer) seqSlotWrite(s, idx, v string) {
	l.ensureSeqSlotPut()
	l.b.Emit("call void @brava_seq_slot_put(ptr %s, i64 %s, i64 %s)", s, idx, v)
}

// ensureSeqSlotPut adds @brava_seq_slot_put to the module once.
func (l *lowerer) ensureSeqSlotPut() {
	if l.seqSlotPut {
		return
	}
	l.seqSlotPut = true
	l.ensureSlotHelpers()
	seq := l.tbaaAttach(ir.TbaaSeq)
	l.b.Mod.AddGlobal(`define internal void @brava_seq_slot_put(ptr %s, i64 %i, i64 %v) alwaysinline {
entry:
  %dp = getelementptr i8, ptr %s, i64 16
  %d = load ptr, ptr %dp, ` + pAl8 + seq + `
  %cp = getelementptr i8, ptr %s, i64 8
  %c = load i64, ptr %cp, ` + pAl8 + seq + `
  %t = lshr i64 %c, ` + fmt.Sprint(check.SlotTagShift) + `
  call void @brava_slot_store(ptr %d, i64 %i, i64 %t, i64 %v)
  ret void
}`)
}

// seqIndexCheck raises IndexOutOfRange, as the runtime's seq_at and
// seq_set did, unless the 0-based idx is a slot of s (idx < 0 reads as a
// large unsigned value). It ends the current block: the code after it is
// in a block of its own.
func (l *lowerer) seqIndexCheck(s, idx string) {
	n := l.seqCount(s)
	in := l.b.FreshReg()
	okL, badL := l.b.FreshLabel("seq_in"), l.b.FreshLabel("seq_out")
	l.b.Emit("%s = icmp ult i64 %s, %s", in, idx, n)
	l.checkBranch(facts.CheckIndex, in, true, okL, badL, failIndex)
	l.b.StartBlock(okL)
}

// seqAt is the runtime's seq_at inline: slot idx (0-based) of s, checked.
// The check ends the current block (seqIndexCheck); a read the caller
// knows in range is seqSlotRead.
func (l *lowerer) seqAt(s, idx string) string {
	l.seqIndexCheck(s, idx)
	return l.seqSlotRead(s, idx)
}

// seqSet is the runtime's seq_set inline: v into slot idx of s, checked.
func (l *lowerer) seqSet(s, idx, v string) {
	l.seqIndexCheck(s, idx)
	l.seqSlotWrite(s, idx, v)
}

// seqEnd is the runtime's seq_first (last false) or seq_last (last
// true) inline: an empty seq violates `require count(s) >= 1` and panics
// AssertError with the runtime's message (R-17-LIST-2).
func (l *lowerer) seqEnd(s string, last bool) string {
	name := "first"
	if last {
		name = "last"
	}
	n := l.seqCount(s)
	ne := l.b.FreshReg()
	okL, badL := l.b.FreshLabel("seq_end"), l.b.FreshLabel("seq_empty")
	l.b.Emit("%s = icmp ne i64 %s, 0", ne, n)
	l.checkBranch(facts.CheckRequire, ne, true, okL, badL,
		checkFailure{msg: "AssertError: require precondition violated in " + name + " (count(s) >= 1)"})
	l.b.StartBlock(okL)
	idx := "0"
	if last {
		idx = l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, 1", idx, n)
	}
	return l.seqSlotRead(s, idx)
}

// unionTag is the variant tag of a boxed union value (its payload's word
// 0, written at construction).
func (l *lowerer) unionTag(ut *check.TypeInfo, obj string) string {
	return l.loadTag(l.unionTagType(ut), obj)
}

// inlineAccessorCall emits a call of a runtime accessor the lowering of a
// source-level call reached (`count(xs)`, a Core function bound to the
// runtime's seq_at, `first(xs)`) as its inline read: the result register
// ("" for a write), or false when mangled is no accessor. The arguments
// are already coerced to the runtime signature's types.
func (l *lowerer) inlineAccessorCall(mangled string, args []value) (string, bool) {
	name, ok := strings.CutPrefix(mangled, "@brava_rt_")
	if !ok {
		return "", false
	}
	if _, ok := runtimeAccessors[name]; !ok {
		return "", false
	}
	arg := func(i int) string {
		if i >= len(args) {
			panic(fmt.Sprintf("lower: %s called with %d arguments", mangled, len(args)))
		}
		return args[i].reg
	}
	switch name {
	case "seq_length", "os_list_length":
		return l.seqCount(arg(0)), true
	case "seq_at":
		return l.seqAt(arg(0), arg(1)), true
	case "layout_raw_bits":
		return l.seqAt(arg(0), "0"), true
	case "seq_set":
		l.seqSet(arg(0), arg(1), arg(2))
		return "", true
	case "seq_slot":
		return l.seqSlotRead(arg(0), arg(1)), true
	case "seq_slot_set":
		l.seqSlotWrite(arg(0), arg(1), arg(2))
		return "", true
	case "seq_first":
		return l.seqEnd(arg(0), false), true
	case "seq_last":
		return l.seqEnd(arg(0), true), true
	case "seq_capacity":
		w, r := l.seqWord(arg(0), 8, "i64"), l.b.FreshReg()
		l.b.Emit("%s = and i64 %s, %d", r, w, int64(1)<<40-1)
		return r, true
	case "seq_tag":
		w, r := l.seqWord(arg(0), 8, "i64"), l.b.FreshReg()
		l.b.Emit("%s = lshr i64 %s, %d", r, w, check.SlotTagShift)
		return r, true
	case "coll_tail":
		w, m, r := l.seqWord(arg(0), 8, "i64"), l.b.FreshReg(), l.b.FreshReg()
		l.b.Emit("%s = and i64 %s, %d", m, w, int64(1)<<56-int64(1)<<40)
		l.b.Emit("%s = lshr i64 %s, 40", r, m)
		return r, true
	case "seq_data_inline":
		d, past, r := l.seqData(arg(0)), l.b.FreshReg(), l.b.FreshReg()
		l.b.Emit("%s = getelementptr i8, ptr %s, i64 %d", past, arg(0), seqHeaderBytes)
		l.b.Emit("%s = icmp eq ptr %s, %s", r, d, past)
		return r, true
	case "store_descriptor":
		// the header is the Store's (W2): its helper reads it
		l.ensureStoreHelpers()
		r := l.b.FreshReg()
		l.b.Emit("%s = call i64 @brava_store_descriptor(ptr %s)", r, arg(0))
		return r, true
	case "unique":
		l.ensureStoreHelpers()
		r := l.b.FreshReg()
		l.b.Emit("%s = call i1 @brava_store_unique(ptr %s)", r, arg(0))
		return r, true
	case "net_bytes_data":
		return l.seqData(arg(0)), true
	case "net_bytes_set_length":
		l.seqSetCount(arg(0), arg(1))
		return "", true
	}
	panic("lower: no inline form for the runtime accessor " + mangled + " (rt_accessors.go)")
}

// The same reads for a function the lowerer writes whole as text: the
// lines defining dst (named registers derived from dst's name, so several
// reads in one body stay apart). seq and idx are operands as the text
// spells them (`%v`, `3`); the text carries no promise.

// seqCountText is the lines reading the length of seq into dst.
func seqCountText(dst, seq string) []string {
	return []string{fmt.Sprintf("  %s = load i64, ptr %s", dst, seq)}
}

// textTemp is the stem of the named registers a text read defining dst
// uses: a name of its own whatever dst is (a numbered `%5` cannot take a
// suffix).
func textTemp(dst string) string {
	return "%acc." + strings.TrimPrefix(dst, "%")
}

// seqSlotText is the lines reading slot idx of seq, an index in range,
// into dst, at the width the seq's own tag gives (the module's slot
// helper: ensureSlotHelpers).
func (l *lowerer) seqSlotText(dst, seq, idx string) []string {
	l.ensureSlotHelpers()
	t := textTemp(dst)
	return []string{
		fmt.Sprintf("  %s.dp = getelementptr i8, ptr %s, i64 16", t, seq),
		fmt.Sprintf("  %s.d = load ptr, ptr %s.dp", t, t),
		fmt.Sprintf("  %s.cp = getelementptr i8, ptr %s, i64 8", t, seq),
		fmt.Sprintf("  %s.c = load i64, ptr %s.cp", t, t),
		fmt.Sprintf("  %s.t = lshr i64 %s.c, %d", t, t, check.SlotTagShift),
		fmt.Sprintf("  %s = call i64 @brava_slot_load(ptr %s.d, i64 %s, i64 %s.t)", dst, t, idx, t),
	}
}
