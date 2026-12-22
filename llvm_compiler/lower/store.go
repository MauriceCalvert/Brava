package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// The Store's compile-time constants and the count primitives the lowerer
// emits into a unit (docs/spec/design/rc_reliability.md section 2, phase P1 of
// docs/implement/rc_migration_plan.md). Every heap value carries the uniform header
// (D-RC-1): a descriptor word at -16 and a count word at -8. The run-time
// half is Runtime/memory.brava; the kind codes are
// Runtime/store_kinds.brava's, kept in step by TestStoreKindsInStep.

const (
	storeImmortal       = 0  // STORE_IMMORTAL: the count word of immortal storage
	storeKindWide       = 2  // STORE_WIDE (1 is retired: a String is a List(CodePoint))
	storeKindCollection = 12 // STORE_COLLECTION: a List, Set or Map header
	storeKindObject     = 13 // STORE_OBJECT: a class object or group value
	storeKindVariant    = 14 // STORE_VARIANT: a counted union's variant value
	storeKindRawSeq     = 15 // STORE_RAW_SEQ: a seq of raw slots
	storeKindSeqSeq     = 16 // STORE_SEQ_SEQ: a seq of raw-slot seqs the runtime builds
	storeKinds          = 17 // STORE_KINDS
)

// storeHelperText defines the Store's count primitives for a value with the
// uniform header: dup adds a reference, drop gives one back and reports
// whether it was the last (the caller then releases the children and frees
// the storage). The immortal count is never changed. They are the only
// lowered code that touches a header (W2, storecheck.go): every other
// function asks them. The sole holder (a count of 1) is the last without
// the atomic update: no other holder exists to change the count. Holders
// may be in different tasks (R-00-PERF-3), so a shared count is updated
// atomically in a program that can share: every count access first reads
// the link word @brava_multitask (MultitaskSymbol), which the driver
// defines at the link (cmd/bravac/multitask.go, rule A1 of
// docs/implement/ir_codegen_review.md 5.9). It is 0 only when no code the
// program can reach starts a thread, a task or a channel, or runs Brava
// code on a thread of a foreign library's; every count is then task-local
// and the access is a plain load, add and store. LTO folds the word, so a
// single-task image keeps no atomic count access and a multitask image
// keeps the atomic path unchanged. unique reports the sole holder (D-RC-4's test); immortal
// reports frame or static storage (count 0). pair is unique's test for a
// reference held twice by known holders: a template constructor's
// in-place variant (rebind.go) holds its own copy of the template while
// the caller's binding, which drops it right after the call, holds the
// other; a count of 2 is then the caller's sole holding (D-RC-4); an
// element rebuilt from itself counts its container's slot and its own
// read as the two (elemUpdate). count_is is the in-place variant's test
// against the count of holders its caller knows (rebind.go). immortal
// reports frame or static storage (count 0): a
// `mutable` bounded parameter's inline block is updated in place.
//
// Each count access carries the header's TBAA tag (F7) outside the
// runtime unit and debug builds: LLVM may keep a field read across a
// count update.
//
// In a unit built with --debug-heap (storeCheckText) dup and drop first
// call the debug heap's brava_rt_store_check, which reports a value
// without a Store header or a freed one (docs/implement/rc_migration_plan.md P2's
// loud-fail net); the production runtime defines it empty.
var storeHelperText = `define internal void @brava_store_dup(ptr %v) alwaysinline {
entry:
  CHECK
  %rc = getelementptr ` + pInb + ` i8, ptr %v, i64 -8
  MULTITASK
  br i1 %plain, label %pl, label %at
pl:
  TALLY0
  %pcur = load i64, ptr %rc, ` + pAl8 + `TBAA
  %pimm = icmp eq i64 %pcur, 0
  br i1 %pimm, label %done, label %padd
padd:
  %pnew = add i64 %pcur, 1
  store i64 %pnew, ptr %rc, ` + pAl8 + `TBAA
  br label %done
at:
  TALLY1
  %cur = load atomic i64, ptr %rc monotonic, ` + pAl8 + `TBAA
  %imm = icmp eq i64 %cur, 0
  br i1 %imm, label %done, label %add
add:
  %old = atomicrmw add ptr %rc, i64 1 monotonicTBAA
  br label %done
done:
  ret void
}

define internal i1 @brava_store_drop(ptr %v) alwaysinline {
entry:
  CHECK
  %rc = getelementptr ` + pInb + ` i8, ptr %v, i64 -8
  MULTITASK
  br i1 %plain, label %pl, label %at
pl:
  TALLY2
  %pcur = load i64, ptr %rc, ` + pAl8 + `TBAA
  %psole = icmp eq i64 %pcur, 1
  br i1 %psole, label %last, label %pmore
pmore:
  %pimm = icmp eq i64 %pcur, 0
  br i1 %pimm, label %keep, label %psub
psub:
  %pnew = sub i64 %pcur, 1
  store i64 %pnew, ptr %rc, ` + pAl8 + `TBAA
  ret i1 false
at:
  TALLY3
  %cur = load atomic i64, ptr %rc acquire, ` + pAl8 + `TBAA
  %sole = icmp eq i64 %cur, 1
  br i1 %sole, label %last, label %more
more:
  %imm = icmp eq i64 %cur, 0
  br i1 %imm, label %keep, label %shared
shared:
  %old = atomicrmw sub ptr %rc, i64 1 acq_relTBAA
  %was = icmp eq i64 %old, 1
  ret i1 %was
last:
  ret i1 true
keep:
  ret i1 false
}

` + storeCountLoad("unique", "", "acquire", "%u = icmp eq i64 %cur, 1") + `

` + storeCountLoad("pair", "", "acquire", "%u = icmp eq i64 %cur, 2") + `

` + storeCountLoad("count_is", ", i64 %n", "acquire", "%u = icmp eq i64 %cur, %n") + `

` + storeCountLoad("immortal", "", "monotonic", "%u = icmp eq i64 %cur, 0") + `

define internal i64 @brava_store_descriptor(ptr %v) alwaysinline {
entry:
  %dp = getelementptr ` + pInb + ` i8, ptr %v, i64 -16
  %dw = load i64, ptr %dp, ` + pAl8 + `TBAA
  %d = and i64 %dw, 72057594037927935
  ret i64 %d
}`

// MultitaskSymbol is the link word that selects the count accesses
// (rule A1): 0 when the program can share no value with another thread,
// anything else when it can. Every unit declares it external; the driver's
// link module defines it (cmd/bravac/multitask.go). The runtime reads it
// as `brava.link_word "brava_multitask"` (Runtime/store_count.brava).
const MultitaskSymbol = "@brava_multitask"

// multitaskLoad reads the link word into %plain: true when the counts are
// task-local.
var multitaskLoad = `%mt = load i64, ptr ` + MultitaskSymbol + `, ` + pAl8 + `
  %plain = icmp eq i64 %mt, 0`

// storeCountLoad is a Store primitive that reads the count once into %cur
// (plain when the counts are task-local, atomic with the given ordering
// otherwise) and returns the i1 %u that test computes from it.
func storeCountLoad(name, params, order, test string) string {
	return `define internal i1 @brava_store_` + name + `(ptr %v` + params + `) alwaysinline {
entry:
  %rc = getelementptr ` + pInb + ` i8, ptr %v, i64 -8
  MULTITASK
  br i1 %plain, label %pl, label %at
pl:
  %pcur = load i64, ptr %rc, ` + pAl8 + `TBAA
  br label %join
at:
  %acur = load atomic i64, ptr %rc ` + order + `, ` + pAl8 + `TBAA
  br label %join
join:
  %cur = phi i64 [ %pcur, %pl ], [ %acur, %at ]
  ` + test + `
  ret i1 %u
}`
}

// ensureStoreHelpers adds the Store's count primitives to the module once,
// with the declaration of the link word they read.
func (l *lowerer) ensureStoreHelpers() {
	if l.storeHelpers {
		return
	}
	l.storeHelpers = true
	check := ""
	if l.debugHeap {
		l.ensureExtern("@brava_rt_store_check")
		l.ensureExtern("@brava_rt_store_tally")
		check = "call void @brava_rt_store_check(ptr %v)"
	}
	l.declareMultitask()
	l.b.Mod.AddGlobal(storeHelpers(check, l.tbaaAttach(ir.TbaaHeader)))
}

// declareMultitask declares the link word MultitaskSymbol once per module
// (shared with a runtime binding of it, brava.link_word).
func (l *lowerer) declareMultitask() {
	if l.declaredExterns[MultitaskSymbol] {
		return
	}
	l.declaredExterns[MultitaskSymbol] = true
	l.b.Mod.AddGlobal(MultitaskSymbol + " = external global i64, align 8")
}

// storeHelpers is storeHelperText with its CHECK line, its read of the
// link word and its count accesses' TBAA attachment (", !tbaa …" or "").
func storeHelpers(check, tbaa string) string {
	args := []string{"CHECK", check, "MULTITASK", multitaskLoad, "TBAA", tbaa}
	for i := 0; i < 4; i++ {
		tally := ""
		if check != "" {
			// a --debug-heap unit counts every count update by kind (the debug heap's exit report)
			tally = fmt.Sprintf("call void @brava_rt_store_tally(i64 %d)", i)
		}
		args = append(args, fmt.Sprintf("TALLY%d", i), tally)
	}
	return strings.NewReplacer(args...).Replace(storeHelperText)
}

// storeDescType is the LLVM type of a descriptor record
// (Runtime/store_kinds.brava): kind, size, name, drop_children, and the
// debug heap's live count, list link and acquired count, and the flag for
// immediate release of channel ends.
const storeDescType = "{ i64, i64, ptr, ptr, i64, ptr, i64, i64 }"

// storeDescriptor returns the descriptor record of the values of LLVM
// struct type typeName (D-RC-2, phase P2): its Store kind, its size, the
// type's name for the debug heap's exit report, and children, the
// function that releases the references a value holds ("" when it holds
// none, or when the layout is shared by instances that differ in what
// they hold). One record per type and unit (internal; the debug heap
// merges records by name).
func (l *lowerer) storeDescriptor(typeName string, kind int, name string, eager bool, children func() string) string {
	if d, ok := l.storeDescs[typeName]; ok {
		return d
	}
	if l.storeDescs == nil {
		l.storeDescs = map[string]string{}
	}
	d := fmt.Sprintf("@brava_desc.%d", len(l.storeDescs)+1)
	l.storeDescs[typeName] = d
	fn := "null"
	if children != nil {
		if c := children(); c != "" {
			fn = c
		}
	}
	_, _ = l.internString(name)
	idx := l.stringIdx[name]
	if l.staticStrs == nil {
		l.staticStrs = make(map[int]bool)
	}
	l.staticStrs[idx] = true
	eagerWord := 0
	if eager {
		eagerWord = 1
	}
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = internal global %s { i64 %d, i64 ptrtoint (ptr getelementptr (%%%s, ptr null, i32 1) to i64), ptr %s, ptr %s, i64 0, ptr null, i64 0, i64 %d }, align 8",
		d, storeDescType, kind, typeName, staticStringRef(itoa(idx)), fn, eagerWord))
	return d
}

// emitAcquire assigns to reg fresh Store storage of size bytes (a
// register or constant) described by the record desc: count 1.
func (l *lowerer) emitAcquire(reg, desc, size string) {
	l.emitRTCallAssign(reg, "ptr @brava_rt_acquire(i64 ptrtoint (ptr %s to i64), i64 %s)", desc, size)
}

// emitAcquireAligned is emitAcquire for storage whose layout asks for an
// alignment of align bytes (value-representation design 3.2, plan step 6):
// up to 16, every block's (the plain acquire, no cost); above, the Store's
// acquire_aligned, which honours alignments up to the target's line L. The
// testing knob Options.TestCellAlign raises it. An alignment that is not a
// power of two, or above L, is a layout defect.
func (l *lowerer) emitAcquireAligned(reg, desc, size string, align int) {
	align = max(align, l.testCellAlign)
	if align <= storeHeaderAlign {
		l.emitAcquire(reg, desc, size)
		return
	}
	if align&(align-1) != 0 || align > cellTarget.LineBytes {
		panic(fmt.Sprintf("lower: a cell aligned on %d bytes: not a power of two up to the line, %d (value-representation design 3.2)", align, cellTarget.LineBytes))
	}
	l.emitRTCallAssign(reg, "ptr @brava_rt_acquire_aligned(i64 ptrtoint (ptr %s to i64), i64 %s, i64 %d)", desc, size, align)
}

// storeHeaderAlign is the alignment every Store block's value has: the
// platform's 16 bytes, which the 16-byte header keeps (D-RC-1).
const storeHeaderAlign = 16

// descriptorName is the name the debug heap's exit report gives the values
// of the class, group or union ti (docs/debug_heap.md, `#@alloc-count`). An
// instance of a generic one (`PriorityQueue(Score)`) has a TypeInfo without
// a Symbol, so DisplayName answers the kind word ("class"); it is named by
// its generic alone (`PriorityQueue`), and the records of one generic's
// instances merge by name.
func (l *lowerer) descriptorName(ti *check.TypeInfo) string {
	name := check.DisplayName(l.cr, ti)
	if name == "class" || name == "group" || name == "union" {
		if bn, ok := l.declaredGenericBase(ti); ok {
			return bn
		}
	}
	return name
}

// objectDescriptor is storeDescriptor for the class or group layout gl:
// its children are the release walk of its fields.
func (l *lowerer) objectDescriptor(gl groupLayout) string {
	ti := l.layoutOwner[gl.typeName]
	name := gl.typeName
	if ti != nil {
		name = l.descriptorName(ti)
	}
	return l.storeDescriptor(gl.typeName, storeKindObject, name, l.holdsChanEnd(ti), func() string {
		// (a Releasable class is not counted, but its storage is given
		// back by its header once it is released, brava_rt_store_release
		// (#1135): its counted fields, a String since P8, with it)
		if ti == nil || hasTypeParam(ti) || (!l.isHolder(ti) && !(ti.Kind == check.TkClass && len(ti.Params) == 0 && l.implementsReleasable(ti))) {
			return ""
		}
		holds := false
		for _, f := range ti.Fields {
			ft := l.instFieldType(ti, f.Type)
			if l.taskScopeType(ft) {
				continue
			}
			if l.holdsEnds(ft, 0) || (ft != nil && ft.Kind == check.TkClass && len(ft.Params) == 0 && l.implementsReleasable(ft)) {
				holds = true
			}
		}
		if !holds {
			return ""
		}
		return l.heldWalkFnF("release", ti, true)
	})
}

// variantDescriptor is storeDescriptor for the variant layout vl. A
// variant of a non-generic counted union releases the references its own
// payload holds; the layout of a generic union (and of Result) is shared
// by its instances, whose payloads differ, so its record names no
// children (P3 gives slots their own descriptors, D-RC-2).
func (l *lowerer) variantDescriptor(vl variantLayout) string {
	return l.storeDescriptor(vl.typeName, storeKindVariant, vl.unionName, false, func() string {
		// (a Result instance's layout is its own, inst_layout.go: its
		// payload's type is known)
		if !vl.counted || vl.generic || len(vl.fieldTypeInfos) != len(vl.fieldTypes) {
			return ""
		}
		for _, fti := range vl.fieldTypeInfos {
			if fti == nil || hasTypeParam(fti) {
				return ""
			}
		}
		return l.variantChildrenFn(vl)
	})
}

// storeCollDescType is the LLVM type of a collection's descriptor record
// (Runtime/store_kinds.brava): the common descriptor words through the
// acquired count, then the slot step (1 for a List or Set, 2 for a Map's key and value), per part (the
// element or key, then the value) the functions that take and give back a
// slot's reference (null for a raw slot), and for a Map the records of its
// keys' Set(K) and its values' List(V) (null otherwise), which the
// runtime's keys and values results carry; last, 1 when a slot can hold a
// channel end (holdsChanEnd): the release queue then releases the
// collection whole at its last drop (Runtime/release.brava, R-13-CLIFE); and
// the slot tag of the List (check.SlotTag; 0 for a Set, a Map), which a seq
// made from the record takes as the width of its slots (finding #1540).
const storeCollDescType = "{ i64, i64, ptr, ptr, i64, ptr, i64, i64, ptr, ptr, ptr, ptr, ptr, ptr, i64, i64, i64, ptr }"

// seqHeaderBytes is the size of a seq's own header { length, capacity,
// data } (Runtime/sequences.brava SEQ_HEADER).
const seqHeaderBytes = 24

// collDescriptor returns the descriptor record of the List, Set or Map
// type ti (D-RC-2, phase P3): its name for the debug heap's exit report and
// its slot kinds; "" when ti is not a concrete collection type, whose seqs
// carry the plain kind STORE_COLLECTION, which the debug heap rejects.
func (l *lowerer) collDescriptor(ti *check.TypeInfo) string {
	ti = check.AsList(ti) // a String's record is List(CodePoint)'s
	if ti == nil || !isCollKind(ti.Kind) || hasTypeParam(ti) {
		return ""
	}
	parts := []*check.TypeInfo{setElemType(ti)}
	if ti.Kind == check.TkCollection {
		parts = []*check.TypeInfo{mapKey(ti), mapVal(ti)}
	}
	return l.collDescriptorOf(ti.Kind, parts...)
}

// collDescriptorOf is collDescriptor for the collection of kind kind
// (TkSequence, TkSet, TkCollection) whose parts (the element; a Map's key
// and value) are parts.
func (l *lowerer) collDescriptorOf(kind check.TypeKind, parts ...*check.TypeInfo) string {
	for _, p := range parts {
		if p == nil || p.Kind == check.TkBad || p.Kind == check.TkTypeParam || hasTypeParam(p) {
			return ""
		}
	}
	// The structural name: a collection type's symbol may be a binding
	// that shares its TypeInfo, never the type's own name.
	// The key also names each part's slot kind (raw, a counted box, a
	// holder's walk): a type argument rebound by an instance can display
	// like another type, and two records may share only what their slots
	// own.
	var ps, keys []string
	for _, p := range parts {
		n := check.DisplayName(l.cr, p)
		if in, ok := l.instTypeNames[p]; ok && in != "" {
			n = in
		}
		ps = append(ps, n)
		keys = append(keys, l.heldKeyOpt(p))
	}
	kn := map[check.TypeKind]string{check.TkSequence: "List", check.TkSet: "Set", check.TkCollection: "Map"}[kind]
	name := kn + "(" + strings.Join(ps, ", ") + ")"
	tag := 0
	if kind == check.TkSequence && len(parts) == 1 {
		tag = slotTagOf(parts[0])
	}
	// A Map's key order word (+128): the key kind + 1 its ordered kernels
	// search and merge by (Runtime/collections.brava), 0 for a key type
	// they do not serve (mapOrderWord).
	okind, olt := 0, "null"
	if kind == check.TkCollection && len(parts) == 2 {
		var clo string
		okind, clo = l.mapOrderWord(parts[0])
		if clo != "" {
			olt = clo // +136: the key type's `<` as a function value
		}
	}
	key := "coll:" + name + "|" + strings.Join(keys, ",") + "|t" + itoa(tag) + "|o" + itoa(okind)
	if d, ok := l.storeDescs[key]; ok {
		return d
	}
	if l.storeDescs == nil {
		l.storeDescs = map[string]string{}
	}
	d := fmt.Sprintf("@brava_desc.%d", len(l.storeDescs)+1)
	l.storeDescs[key] = d
	if l.descTags == nil {
		l.descTags = map[string]int{}
	}
	l.descTags[d] = tag
	fns := []string{"null", "null", "null", "null"}
	for k, p := range parts {
		if l.slotOwns(p) {
			fns[2*k], fns[2*k+1] = l.partFn("retain", p), l.partFn("release", p)
		}
	}
	kK, kV := "null", "null"
	if kind == check.TkCollection && len(parts) == 2 {
		kK = l.collDescriptorOf(check.TkSet, parts[0])
		kV = l.collDescriptorOf(check.TkSequence, parts[1])
	}
	_, _ = l.internString(name)
	idx := l.stringIdx[name]
	if l.staticStrs == nil {
		l.staticStrs = make(map[int]bool)
	}
	l.staticStrs[idx] = true
	eager := 0
	for _, p := range parts {
		if l.holdsChanEnd(p) {
			eager = 1
		}
	}
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = internal global %s { i64 %d, i64 %d, ptr %s, ptr null, i64 0, ptr null, i64 0, i64 %d, ptr %s, ptr %s, ptr %s, ptr %s, ptr %s, ptr %s, i64 %d, i64 %d, i64 %d, ptr %s }, align 8",
		d, storeCollDescType, storeKindCollection, seqHeaderBytes, staticStringRef(itoa(idx)), len(parts),
		fns[0], fns[1], fns[2], fns[3], kK, kV, eager, tag, okind, olt))
	return d
}

// packStreamDescriptor is the record of the stream of a `yield a, b`
// function whose yielded values have types parts (R-11-YIELD-2): a List
// whose element is a pack, the raw seq lowerYield builds, holding one slot
// per value. The pack is the stream's own, counted in its header; its last
// drop gives back the reference each slot of an owning kind holds
// (slotOwns, moved in when the pack was built) and frees it. "" when no
// part owns anything (the stream's slots are then raw words) or a part is
// not concrete (an erased generic body).
func (l *lowerer) packStreamDescriptor(parts []*check.TypeInfo) string {
	var ps, keys []string
	for _, p := range parts {
		if p == nil || p.Kind == check.TkBad || mentionsTypeParam(p) {
			return ""
		}
		n := check.DisplayName(l.cr, p)
		if in, ok := l.instTypeNames[p]; ok && in != "" {
			n = in
		}
		ps = append(ps, n)
		keys = append(keys, l.heldKeyOpt(p))
	}
	// (each slot owns its pack, a heap seq, whatever the pack's parts
	// own: a stream of packs of scalars is described too, so its drop
	// frees its packs)
	name := "List(Pack(" + strings.Join(ps, ", ") + "))"
	key := "pack:" + name + "|" + strings.Join(keys, ",")
	if d, ok := l.storeDescs[key]; ok {
		return d
	}
	if l.storeDescs == nil {
		l.storeDescs = map[string]string{}
	}
	d := fmt.Sprintf("@brava_desc.%d", len(l.storeDescs)+1)
	l.storeDescs[key] = d
	l.ensureStoreHelpers()
	l.ensureExtern("@brava_rt_seq_free")
	n := len(l.storeDescs)
	retain := fmt.Sprintf("@brava_pack_retain.%d", n)
	release := fmt.Sprintf("@brava_pack_release.%d", n)
	l.b.Mod.AddGlobal(fmt.Sprintf("define internal void %s(ptr %%v) {\nentry:\n  call void @brava_store_dup(ptr %%v)\n  ret void\n}", retain))
	var body []string
	body = append(body, "entry:", "  %last = call i1 @brava_store_drop(ptr %v)", "  br i1 %last, label %free, label %done", "free:")
	for i, p := range parts {
		if !l.slotOwns(p) {
			continue
		}
		// (slot i of a pack of len(parts) slots: in range, read with no
		// check, so the walk raises nothing: a descriptor's part, called
		// plainly through brava.call_part)
		body = append(body, l.seqSlotText(fmt.Sprintf("%%w%d", i), "%v", fmt.Sprint(i))...)
		body = append(body, fmt.Sprintf("  %%p%d = inttoptr i64 %%w%d to ptr", i, i),
			fmt.Sprintf("  call void %s(ptr %%p%d)", l.partFn("release", p), i))
	}
	body = append(body, "  call void @brava_rt_seq_free(ptr %v)", "  br label %done", "done:", "  ret void")
	l.b.Mod.AddGlobal(fmt.Sprintf("define internal void %s(ptr %%v) {\n%s\n}", release, strings.Join(body, "\n")))
	_, _ = l.internString(name)
	idx := l.stringIdx[name]
	if l.staticStrs == nil {
		l.staticStrs = make(map[int]bool)
	}
	l.staticStrs[idx] = true
	eager := 0
	for _, p := range parts {
		if l.holdsChanEnd(p) {
			eager = 1
		}
	}
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = internal global %s { i64 %d, i64 %d, ptr %s, ptr null, i64 0, ptr null, i64 0, i64 1, ptr %s, ptr %s, ptr null, ptr null, ptr null, ptr null, i64 %d, i64 0, i64 0, ptr null }, align 8",
		d, storeCollDescType, storeKindCollection, seqHeaderBytes, staticStringRef(itoa(idx)), retain, release, eager))
	return d
}

// emitSeqNew assigns to reg a fresh empty List, Set or Map of type ti,
// described by its descriptor record (collDescriptor). A type with no
// record (not concrete) gets the plain collection kind, which the debug
// heap reports as `collection-without-descriptor` (the loud-fail net of
// phase P3); the production runtime treats its slots as raw.
func (l *lowerer) emitSeqNew(reg string, ti *check.TypeInfo) {
	ti = check.AsList(ti)
	if ti != nil && isCollKind(ti.Kind) && hasTypeParam(ti) && l.instSubst == nil {
		// An erased generic body (a package's generic function lowered
		// once, its T a word): it stores and drops its slots as raw
		// words, and says so.
		l.emitSeqNewRaw(reg)
		return
	}
	l.emitSeqNewDesc(reg, l.collDescriptor(ti))
}

// emitSeqNewDesc assigns to reg a fresh empty seq described by the record
// d (collDescriptor), or by the plain collection kind when d is "".
func (l *lowerer) emitSeqNewDesc(reg, d string) {
	if l.seqCap > 0 {
		// a literal of seqCap elements: the seq and its buffer in one
		// call (seq_new_cap), which raises before anything is allocated
		desc := fmt.Sprint(storeKindCollection)
		if d != "" {
			desc = "ptrtoint (ptr " + d + " to i64)"
		}
		if tag, ok := l.descTags[d]; ok && d != "" {
			l.emitRTCallAssign(reg, "ptr @brava_rt_seq_new_cap_tag(i64 %s, i64 %d, i64 %d)", desc, l.seqCap, tag)
		} else {
			l.emitRTCallAssign(reg, "ptr @brava_rt_seq_new_cap(i64 %s, i64 %d)", desc, l.seqCap)
		}
		l.seqCap, l.seqCapUsed = 0, true
		return
	}
	if d != "" {
		if tag, ok := l.descTags[d]; ok {
			l.emitRTCallAssign(reg, "ptr @brava_rt_seq_new_tagged(i64 ptrtoint (ptr %s to i64), i64 %d)", d, tag)
		} else {
			l.emitRTCallAssign(reg, "ptr @brava_rt_seq_new_desc(i64 ptrtoint (ptr %s to i64))", d)
		}
		return
	}
	l.emitRTCallAssign(reg, "ptr @brava_rt_seq_new_desc(i64 %d)", storeKindCollection)
}

// emitSeqNewRaw assigns to reg a fresh empty seq of raw slots (the kind
// STORE_RAW_SEQ): code points, bytes, a multi-value pack, a sort's key
// scratch — slots that own nothing.
func (l *lowerer) emitSeqNewRaw(reg string) {
	if l.seqCap > 0 {
		l.emitRTCallAssign(reg, "ptr @brava_rt_seq_new_cap(i64 %d, i64 %d)", storeKindRawSeq, l.seqCap)
		l.seqCap, l.seqCapUsed = 0, true
		return
	}
	l.emitRTCallAssign(reg, "ptr @brava_rt_seq_new_raw()")
}

// emitSeqNewRawTag is emitSeqNewRaw for a seq whose slots are of the width
// of the tag: the code points of a String, the Bytes of a List(Byte), the
// elements of a List of a narrow type (finding #1540).
func (l *lowerer) emitSeqNewRawTag(reg string, tag int) {
	if tag == check.SlotTagWord {
		l.emitSeqNewRaw(reg)
		return
	}
	if l.seqCap > 0 {
		l.emitRTCallAssign(reg, "ptr @brava_rt_seq_new_cap_tag(i64 %d, i64 %d, i64 %d)", storeKindRawSeq, l.seqCap, tag)
		l.seqCap, l.seqCapUsed = 0, true
		return
	}
	l.emitRTCallAssign(reg, "ptr @brava_rt_seq_new_raw_tag(i64 %d)", tag)
}

// emitSeqNewRawFor is emitSeqNewRaw for a seq of the List type ti (a String
// among them): raw slots, of the width ti's element gives.
func (l *lowerer) emitSeqNewRawFor(reg string, ti *check.TypeInfo) {
	l.emitSeqNewRawTag(reg, listSlotTag(ti))
}

// slotOwns reports whether a collection slot that holds a value of type
// ti owns a reference (phase P3, D-RC-2): a holder (holdsEnds), or the
// heap box of a 128-bit value (isBoxedElem, finding #793 bullet 1), which
// the slot's holders share and count like any value. The
// -rc-free=counted build keeps the boxes for the program's life (P3's
// revert switch).
func (l *lowerer) slotOwns(ti *check.TypeInfo) bool {
	return l.holdsEnds(ti, 0) || (!l.keepWideBoxes && (isBoxedElem(ti) || isOptElem(ti)))
}

// partFn returns the function `void (ptr)` that takes (op "retain") or
// gives back (op "release") the reference one collection slot of type ti
// holds (slotOwns): a holder's walk, a channel end's count, or a box's
// Store count, freed at its last drop.
func (l *lowerer) partFn(op string, ti *check.TypeInfo) string {
	if side := l.chanEndSide(ti); side >= 0 {
		name := fmt.Sprintf("@brava_part_%s_end%d", op, side)
		if !l.partFns[name] {
			l.notePartFn(name)
			fnm := "@brava_rt_chan_" + op
			l.ensureExtern(fnm)
			l.b.Mod.AddGlobal(fmt.Sprintf("define internal void %s(ptr %%v) {\nentry:\n  call void %s(ptr %%v, i64 %d)\n  ret void\n}", name, fnm, side))
		}
		return name
	}
	if l.taskHandle(ti) {
		// a Task(T) token: a counted reference to its task's record
		// (phase P9): task_retain / task_release (Runtime/tasks.brava)
		name := "@brava_part_" + op + "_task"
		if !l.partFns[name] {
			l.notePartFn(name)
			fnm := "@brava_rt_task_" + op
			l.ensureExtern(fnm)
			l.b.Mod.AddGlobal(fmt.Sprintf("define internal void %s(ptr %%v) {\nentry:\n  call void %s(ptr %%v)\n  ret void\n}", name, fnm))
		}
		return name
	}
	if !l.holdsEnds(ti, 0) && (isBoxedElem(ti) || isOptElem(ti)) {
		return l.boxPartFn(op)
	}
	return l.heldWalkFn(op, ti)
}

// boxPartFn returns the function `void (ptr)` that takes (op "retain") or
// gives back (op "release") a reference to a Wide box (STORE_WIDE): a
// 128-bit or inline-optional value kept behind a pointer-sized slot; the
// last drop frees it.
func (l *lowerer) boxPartFn(op string) string {
	name := "@brava_part_" + op + "_box"
	if !l.partFns[name] {
		l.notePartFn(name)
		l.ensureStoreHelpers()
		if op == "retain" {
			l.b.Mod.AddGlobal("define internal void @brava_part_retain_box(ptr %v) {\nentry:\n  call void @brava_store_dup(ptr %v)\n  ret void\n}")
		} else {
			l.ensureExtern("@brava_rt_free")
			l.b.Mod.AddGlobal("define internal void @brava_part_release_box(ptr %v) {\nentry:\n  %last = call i1 @brava_store_drop(ptr %v)\n  br i1 %last, label %free, label %done\nfree:\n  call void @brava_rt_free(ptr %v)\n  br label %done\ndone:\n  ret void\n}")
		}
	}
	return name
}

// boxedField reports whether field idx of layout gl, of (instance) type
// fti, holds a Wide box: its slot is a pointer (an erased generic field of
// type T) and its value is wider than one (coerce boxes it when the field
// is written, finding #526). The -rc-free=counted build keeps the boxes.
func (l *lowerer) boxedField(gl groupLayout, idx int, fti *check.TypeInfo) bool {
	if l.keepWideBoxes || fti == nil || idx >= len(gl.fieldTypes) || gl.fieldTypes[idx] != "ptr" || hasTypeParam(fti) {
		return false
	}
	return isBoxedWide(ir.LLVMType(fti))
}

func (l *lowerer) notePartFn(name string) {
	if l.partFns == nil {
		l.partFns = map[string]bool{}
	}
	l.partFns[name] = true
}

// literalCollType is the collection type a List, Set or Map literal x
// builds: its own type when that names its parts, else the type of the
// slot the checker saw it bound to (check.CheckResult.LiteralColls), an
// instance's when x is lowered for a generic instance.
func (l *lowerer) literalCollType(x *parse.CallExpr) *check.TypeInfo {
	ti := l.cr.TypeOf[x]
	if l.instSubst != nil && ti != nil && hasTypeParam(ti) {
		ti = l.substInstance(ti, l.instSubst, 0)
	}
	if t := l.cr.LiteralColls[x]; t != nil && !mentionsTypeParam(t) && isOptElem(collPartType(t)) {
		// The slot's optional elements (finding #1005): the literal's own
		// type reads them as the plain values.
		return t
	}
	if l.collDescriptor(ti) != "" {
		return ti
	}
	if t := l.cr.LiteralColls[x]; t != nil {
		if l.instSubst != nil {
			t = l.substInstance(t, l.instSubst, 0)
		}
		if !mentionsTypeParam(t) {
			return t
		}
		// The slot is a generic callee's parameter (`union(ms,
		// List(Money(9.99)))`, its `List(T)`): the literal's own
		// elements say what it holds (emitLiteralSeqNew).
	}
	return ti
}

// collPartType is the element of a List or Set, the value of a Map.
func collPartType(t *check.TypeInfo) *check.TypeInfo {
	if t != nil && t.Kind == check.TkCollection {
		return collValueType(t)
	}
	return setElemType(t)
}

// mentionsTypeParam reports a type parameter, or a type with one among
// its arguments.
func mentionsTypeParam(ti *check.TypeInfo) bool {
	return ti != nil && (ti.Kind == check.TkTypeParam || hasTypeParam(ti))
}

// emitLiteralSeqNew assigns to reg the new collection of kind kind the
// literal x builds, described by its type (literalCollType); a List or
// Set literal whose slot the checker did not see is described by its
// first element's type; one typed by the Collections class itself (the
// package's own generic bodies, `List()` naming its class) holds raw
// words, as an erased generic body does.
func (l *lowerer) emitLiteralSeqNew(reg string, x *parse.CallExpr, kind check.TypeKind) {
	ti := l.literalCollType(x)
	if ti != nil && isCollKind(ti.Kind) {
		if d := l.collDescriptor(ti); d != "" || mentionsTypeParam(ti) {
			l.emitSeqNew(reg, ti)
			return
		}
	}
	if kind != check.TkCollection && len(x.Args) == 0 && (ti == nil || !mentionsTypeParam(ti)) {
		// An empty literal no slot receives (a comparison's operand): no
		// slot is ever stored into it.
		l.emitSeqNewRaw(reg)
		return
	}
	if kind != check.TkCollection && len(x.Args) > 0 {
		at := l.litElemType(x.Args[0].Value)
		if l.instSubst != nil && mentionsTypeParam(at) {
			at = l.substInstance(at, l.instSubst, 0)
		}
		if mentionsTypeParam(at) && l.instSubst == nil {
			l.emitSeqNewRaw(reg)
			return
		}
		if d := l.collDescriptorOf(kind, at); d != "" {
			l.emitSeqNewDesc(reg, d)
			return
		}
	}
	if kind == check.TkCollection && len(x.Args) > 0 {
		// A Map literal the checker left untyped: its keys are names
		// (Strings) or the key expressions' type, its values the first
		// value's.
		a := x.Args[0]
		kt := check.BuiltinTypes()["String"]
		if a.KeyExpr != nil {
			kt = l.exprTypeInfo(a.KeyExpr)
		} else if a.KeyText && !a.KeyString {
			// a numeric key (`Map(3 = 1)`): an integer word, owning
			// nothing; never a String slot (whose drop, since P8, frees)
			kt = &check.TypeInfo{Kind: check.TkIntegral}
		}
		vt := l.exprTypeInfo(a.Value)
		if mentionsTypeParam(kt) || mentionsTypeParam(vt) {
			if l.instSubst == nil {
				l.emitSeqNewRaw(reg)
				return
			}
			kt, vt = l.substInstance(kt, l.instSubst, 0), l.substInstance(vt, l.instSubst, 0)
		}
		if d := l.collDescriptorOf(kind, kt, vt); d != "" {
			l.emitSeqNewDesc(reg, d)
			return
		}
	}
	if ti != nil && ti.Kind == check.TkClass && l.instSubst == nil {
		l.emitSeqNewRaw(reg)
		return
	}
	l.emitSeqNew(reg, ti)
}

// emitLiteralSeqNewTyped is emitLiteralSeqNew for a literal whose
// instruction already carries its type, typed (the OIR emitter's
// destination-typed result). A literal the checker typed by the bare
// Collections class (`List()` in a generic body of the package itself, bound
// to a `List(List(T))` slot) names no parts, so literalCollType finds none;
// in a generic instance whose typed result is concrete the new seq takes
// that type's descriptor, so its slots are released with it (finding #1731).
// In an erased body (typed still mentions a type parameter) the literal holds
// raw words, as emitLiteralSeqNew has it.
func (l *lowerer) emitLiteralSeqNewTyped(reg string, x *parse.CallExpr, kind check.TypeKind, typed *check.TypeInfo) {
	if typed != nil && isCollKind(typed.Kind) && !mentionsTypeParam(typed) {
		if lt := l.literalCollType(x); lt == nil || !isCollKind(lt.Kind) {
			if l.collDescriptor(typed) != "" {
				l.emitSeqNew(reg, typed)
				return
			}
		}
	}
	l.emitLiteralSeqNew(reg, x, kind)
}

// yieldsTuples reports a yield function that yields several values at once
// (`yield a, b`, R-11-YIELD-2): its stream holds packs.
func yieldsTuples(fd *parse.FunctionDecl) bool {
	return fd.Yields && len(fd.Returns) > 1
}

// litElemType is the type of the literal element e: its own, or for a
// subscript read the element type of the collection read.
func (l *lowerer) litElemType(e parse.Expr) *check.TypeInfo {
	t := l.exprTypeInfo(e)
	if t != nil && t.Kind != check.TkBad {
		return t
	}
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym := l.cr.Refs[id]; sym != nil && sym.Type != nil && sym.Type.Kind != check.TkBad {
			return sym.Type
		}
		// A query step's element (`it`, a `.from` binder).
		if ctx, ok := l.currentDSL(); ok && ctx.elemType != nil {
			return ctx.elemType
		}
	}
	if ix, ok := e.(*parse.IndexExpr); ok && ix.Via == "" {
		at := l.exprTypeInfo(ix.Array)
		if at != nil && at.Kind == check.TkCollection {
			return mapVal(at)
		}
		if at != nil && (at.Kind == check.TkSequence || at.Kind == check.TkSet) {
			return setElemType(at)
		}
	}
	return t
}

// probing lowers, by op, a collection operation that only probes with its
// element or key argument (contains, get, index_of, remove by value or
// key, a Map subscript read): it stores none of the 128-bit boxes its own
// encoding of the argument makes (coerce), so they are freed after it
// (phase P3; they used to stay live for the program). Boxes made before,
// while the arguments were lowered, are the arguments' own.
func (l *lowerer) probing(op func() (value, bool)) (value, bool) {
	mark := len(l.b.Boxes)
	blk := l.b.Block
	v, ok := op()
	boxes := l.b.Boxes[mark:]
	l.b.Boxes = l.b.Boxes[:mark]
	if !ok || len(boxes) == 0 {
		return v, ok
	}
	for _, bx := range boxes {
		// A box made in the operation's first block, or in its last one,
		// dominates its end; one made in another arm is left (a bounded
		// leak, never a stale free).
		if (bx.Block != blk && bx.Block != l.b.Block) || bx.Reg == v.reg {
			continue
		}
		l.ensureExtern("@brava_rt_free")
		l.b.Emit("call void @brava_rt_free(ptr %s)", bx.Reg)
	}
	return v, ok
}
