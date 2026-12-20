package lower

import (
	"fmt"
	"regexp"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// §13 channels, tasks and select, §16.4 callbacks, §16.8 C-export
// (finding #438).
//
// The §13 runtime is Runtime/sched.brava, channels.brava, tasks.brava (finding #586; Brava since R9, D-RC-19): green
// tasks on fibers, a deterministic round-robin scheduler, channel waits,
// kill delivery at waits and preemption points, join re-raising a task's
// panic, scope release, panic_to, and the Clock providers' waits. A
// channel is the runtime's heap object
//
//	{ ptr queue, i64 capacity, i64 senders, i64 receivers }
//
// whose queue is a runtime seq of i64 slots (the List representation:
// slotEncode / slotDecode); capacity 0 is unbounded. Both ends,
// Sender(T) and Receiver(T), are the channel's address; senders and
// receivers count the live references to each end (R-13-CLIFE-1): the
// runtime counts by task, and the lowerer reports each end that crosses
// to another task (channelEndTransfer). Operations that
// never wait (try_send, try_receive, a select's ready check) stay inline;
// those that wait call the runtime. A `select` picks uniformly at random
// among its ready branches (R-13-SELECT-1).
//
// A callback value (§16.4, finding #600) is the address of an entry of the
// image's table of callback entry points that the runtime hands out at
// construction (R-16-CB-18): the C function pointer a library
// receives. The entry passes the value's callback object to the
// declaration's trampoline as its `nest` parameter, so every value of a
// callback type has its own buffer. The object is a lock-guarded ring
// (Runtime/callbacks.brava): the trampoline may run on any thread, and
// every Brava-side operation on a callback goes through the runtime. The
// object's address is read from the image's table of callback records by
// the value's entry index (brava_rt_cb_obj, R-16-CB-18).

// isChannelTI reports a channel type: a callback, or one of the
// Concurrent package's channel ends, Sender(T) and Receiver(T).
func (l *lowerer) isChannelTI(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	if ti.Kind == check.TkChannel {
		return true
	}
	return l.chanEndSide(ti) >= 0
}

// chanEndSide is 0 for a Sender(T), 1 for a Receiver(T) (the runtime's
// end codes), else -1.
func (l *lowerer) chanEndSide(ti *check.TypeInfo) int {
	if ti == nil || ti.Kind != check.TkClass {
		return -1
	}
	name := ti.GenericName
	if name == "" {
		name = l.cr.InstanceBaseName(ti)
	}
	switch check.EndBaseName(name) {
	case "Sender":
		return 0
	case "Receiver":
		return 1
	}
	return -1
}

// chanEndNested reports a type that holds a channel end inside another
// value (a group or class field, a collection element, an optional).
func (l *lowerer) chanEndNested(ti *check.TypeInfo) bool {
	seen := map[*check.TypeInfo]bool{}
	var has func(t *check.TypeInfo) bool
	has = func(t *check.TypeInfo) bool {
		if t == nil || seen[t] {
			return false
		}
		seen[t] = true
		if l.chanEndSide(t) >= 0 {
			return true
		}
		for _, f := range t.Fields {
			if has(f.Type) {
				return true
			}
		}
		for _, c := range t.Cases {
			if has(c.Type) {
				return true
			}
		}
		if t.Kind == check.TkFunc {
			return false
		}
		for _, p := range t.Params {
			if has(p) {
				return true
			}
		}
		return has(t.Elem) || has(t.Key) || has(t.Value)
	}
	if l.chanEndSide(ti) >= 0 {
		for _, p := range ti.Params {
			if has(p) {
				return true
			}
		}
		return false
	}
	return has(ti)
}

// chanElemTI returns a channel type's element type, or nil.
func chanElemTI(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	if ti.Kind == check.TkChannel {
		return ti.Elem
	}
	if len(ti.Params) > 0 {
		return ti.Params[0]
	}
	return nil
}

// concreteTI reports a type the lowerer can give an LLVM representation.
func concreteTI(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind != check.TkBad && ti.Kind != check.TkTypeParam
}

// callNameAndPkg returns a call's function name and, for `Pkg.f(...)`,
// the qualifying package's name.
func (l *lowerer) callNameAndPkg(x *parse.CallExpr) (string, string) {
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		return f.Name.Name, ""
	case *parse.MemberExpr:
		if id, ok := f.Object.(*parse.IdentExpr); ok {
			if sym := l.cr.Refs[id]; sym != nil && (sym.Kind == check.SymPackage || sym.Kind == check.SymGateway) {
				return f.Member.Name, id.Name.Name
			}
		}
		return f.Member.Name, "?"
	}
	return "", "?"
}

// resolvedExternal reports whether the call resolves to a bodiless
// `is external` library function (Concurrent's / Task's runtime-bound
// surface), not a user function of the same name.
func (l *lowerer) resolvedExternal(x *parse.CallExpr) bool {
	sym := l.cr.Overload[x]
	if sym == nil {
		switch f := x.Func.(type) {
		case *parse.IdentExpr:
			sym = l.cr.Refs[f]
		case *parse.MemberExpr:
			if id, ok := f.Object.(*parse.IdentExpr); ok {
				if p := l.cr.Refs[id]; p != nil && p.Members != nil {
					sym = p.Members.Lookup(f.Member.Name)
				}
			}
		}
	}
	if sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	return ok && fd.IsExternal && fd.Body == nil
}

// lowerConcurrencyCall is the net at the old lowering of the channel
// operations, callback construction and the Task package: the OIR emits
// them (oir_task.go, oir_select.go, the emitter's channel operations),
// and the old lowering, with its ownership, is deleted (docs/implement/rc_migration_plan.md
// P11). A call of one of them reaching the old expression lowering is a
// compiler defect and fails loudly (#222 pattern); it reports false for
// any other call.
func (l *lowerer) lowerConcurrencyCall(x *parse.CallExpr) (value, bool) {
	what := ""
	if id, ok := x.Func.(*parse.IdentExpr); ok {
		if sym := l.cr.Refs[id]; sym != nil && sym.Kind == check.SymType && sym.Type != nil && sym.Type.Callback != nil {
			what = "a callback construction"
		}
	}
	if f, ok := x.Func.(*parse.MemberExpr); ok {
		if id, ok := f.Object.(*parse.IdentExpr); ok {
			if p := l.cr.Refs[id]; p != nil && p.Members != nil {
				if sym := p.Members.Lookup(f.Member.Name); sym != nil && sym.Kind == check.SymType && sym.Type != nil && sym.Type.Callback != nil {
					what = "a callback construction"
				}
			}
		}
	}
	name, pkg := l.callNameAndPkg(x)
	switch {
	case what != "":
	case pkg == "Task" && l.resolvedExternal(x):
		what = "Task." + name
	case pkg != "" && pkg != "Concurrent" && pkg != "Channel":
	case name == "channel" && l.resolvedExternal(x):
		what = "channel"
	case name == "respond" && len(x.Args) == 2 && l.cr.TypeOf[x.Args[0].Value] != nil && l.cr.TypeOf[x.Args[0].Value].Callback != nil:
		what = "respond"
	case (name == "send" || name == "try_send" || name == "receive" || name == "try_receive") &&
		len(x.Args) > 0 && l.isChannelTI(l.cr.TypeOf[x.Args[0].Value]) && l.resolvedExternal(x):
		what = name
	}
	if what != "" {
		panic("lower: the old lowering of " + what + " is deleted (docs/implement/rc_migration_plan.md P11): the OIR emits it")
	}
	return value{}, false
}

// elemLLVM is the LLVM type of a received element: the channel's
// element type, else the call's own type.
func (l *lowerer) elemLLVM(elem, callTI *check.TypeInfo) string {
	if concreteTI(elem) {
		return ir.LLVMType(elem)
	}
	if concreteTI(callTI) {
		return ir.LLVMType(callTI)
	}
	return "i64"
}

// chanNew allocates a channel of the given capacity (0 = unbounded).
// A channel of BoundedList elements stored inline has cells of 1 + C
// words (finding #855): each value is byte-copied into its cell.
func (l *lowerer) chanNew(capReg string, elem *check.TypeInfo) string {
	// The channel comes back as its send end (one reference, on the send
	// side; the receive end is taken by a dup, R-13-CLIFE-1); its queue is described by the List of its element, so
	// the values it buffers are owned by its slots and given back when the
	// last Receiver goes (R-13-CLIFE-7) or the record is freed (phase P9).
	// Cells byte-copied in place (finding #855) hold nothing counted.
	ch := l.b.FreshReg()
	if w := l.chanCellWidth(elem); w > 0 {
		l.emitRTCallAssign(ch, "ptr @brava_rt_chan_new(i64 %s, i64 %d, i64 %d)", capReg, w, storeKindRawSeq)
		return ch
	}
	desc := fmt.Sprintf("%d", storeKindRawSeq)
	if d := l.collDescriptorOf(check.TkSequence, elem); d != "" {
		desc = fmt.Sprintf("ptrtoint (ptr %s to i64)", d)
	}
	l.emitRTCallAssign(ch, "ptr @brava_rt_chan_new(i64 %s, i64 1, i64 %s)", capReg, desc)
	return ch
}

// chanCellWidth is the cell width of a channel of elem whose values are
// byte-copied (1 + C for an inline BoundedList(T, C)), else 0.
func (l *lowerer) chanCellWidth(elem *check.TypeInfo) int64 {
	if c := l.inlineCapOf(elem); c > 0 {
		return 1 + c
	}
	return 0
}

// chanSeqTemp is a fresh frame block a w-word receive copies into.
func (l *lowerer) chanSeqTemp(elem *check.TypeInfo) string {
	c := l.inlineCapOf(elem)
	return l.emitInlineHeader(l.lyAlloca(inlineBlockType(c)), c, listSlotTag(elem))
}

// chanSeqHeap is the value of a w-word receive outside an inline
// target: a heap copy of the frame block the cell was copied into.
func (l *lowerer) chanSeqHeap(blk string, elem *check.TypeInfo) value {
	l.ensureExtern("@brava_rt_seq_clone")
	c := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_seq_clone(ptr %s)", c, blk)
	return value{reg: c, ty: "ptr"}
}

// chanLen reads how many values a channel holds (a select's ready
// test). Every channel access goes through the runtime, which takes the
// runtime lock: tasks run on several OS threads (R-13-SCHED-1).
func (l *lowerer) chanLen(ch string) string {
	n := l.b.FreshReg()
	l.emitRTCallAssign(n, "i64 @brava_rt_chan_len(ptr %s)", ch)
	return n
}

// chanSend sends, waiting while a bounded channel is full (R-13-CHAN-2,
// R-13-CLIFE-2/3).
func (l *lowerer) chanSend(ch string, v value) {
	l.emitRTCall("void @brava_rt_chan_send(ptr %s, i64 %s)", ch, slotEncode(l.b, v))
}

func (l *lowerer) chanTrySend(ch string, v value) string {
	enc := slotEncode(l.b, v) // before r: registers number in order
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "i1 @brava_rt_chan_try_send(ptr %s, i64 %s)", ch, enc)
	return r
}

// chanTryTake removes the oldest element into a fresh slot; ok is false
// when the channel is empty (another task took the value first).
func (l *lowerer) chanTryTake(ch string) (ok, slot string) {
	slot = l.lyAlloca("i64")
	ok = l.b.FreshReg()
	l.emitRTCallAssign(ok, "i1 @brava_rt_chan_try_receive(ptr %s, ptr %s)", ch, slot)
	return ok, slot
}

// chanTryTakeElem is chanTryTake for a channel of elem: a w-word
// channel copies the cell into a frame block, and the slot then holds
// that block's address.
func (l *lowerer) chanTryTakeElem(ch string, elem *check.TypeInfo) (ok, slot string) {
	if l.chanCellWidth(elem) == 0 {
		return l.chanTryTake(ch)
	}
	blk := l.chanSeqTemp(elem)
	ok = l.b.FreshReg()
	l.emitRTCallAssign(ok, "i1 @brava_rt_chan_try_receive_seq(ptr %s, ptr %s)", ch, blk)
	slot = l.lyAlloca("i64")
	bi := l.b.FreshReg()
	l.b.Emit("%s = ptrtoint ptr %s to i64", bi, blk)
	l.b.Emit("store i64 %s, ptr %s", bi, slot)
	return ok, slot
}

// chanSlotValueElem decodes what chanTryTakeElem stored: a heap copy
// of the block for a w-word channel.
func (l *lowerer) chanSlotValueElem(slot, elemTy string, elem *check.TypeInfo) value {
	if l.chanCellWidth(elem) == 0 {
		return l.chanSlotValue(slot, elemTy)
	}
	raw := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: raw, Ty: "i64", Addr: slot})
	bp := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", bp, raw)
	return l.chanSeqHeap(bp, elem)
}

// chanSlotValue decodes the element chanTryTake stored.
func (l *lowerer) chanSlotValue(slot, elemTy string) value {
	raw := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: raw, Ty: "i64", Addr: slot})
	return slotDecode(l.b, raw, elemTy)
}

// chanReceive waits for a value (R-13-CHAN-2, R-13-CLIFE-4).
func (l *lowerer) chanReceive(ch, elemTy string) value {
	raw := l.b.FreshReg()
	l.emitRTCallAssign(raw, "i64 @brava_rt_chan_receive(ptr %s)", ch)
	return slotDecode(l.b, raw, elemTy)
}

// chanTryReceive returns `@T`: the oldest element, or NONE when empty.
func (l *lowerer) chanTryReceive(ch string, elem, callTI *check.TypeInfo) value {
	optTy := "ptr"
	if concreteTI(callTI) && callTI.Kind == check.TkRef && concreteTI(callTI.Elem) {
		optTy = ir.LLVMType(callTI)
		if !concreteTI(elem) {
			elem = callTI.Elem
		}
	} else if concreteTI(elem) {
		optTy = ir.LLVMType(check.OptionalOf(elem))
	}
	elemTy := l.elemLLVM(elem, nil)
	ok, slot := l.chanTryTakeElem(ch, elem)
	takeL := l.b.FreshLabel("try_receive")
	endL := l.b.FreshLabel("try_receive_end")
	from := l.b.Block.Label
	l.b.Emit("br i1 %s, label %%%s, label %%%s", ok, takeL, endL)
	l.b.StartBlock(takeL)
	v := l.chanSlotValueElem(slot, elemTy, elem)
	present := coerce(l.b, v, optTy)
	takeEnd := l.b.Block.Label
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
	absent := "null"
	if strings.HasPrefix(optTy, "{") {
		absent = "zeroinitializer" // the inline box with its flag clear
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = phi %s [ %s, %%%s ], [ %s, %%%s ]", r, optTy, absent, from, present, takeEnd)
	return value{reg: r, ty: optTy}
}

// tryReceiveRefFn is the module's helper `ptr (ptr ch)` that takes the
// oldest message of a channel of counted references, or returns null when
// the channel is empty: the message's reference is the result, owned by
// the caller (D-RC-12), the slot it travels through the helper's own.
// Emitted once per module.
func (l *lowerer) tryReceiveRefFn() string {
	const name = "@brava_try_receive_ref"
	if l.tryReceiveRefDone {
		return name
	}
	l.tryReceiveRefDone = true
	l.ensureExtern("@brava_rt_chan_try_receive")
	l.b.Mod.AddGlobal("define internal ptr " + name + "(ptr %ch) {\nentry:\n" +
		"  %slot = alloca i64, align 8\n  store i64 0, ptr %slot, " + pAl8 + "\n" +
		"  %ok = call i1 @brava_rt_chan_try_receive(ptr %ch, ptr %slot)\n" +
		"  %raw = load i64, ptr %slot, " + pAl8 + "\n  %p = inttoptr i64 %raw to ptr\n" +
		"  %r = select i1 %ok, ptr %p, ptr null\n  ret ptr %r\n}")
	return name
}

// --- Callbacks ----------------------------------------------------------

func callbackSym(cb *parse.CallbackDecl) string {
	return "@brava_cb_" + cb.Gateway + "_" + cb.Name.Name
}

// callbackTrampoline names a callback's trampoline, declaring it when
// another unit's gateway defines it.
func (l *lowerer) callbackTrampoline(cb *parse.CallbackDecl) string {
	if !l.localCallbacks[cb] && !l.declaredCallbacks[cb] {
		if l.declaredCallbacks == nil {
			l.declaredCallbacks = map[*parse.CallbackDecl]bool{}
		}
		l.declaredCallbacks[cb] = true
		l.addExtern("void " + callbackSym(cb) + "(...)")
	}
	return callbackSym(cb)
}

// callbackKindCode and callbackPolicyCode are the runtime's encodings.
func callbackKindCode(k parse.CallbackKind) int {
	switch k {
	case parse.CallbackPull:
		return 1
	case parse.CallbackRequestResponse:
		return 2
	}
	return 0
}

func callbackPolicyCode(p string) int {
	switch p {
	case "drop":
		return 1
	case "overwrite":
		return 2
	}
	return 0 // block, the default (R-16-CB-14)
}

// callbackMulti reports a callback whose receive delivers several
// values (a push or request-response callback with several parameters,
// R-16-CB-2): the received value is the multiple-value sequence a
// destructuring receive reads.
func callbackMulti(ti *check.TypeInfo) bool {
	return ti != nil && ti.Callback != nil && ti.Callback.Kind != parse.CallbackPull && len(ti.CallbackParams) > 1
}

// callbackNewV is lowerCallbackNew's value core: the new callback value
// of capacity capV (an i64). Shared by both paths.
func (l *lowerer) callbackNewV(cb *parse.CallbackDecl, capV string) value {
	np := len(cb.Params)
	if sym := l.cr.Symbols[cb]; sym != nil && sym.Type != nil {
		np = len(sym.Type.CallbackParams)
	}
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_cb_new(i64 %s, i64 %d, i64 %d, i64 %d, ptr %s)",
		capV, callbackPolicyCode(cb.Overflow), callbackKindCode(cb.Kind), np, l.callbackTrampoline(cb))
	if sym := l.cr.Symbols[cb]; sym != nil && l.callbackOwns(sym.Type) {
		// the ring owns the counted values it holds (#1261,
		// Runtime/callbacks.brava): it gives them back through the
		// element's release walk
		obj := l.callbackObjOf(value{reg: r, ty: "ptr"})
		l.emitRTCall("void @brava_rt_cb_own(ptr %s, ptr %s)", obj, l.partFn("release", chanElemTI(sym.Type)))
	}
	return value{reg: r, ty: "ptr"}
}

// callbackOwns reports a pull callback whose element is counted: its ring
// owns a reference to each value it holds, taken when the value is sent
// and given back when the foreign side pulls the next one, when the ring
// discards it, or when the ring is torn down at the program's end
// (finding #1261, Runtime/callbacks.brava). A String is outside the
// counts.
func (l *lowerer) callbackOwns(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkChannel || ti.Callback == nil || ti.Callback.Kind != parse.CallbackPull {
		return false
	}
	el := chanElemTI(ti)
	return el != nil && l.holdsEnds(el, 0)
}

// programOwnsCallbacks reports a program unit that names a callback type
// whose ring owns its values: its end tears the rings down
// (emitProgramEnd).
func (l *lowerer) programOwnsCallbacks() bool {
	if l.cbOwnsKnown {
		return l.cbOwns
	}
	l.cbOwnsKnown = true
	for _, sym := range l.cr.Symbols {
		if sym != nil && l.callbackOwns(sym.Type) {
			l.cbOwns = true
			break
		}
	}
	return l.cbOwns
}

// emitProgramEnd is main's end before ExitProcess: the callback rings
// that own their values give them back (#1261), the thread's release
// queue is drained (R-00-PERF-4, Runtime/release.brava), then the debug
// heap's exit report.
func (l *lowerer) emitProgramEnd() {
	if l.programOwnsCallbacks() {
		l.emitRTCall("void @brava_rt_cb_teardown()")
	}
	l.emitRTCall("void @brava_rt_task_slots_end()")
	l.emitRTCall("void @brava_rt_release_drain_all()")
	l.emitRTCall("void @brava_rt_heap_exit_report()")
}

// callbackObjOf is the callback object of the callback value cv: the
// runtime reads it from the table's array of records by the value's entry
// index (R-16-CB-18).
func (l *lowerer) callbackObjOf(cv value) string {
	v := coerce(l.b, cv, "ptr")
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_cb_obj(ptr %s)", v)
	return r
}

// callbackParts reads the message of a callback of several parameters
// (raw, the received word): the raw seq of word cells the runtime's
// cb_finish builds from the trampoline's block, one cell per parameter,
// each decoded into tys[i], its part's LLVM type (a `float` travels as its
// double's bits, callbackSlotIn). The seq is the receiver's: it is freed
// once read (it holds no reference).
func (l *lowerer) callbackParts(raw string, tys []string) []value {
	pack := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", pack, raw)
	out := make([]value, len(tys))
	for i, ty := range tys {
		w := l.seqAt(pack, fmt.Sprint(i))
		if ty == "float" {
			d := slotDecode(l.b, w, "double")
			f := l.b.FreshReg()
			l.b.Emit("%s = fptrunc double %s to float", f, d.reg)
			out[i] = value{reg: f, ty: "float"}
			continue
		}
		out[i] = slotDecode(l.b, w, ty)
	}
	l.ensureExtern("@brava_rt_seq_free")
	l.b.Emit("call void @brava_rt_seq_free(ptr %s)", pack)
	return out
}

// callbackDecode turns a received slot into the Brava value: the
// multiple-value sequence of a several-parameter callback, else the
// element.
func (l *lowerer) callbackDecode(raw string, chTI, callTI *check.TypeInfo) value {
	if callbackMulti(chTI) {
		r := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", r, raw)
		return value{reg: r, ty: "ptr"}
	}
	return slotDecode(l.b, raw, l.elemLLVM(chanElemTI(chTI), callTI))
}

// callbackOpV is lowerCallbackOp's value core: the operation name on the
// callback object obj of the callback type chTI, v the message of a send
// (callTI the call's own type). Shared by both paths.
func (l *lowerer) callbackOpV(name string, chTI, callTI *check.TypeInfo, obj string, v value) value {
	if (name == "send" || name == "try_send") && l.callbackOwns(chTI) {
		// the ring's own reference (#1261): taken here, given back by the
		// ring (a value it does not queue at once)
		l.walkHeld("retain", v, chanElemTI(chTI))
	}
	switch name {
	case "send":
		l.emitRTCall("void @brava_rt_cb_send(ptr %s, i64 %s)", obj, slotEncode(l.b, v))
		return value{reg: "void", ty: "void"}
	case "try_send":
		enc := slotEncode(l.b, v)
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "i1 @brava_rt_cb_try_send(ptr %s, i64 %s)", obj, enc)
		return value{reg: r, ty: "i1"}
	case "receive":
		raw := l.b.FreshReg()
		l.emitRTCallAssign(raw, "i64 @brava_rt_cb_receive(ptr %s)", obj)
		return l.callbackDecode(raw, chTI, callTI)
	}
	// try_receive: `@T`, the oldest value or NONE. The element is the
	// callback declaration's own (its first parameter): a value typed
	// before the declaration was resolved carries no element, and the
	// `@T` then took the boxed `ptr` form, which a `{i1, T}` parameter
	// read through (ForeignFault passing `try_receive(cb)` of a
	// Hardware.Pointer callback to a function taking `@Hardware.Pointer`).
	elem := chanElemTI(chTI)
	if s := l.cr.Symbols[chTI.Callback]; s != nil && s.Type != nil && concreteTI(chanElemTI(s.Type)) {
		elem = chanElemTI(s.Type)
	}
	optTy := "ptr"
	if concreteTI(callTI) && callTI.Kind == check.TkRef && concreteTI(callTI.Elem) {
		optTy = ir.LLVMType(callTI)
		if !concreteTI(elem) {
			elem = callTI.Elem
		}
	} else if concreteTI(elem) {
		optTy = ir.LLVMType(check.OptionalOf(elem))
	}
	slot := l.lyAlloca("i64")
	ok := l.b.FreshReg()
	l.emitRTCallAssign(ok, "i1 @brava_rt_cb_try_receive(ptr %s, ptr %s)", obj, slot)
	takeL := l.b.FreshLabel("cb_try_receive")
	endL := l.b.FreshLabel("cb_try_receive_end")
	from := l.b.Block.Label
	l.b.Emit("br i1 %s, label %%%s, label %%%s", ok, takeL, endL)
	l.b.StartBlock(takeL)
	raw := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: raw, Ty: "i64", Addr: slot})
	got := slotDecode(l.b, raw, l.elemLLVM(elem, nil))
	present := coerce(l.b, got, optTy)
	takeEnd := l.b.Block.Label
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
	absent := "null"
	if strings.HasPrefix(optTy, "{") {
		absent = "zeroinitializer"
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = phi %s [ %s, %%%s ], [ %s, %%%s ]", r, optTy, absent, from, present, takeEnd)
	return value{reg: r, ty: optTy}
}

// emitCallbackBridge defines a gateway callback's C-callable trampoline
// (R-16-CB-13). The callback object arrives in the `nest` parameter (the
// value's table entry loads it). A push callback hands all its parameters to
// the runtime, which applies the overflow policy (R-16-CB-14); a pull
// callback returns the oldest value Brava supplied, or zero — silence —
// (R-16-CB-4); a request-response callback blocks until a Brava task
// responds and returns the reply (R-16-CB-5..7). The trampoline runs no
// Brava code and cannot panic (R-16-TRAP-6).
func (l *lowerer) emitCallbackBridge(cb *parse.CallbackDecl) {
	sym := l.cr.Symbols[cb]
	if sym == nil || sym.Type == nil {
		return
	}
	paramTIs := sym.Type.CallbackParams
	var retTI *check.TypeInfo
	switch cb.Kind {
	case parse.CallbackPull:
		retTI = sym.Type.Elem
	case parse.CallbackRequestResponse:
		retTI = sym.Type.CallbackResult
	}
	cParams := []string{"ptr nest %ctx"}
	for i, ti := range paramTIs {
		cParams = append(cParams, fmt.Sprintf("%s %%p%d", gatewayCWidth(ti), i))
	}
	cRet := "void"
	if retTI != nil {
		cRet = gatewayCWidth(retTI)
	}
	var body strings.Builder
	fmt.Fprintf(&body, "define %s %s(%s) {\nentry:\n", cRet, callbackSym(cb), strings.Join(cParams, ", "))
	// The parameters, widened to slots, in an argument array.
	if cb.Kind != parse.CallbackPull {
		n := len(paramTIs)
		if n == 0 {
			n = 1
		}
		fmt.Fprintf(&body, "  %%args = alloca [%d x i64], align 8\n", n)
		if len(paramTIs) == 0 {
			body.WriteString("  store i64 0, ptr %args, " + pAl8 + "\n")
		}
		for i, ti := range paramTIs {
			slot := callbackSlotIn(&body, ti, fmt.Sprintf("%%p%d", i), fmt.Sprint(i))
			fmt.Fprintf(&body, "  %%a%d = getelementptr "+pInb+" i64, ptr %%args, i64 %d\n  store i64 %s, ptr %%a%d, "+pAl8+"\n", i, i, slot, i)
		}
	}
	// a panic of the bridge (the runtime's status call) does not return
	// into the foreign caller (D-RC-16): it ends there, as at a C export's
	// entry (the status pass turns the marker test into the call's status
	// test, oir_p6_status.go)
	l.ensureExtern("@brava_rt_panic_unwound")
	switch cb.Kind {
	case parse.CallbackPush:
		l.ensureExtern("@brava_rt_cb_put")
		body.WriteString("  call void @brava_rt_cb_put(ptr %ctx, ptr %args)\n" + p6EdgeUnwound + "  ret void\n}")
	case parse.CallbackPull:
		l.ensureExtern("@brava_rt_cb_get")
		body.WriteString("  %s = call i64 @brava_rt_cb_get(ptr %ctx)\n" + p6EdgeUnwound)
		out := callbackSlotOut(&body, retTI, "%s")
		fmt.Fprintf(&body, "  ret %s %s\n}", cRet, out)
	default:
		l.ensureExtern("@brava_rt_cb_request")
		body.WriteString("  %s = call i64 @brava_rt_cb_request(ptr %ctx, ptr %args)\n" + p6EdgeUnwound)
		out := callbackSlotOut(&body, retTI, "%s")
		fmt.Fprintf(&body, "  ret %s %s\n}", cRet, out)
	}
	l.b.Mod.AddGlobal(l.foreignEntry(body.String()))
}

// foreignEntry stops a foreign exception at a foreign entry (R-16-TRAP-6,
// finding #2147): def, the text of a function foreign code calls (a
// callback's trampoline, a C export's entry), becomes `<sym>.body`, and
// `<sym>` calls it inside an SEH scope whose filter is the runtime's
// fault filter. An exception raised in the Brava frames above is seen by
// that filter in the search phase, before any older foreign handler (an
// SEH `__except`, a `/EHa` `catch (...)`) could accept it and unwind
// through Brava frames: the process ends as a ForeignFault, as on a thread
// Brava starts, where the unhandled-exception filter is the same one. On
// Linux the image is static: no foreign unwinder is linked, and a fault
// is a signal whose handler ends the process, so def is returned as it is.
func (l *lowerer) foreignEntry(def string) string {
	if !strings.Contains(l.b.Mod.Triple, "windows") {
		return def
	}
	head, rest, ok := strings.Cut(def, "\n")
	m := foreignEntryRe.FindStringSubmatch(head)
	if !ok || m == nil {
		panic("lower: a foreign entry the SEH boundary cannot read: " + head)
	}
	ret, name, params := m[1], m[2], m[3]
	var args []string
	for _, p := range splitTop(params) {
		args = append(args, strings.TrimSpace(p))
	}
	l.declareSEHBoundary()
	var w strings.Builder
	fmt.Fprintf(&w, "define %s @%s(%s) %s personality ptr @__C_specific_handler {\nentry:\n", ret, name, params, ir.ForeignEntryAttr)
	// the body through its address read volatile: an indirect invoke, so
	// neither the body's inferred nounwind nor inlining folds the scope away
	fmt.Fprintf(&w, "  %%body = load volatile ptr, ptr @%s.entry, %s\n", name, pAl8)
	call := fmt.Sprintf("invoke %s %%body(%s)\n          to label %%ok unwind label %%dispatch", ret, strings.Join(args, ", "))
	if ret == "void" {
		fmt.Fprintf(&w, "  %s\nok:\n  ret void\n", call)
	} else {
		fmt.Fprintf(&w, "  %%r = %s\nok:\n  ret %s %%r\n", call, ret)
	}
	w.WriteString("dispatch:\n  %cs = catchswitch within none [label %filter] unwind to caller\n" +
		"filter:\n  %cp = catchpad within %cs [ptr @brava_rt_fault_filter.nr]\n  catchret from %cp to label %caught\n" +
		"caught:\n  br label %caught\n}") // (never reached: the filter ends the process; a defined loop if it were, no promise)
	l.b.Mod.AddGlobal("@" + name + ".entry = private constant ptr @" + name + ".body")
	return "define private " + ret + " @" + name + ".body(" + params + ") {\n" + rest + "\n" + w.String()
}

// foreignEntryRe reads a foreign entry's first line: `define RET @NAME(PARAMS) {`.
var foreignEntryRe = regexp.MustCompile(`^define (.+?) @([A-Za-z0-9_.$]+)\((.*)\) \{$`)

// callbackSlotIn widens a C argument to its i64 slot; sfx keeps the
// registers of several parameters apart.
func callbackSlotIn(b *strings.Builder, ti *check.TypeInfo, reg, sfx string) string {
	cw := gatewayCWidth(ti)
	slot := "%slot" + sfx
	switch {
	case cw == "i64":
		return reg
	case cw == "ptr":
		fmt.Fprintf(b, "  %s = ptrtoint ptr %s to i64\n", slot, reg)
	case cw == "double":
		fmt.Fprintf(b, "  %s = bitcast double %s to i64\n", slot, reg)
	case cw == "float":
		fmt.Fprintf(b, "  %%wide%s = fpext float %s to double\n  %s = bitcast double %%wide%s to i64\n", sfx, reg, slot, sfx)
	case strings.HasPrefix(cw, "i"):
		ext := "zext"
		if ti != nil && ti.HwSigned {
			ext = "sext"
		}
		fmt.Fprintf(b, "  %s = %s %s %s to i64\n", slot, ext, cw, reg)
	default:
		return "0"
	}
	return slot
}

// callbackSlotOut narrows an i64 channel slot to the C result type.
func callbackSlotOut(b *strings.Builder, ti *check.TypeInfo, reg string) string {
	cw := gatewayCWidth(ti)
	switch {
	case cw == "i64":
		return reg
	case cw == "ptr":
		fmt.Fprintf(b, "  %%out = inttoptr i64 %s to ptr\n", reg)
	case cw == "double":
		fmt.Fprintf(b, "  %%out = bitcast i64 %s to double\n", reg)
	case cw == "float":
		fmt.Fprintf(b, "  %%d = bitcast i64 %s to double\n  %%out = fptrunc double %%d to float\n", reg)
	case strings.HasPrefix(cw, "i"):
		fmt.Fprintf(b, "  %%out = trunc i64 %s to %s\n", reg, cw)
	default:
		return "0"
	}
	return "%out"
}

func zeroOf(ty string) string {
	switch {
	case ty == "ptr":
		return "null"
	case ty == "double" || ty == "float":
		return "0.0"
	case ty == "void":
		return ""
	}
	return "0"
}

// --- C export -----------------------------------------------------------

// emitExportThunk defines an `is exported "sym"` function's C symbol
// (R-16-CEXP-2): external linkage, the C calling convention and the
// exact Hardware widths at the boundary, calling the function's Brava
// body (mangled, internal to the gateway).
func (l *lowerer) emitExportThunk(fd *parse.FunctionDecl) {
	e, ok := l.funcByDecl[fd]
	if !ok {
		return
	}
	sym := l.cr.Symbols[fd]
	if sym == nil || sym.Type == nil {
		return
	}
	var cParams, args []string
	var body strings.Builder
	for i, pt := range sym.Type.Params {
		cw, bw := gatewayCWidth(pt), ir.LLVMType(pt)
		cParams = append(cParams, fmt.Sprintf("%s %%p%d", cw, i))
		if cw != bw && ((strings.HasPrefix(cw, "i") && bw == "i64") || cw == "float") {
			fmt.Fprintf(&body, "  %s\n", gatewayWiden(fmt.Sprintf("%%a%d", i), cw, fmt.Sprintf("%%p%d", i), bw, pt))
			args = append(args, fmt.Sprintf("%s %%a%d", bw, i))
		} else {
			args = append(args, fmt.Sprintf("%s %%p%d", bw, i))
		}
	}
	var retTI *check.TypeInfo
	if len(sym.Type.Returns) == 1 {
		retTI = sym.Type.Returns[0]
	}
	cRet, bRet := "void", "void"
	if retTI != nil {
		cRet, bRet = gatewayCWidth(retTI), ir.LLVMType(retTI)
	}
	var def strings.Builder
	fmt.Fprintf(&def, "define %s @%s(%s) {\nentry:\n%s", cRet, fd.ExportSym, strings.Join(cParams, ", "), body.String())
	call := fmt.Sprintf("call %s %s(%s)", bRet, e.mangled, strings.Join(args, ", "))
	// propagation by return (D-RC-14): a panic that comes back to this
	// boundary is unrecovered and ends here (no panic returns into foreign
	// code, D-RC-16)
	l.ensureExtern("@brava_rt_panic_unwound")
	r := ""
	if bRet != "void" {
		r = "%r = "
	}
	fmt.Fprintf(&def, "  %s%s\n%s", r, call, p6EdgeUnwound)
	switch {
	case bRet == "void":
		def.WriteString("  ret void\n}")
	case cRet != bRet:
		fmt.Fprintf(&def, "  %%c = %s %s %%r to %s\n  ret %s %%c\n}", gatewayNarrowOp(cRet, bRet), bRet, cRet, cRet)
	default:
		fmt.Fprintf(&def, "  ret %s %%r\n}", bRet)
	}
	l.b.Mod.AddGlobal(l.foreignEntry(def.String()))
}

// --- Select -------------------------------------------------------------

// selectRandom returns a pseudo-random index in [0, n) (xorshift64 over
// a module-private state; R-13-SELECT-1 fairness). The state is
// thread_local: each worker thread (R-13-SCHED-1) steps its own copy.
func (l *lowerer) selectRandom(n string) string {
	if !l.declaredExterns["@brava_select_state"] {
		l.declaredExterns["@brava_select_state"] = true
		l.b.Mod.AddGlobal("@brava_select_state = internal thread_local global i64 88172645463325252")
	}
	x := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: x, Ty: "i64", Addr: "@brava_select_state"})
	steps := []struct {
		op    string
		shift int
	}{{"shl", 13}, {"lshr", 7}, {"shl", 17}}
	cur := x
	for _, s := range steps {
		t := l.b.FreshReg()
		l.b.Emit("%s = %s i64 %s, %d", t, s.op, cur, s.shift)
		nx := l.b.FreshReg()
		l.b.Emit("%s = xor i64 %s, %s", nx, cur, t)
		cur = nx
	}
	l.b.Emit("store i64 %s, ptr @brava_select_state", cur)
	r := l.b.FreshReg()
	l.b.Emit("%s = urem i64 %s, %s", r, cur, n)
	return r
}

// --- Tasks --------------------------------------------------------------

// taskStartV is taskStart over its operands' values (the old path's and
// the OIR's, oir_task.go): clo the closure of f (fArg its expression),
// args the arguments packed for f (an inline one's block where inlCaps
// is positive), panicTo the panic_to end or "null". own(i) gives the
// pack its own reference to the holder argument i, which the task drops
// when f returns or ends in a panic (finding #768).
func (l *lowerer) taskStartV(scope string, fArg parse.Expr, fTI *check.TypeInfo, clo string, args []value, argTIs []*check.TypeInfo, inlCaps []int64, panicTo string, own func(int)) string {
	retTy, paramTys := funcTypeLLVM(fTI)
	// A counted result (a reference f returns owned) is the task record's
	// (phase P9): the entry hands the record its release part function,
	// which gives it back when the record is reclaimed; a join takes a
	// reference of its own (oir_task.go, joinAll).
	resultDrop := ""
	if fTI != nil && len(fTI.Returns) > 0 && retTy == "ptr" && l.holdsEnds(fTI.Returns[0], 0) {
		resultDrop = l.partFn("release", fTI.Returns[0])
	}
	fields := []string{"ptr"}
	for i := range args {
		ty := args[i].ty
		if i < len(paramTys) {
			ty = paramTys[i]
		}
		if inlCaps[i] > 0 {
			ty = inlineBlockType(inlCaps[i])
		}
		fields = append(fields, ty)
	}
	packTy := "{ " + strings.Join(fields, ", ") + " }"
	sz := l.b.FreshReg()
	l.b.Emit("%s = getelementptr %s, ptr null, i32 1", sz, packTy)
	szI := l.b.FreshReg()
	l.b.Emit("%s = ptrtoint ptr %s to i64", szI, sz)
	pack := l.b.FreshReg()
	l.emitRTCallAssign(pack, "ptr @brava_rt_alloc(i64 %s)", szI)
	// A holder argument (an object, or a value holding objects or ends)
	// carries its own references into the task, which drops them when f
	// returns: f's own reads take what it keeps (finding #768). The
	// reference is taken before it is stored in the pack (W3 reads the
	// store as the move of that reference).
	drops := make([]string, len(fields))
	rels := make([]string, len(fields))
	for i, ti := range argTIs {
		if l.chanEndSide(ti) < 0 && ti != nil && ti.Kind == check.TkClass && fields[i+1] == "ptr" {
			if entry, ok := l.findReleaseFuncTI(ti); ok {
				// a task-movable Releasable value moved into the task
				// (R-13-SEND-8, R-13-START-3): the task's argument list owns
				// it, so the task releases it when it ends, by return, panic
				// or kill (taskThunk)
				rels[i+1] = entry.mangled
				continue
			}
		}
		if l.chanEndSide(ti) >= 0 && fields[i+1] == "ptr" {
			// a channel end: the pack's own reference, as any holder's
			// (R-13-CLIFE-1, phase P9)
			own(i)
			drops[i+1] = l.partFn("release", ti)
			continue
		}
		if l.isHolder(ti) && fields[i+1] == "ptr" {
			own(i)
			drops[i+1] = l.heldWalkFn("release", ti)
		}
	}
	for i, ft := range fields {
		v := clo
		if i > 0 {
			v = coerce(l.b, args[i-1], ft)
		}
		fp := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" %s, ptr %s, i32 0, i32 %d", fp, packTy, pack, i)
		if i > 0 && inlCaps[i-1] > 0 {
			val := l.emitInlineHeader(fp, inlCaps[i-1], listSlotTag(argTIs[i-1]))
			l.inlineCopyFrom(val, args[i-1].reg, inlCaps[i-1])
			continue
		}
		l.b.Emit("store %s %s, ptr %s", ft, v, fp)
	}
	resultRel := ""
	if fTI != nil && len(fTI.Returns) > 0 && retTy == "ptr" && l.isHolder(fTI.Returns[0]) {
		resultRel = l.partFn("release", fTI.Returns[0])
	}
	thunk := l.taskThunk(packTy, fields, retTy, resultDrop, drops, rels, resultRel)
	t := l.b.FreshReg()
	l.emitRTCallAssign(t, "ptr @brava_rt_task_start(ptr %s, ptr %s, ptr %s, ptr %s)", scope, thunk, pack, panicTo)
	// With its pack built, the task may run (on any worker).
	l.emitRTCall("void @brava_rt_task_go(ptr %s)", t)
	// The token the program holds is tagged with the task's id, so a use
	// after its scope was released is detected (finding #888).
	tok := l.b.FreshReg()
	l.emitRTCallAssign(tok, "ptr @brava_rt_task_token(ptr %s)", t)
	return tok
}

// funcRefDecl returns the declaration a function argument names, or nil.
func (l *lowerer) funcRefDecl(e parse.Expr) *parse.FunctionDecl {
	var sym *check.Symbol
	switch f := e.(type) {
	case *parse.IdentExpr:
		sym = l.cr.Refs[f]
	case *parse.MemberExpr:
		if id, ok := f.Object.(*parse.IdentExpr); ok {
			if p := l.cr.Refs[id]; p != nil && p.Members != nil {
				sym = p.Members.Lookup(f.Member.Name)
			}
		}
	}
	if sym == nil || sym.Kind != check.SymFunction {
		return nil
	}
	fd, _ := sym.Decl.(*parse.FunctionDecl)
	return fd
}

// taskSlotScalar reports a result type that travels in the i64 slot
// itself; a result of any other type travels boxed.
func taskSlotScalar(ty string) bool {
	switch ty {
	case "i64", "double", "ptr", "i1", "i8", "i16", "i32":
		return true
	}
	return false
}

// taskThunk emits `i64 thunk(ptr pack)`: call the packed closure with the
// packed arguments and return the result as a slot.
//
// The pack and the references its arguments hold are the task's: they are
// given back when the task's function returns, and also when it ends in a
// panic or a kill (R-00-PERF-6): the panic comes back from f by return
// (D-RC-14) with the word set; the entry clears it while it gives the pack
// back, sets it again and returns for the task's fiber to deliver it.
func (l *lowerer) taskThunk(packTy string, fields []string, retTy string, resultDrop string, drops []string, rels []string, resultRel string) string {
	l.taskThunks++
	name := fmt.Sprintf("@brava_task_entry.%d", l.taskThunks)
	fn := &ir.Function{Name: name, Sig: ir.MustSignature(fmt.Sprintf("internal i64 %s(ptr %%pack.in)", name))}
	var lines []string
	emit := func(f string, a ...any) { lines = append(lines, "  "+fmt.Sprintf(f, a...)) }
	// A task killed before it ran (R-13-SCOPE-3) never calls f: the
	// runtime calls the entry with the pack's address tagged in bit 0, and
	// the entry only gives the pack back (Runtime/tasks.brava task_fiber).
	emit("%%pki = ptrtoint ptr %%pack.in to i64")
	emit("%%pkt = and i64 %%pki, 1")
	emit("%%pku = and i64 %%pki, -2")
	emit("%%pack = inttoptr i64 %%pku to ptr")
	emit("%%clop = getelementptr "+pInb+" %s, ptr %%pack, i32 0, i32 0", packTy)
	emit("%s", ir.LoadLine(ir.Load{Dst: "%clo", Ty: "ptr", Addr: "%clop"}))
	emit("%s", ir.LoadLine(ir.Load{Dst: "%code", Ty: "ptr", Addr: "%clo"}))
	emit("%%envp = getelementptr " + pInb + " { ptr, ptr }, ptr %%clo, i32 0, i32 1")
	emit("%s", ir.LoadLine(ir.Load{Dst: "%env", Ty: "ptr", Addr: "%envp"}))
	callArgs := []string{"ptr %env"}
	for i := 1; i < len(fields); i++ {
		if strings.HasPrefix(fields[i], "[") {
			// An inline bounded argument: f reads the value in the
			// pack's block, behind its immortal Store header.
			emit("%%ab%d = getelementptr "+pInb+" %s, ptr %%pack, i32 0, i32 %d", i, packTy, i)
			emit("%%a%d = getelementptr "+pInb+" i64, ptr %%ab%d, i64 %d", i, i, inlineHeaderWords)
			callArgs = append(callArgs, fmt.Sprintf("ptr %%a%d", i))
			continue
		}
		emit("%%ap%d = getelementptr "+pInb+" %s, ptr %%pack, i32 0, i32 %d", i, packTy, i)
		emit("%s", ir.LoadLine(ir.Load{Dst: fmt.Sprintf("%%a%d", i), Ty: fields[i], Addr: fmt.Sprintf("%%ap%d", i)}))
		callArgs = append(callArgs, fmt.Sprintf("%s %%a%d", fields[i], i))
	}
	l.ensureExtern("@brava_rt_free")
	// The task's Releasable arguments (R-13-SEND-8) are released when the
	// task ends, in argument order, as a `with`'s bindings are
	// (R-15-WITH-13, R-15-WITH-14): a release that panics while no panic is
	// in flight ends the task in that panic, its state kept aside while the
	// others run; any later panic, or any panic while f's own panic is in
	// flight, is recorded in the kept one as suppressed.
	hasRel := false
	for _, r := range rels {
		if r != "" {
			hasRel = true
		}
	}
	if hasRel {
		l.ensureExtern("@brava_rt_panic_save_state")
		l.ensureExtern("@brava_rt_panic_restore_state")
		l.ensureExtern("@brava_rt_panic_record_suppressed")
		l.ensureExtern("@brava_rt_store_release")
		emit("%%relbuf = alloca [%d x i8], align 8", panicStateSize)
		emit("%%relkept = alloca i1, align 1")
	}
	nDrop := 0
	// releaseArgs releases the Releasable arguments; unwinding names a
	// panic of f in flight (its state the task's, the word clear). It
	// reports, in the label it continues at, whether a release panic now
	// ends the task (kept in %relbuf).
	releaseArgs := func(unwinding bool) {
		nDrop++
		k := nDrop
		if unwinding {
			emit("call void @brava_rt_panic_save_state(ptr %%relbuf)")
			emit("store i1 1, ptr %%relkept")
		} else {
			emit("store i1 0, ptr %%relkept")
		}
		for i, r := range rels {
			if r == "" {
				continue
			}
			p, ok, first, sup, next := fmt.Sprintf("rel%d.%d", k, i), fmt.Sprintf("relok%d.%d", k, i),
				fmt.Sprintf("relfirst%d.%d", k, i), fmt.Sprintf("relsup%d.%d", k, i), fmt.Sprintf("relnext%d.%d", k, i)
			emit("call void %s(ptr %%a%d)", r, i)
			emit("%s", ir.LoadLine(ir.Load{Dst: fmt.Sprintf("%%rw%d.%d", k, i), Ty: "i64", Addr: "@brava_rt_pword", Align: pAl8}))
			emit("%%rz%d.%d = icmp ne i64 %%rw%d.%d, 0", k, i, k, i)
			emit("br i1 %%rz%d.%d, label %%%s, label %%%s", k, i, p, ok)
			lines = append(lines, p+":")
			emit("%s", ir.LoadLine(ir.Load{Dst: fmt.Sprintf("%%rk%d.%d", k, i), Ty: "i1", Addr: "%relkept"}))
			emit("br i1 %%rk%d.%d, label %%%s, label %%%s", k, i, sup, first)
			lines = append(lines, first+":")
			emit("call void @brava_rt_panic_save_state(ptr %%relbuf)")
			emit("store i1 1, ptr %%relkept")
			emit("br label %%%s", next)
			lines = append(lines, sup+":")
			emit("call void @brava_rt_panic_record_suppressed(ptr %%relbuf)")
			emit("br label %%%s", next)
			lines = append(lines, next+":")
			emit("call void @brava_rt_store_release(ptr %%a%d)", i)
			emit("br label %%%s", ok+"x")
			lines = append(lines, ok+":")
			emit("call void @brava_rt_store_release(ptr %%a%d)", i)
			emit("br label %%%s", ok+"x")
			lines = append(lines, ok+"x:")
		}
	}
	dropArgs := func() {
		for i, d := range drops {
			if d != "" {
				emit("call void %s(ptr %%a%d)", d, i)
			}
		}
		// The pack is the task's own: nothing reads it after f returns
		// (finding #851).
		emit("call void @brava_rt_free(ptr %%pack)")
	}
	// relEnd ends the task in a kept release panic (normal paths): the
	// result f returned is given back, the panic's state restored, and the
	// entry returns the status of a panic.
	relEnd := func(result bool) {
		if !hasRel {
			return
		}
		nDrop++
		k := nDrop
		emit("%s", ir.LoadLine(ir.Load{Dst: fmt.Sprintf("%%rke%d", k), Ty: "i1", Addr: "%relkept"}))
		emit("br i1 %%rke%d, label %%relend%d, label %%relgo%d", k, k, k)
		lines = append(lines, fmt.Sprintf("relend%d:", k))
		if result && resultRel != "" {
			emit("call void %s(ptr %%r)", resultRel)
		}
		emit("call void @brava_rt_panic_restore_state(ptr %%relbuf)")
		emit("store i64 1, ptr @brava_rt_pword, " + pAl8 + "")
		emit("ret i64 0")
		lines = append(lines, fmt.Sprintf("relgo%d:", k))
	}
	emit("%%killed = icmp ne i64 %%pkt, 0")
	emit("br i1 %%killed, label %%unrun, label %%run")
	entryLines := lines
	lines = nil
	if hasRel {
		releaseArgs(false)
	}
	dropArgs()
	relEnd(false)
	emit("ret i64 0")
	unrunLines := lines
	lines = nil
	// a panic that comes back from f (its status) is the entry's own: the
	// pack is given back and the entry returns the status of a panic for
	// the task's fiber to deliver (Runtime/tasks.brava task_fiber, through
	// brava.call_status). The word lines are the emitter's marker test and
	// exit, which the status pass turns into the status (oir_p6_status.go)
	panicked := func() {
		emit("%s", ir.LoadLine(ir.Load{Dst: "%pw", Ty: "i64", Addr: "@brava_rt_pword", Align: pAl8}))
		emit("%%pz = icmp ne i64 %%pw, 0")
		emit("br i1 %%pz, label %%unwound, label %%done")
		lines = append(lines, "unwound:")
		// (the call's status brought the panic here and the word is
		// clear: oir_p6_status.go)
		if hasRel {
			releaseArgs(true)
			emit("call void @brava_rt_panic_restore_state(ptr %%relbuf)")
		}
		dropArgs()
		emit("store i64 1, ptr @brava_rt_pword, " + pAl8 + "")
		emit("ret i64 0")
		lines = append(lines, "done:")
	}
	if retTy == "void" {
		emit("call void %%code(%s)", strings.Join(callArgs, ", "))
		panicked()
		if hasRel {
			releaseArgs(false)
		}
		dropArgs()
		relEnd(false)
		emit("ret i64 0")
	} else {
		emit("%%r = call %s %%code(%s)", retTy, strings.Join(callArgs, ", "))
		panicked()
		if hasRel {
			releaseArgs(false)
		}
		dropArgs()
		relEnd(retTy == "ptr")
		if resultDrop != "" {
			// the record owns the counted result (phase P9)
			l.ensureExtern("@brava_rt_task_keep_result")
			emit("call void @brava_rt_task_keep_result(ptr %s)", resultDrop)
		}
		switch retTy {
		case "i64":
			emit("ret i64 %%r")
		case "double":
			emit("%%s = bitcast double %%r to i64")
			emit("ret i64 %%s")
		case "ptr":
			emit("%%s = ptrtoint ptr %%r to i64")
			emit("ret i64 %%s")
		case "i1", "i8", "i16", "i32":
			emit("%%s = zext %s %%r to i64", retTy)
			emit("ret i64 %%s")
		default:
			l.ensureExtern("@brava_rt_alloc")
			emit("%%szp = getelementptr %s, ptr null, i32 1", retTy)
			emit("%%sz = ptrtoint ptr %%szp to i64")
			emit("%%box = call ptr @brava_rt_alloc(i64 %%sz)")
			// (AllocationFailure: the task ends in it; the emitter's marker
			// test, turned into the call's status test by the status pass)
			emit("%s", ir.LoadLine(ir.Load{Dst: "%bw", Ty: "i64", Addr: p6Word, Align: pAl8}))
			emit("%%bz = icmp ne i64 %%bw, 0")
			emit("br i1 %%bz, label %%boxfail, label %%boxok")
			lines = append(lines, "boxok:")
			emit("store %s %%r, ptr %%box", retTy)
			// the task's record keeps the box and frees it with itself
			l.ensureExtern("@brava_rt_task_keep_box")
			emit("call void @brava_rt_task_keep_box(ptr %%box)")
			emit("%%s = ptrtoint ptr %%box to i64")
			emit("ret i64 %%s")
			lines = append(lines, "boxfail:")
			emit("store i64 1, ptr %s, "+pAl8+"", p6Word)
			emit("ret i64 0")
		}
	}
	fn.Blocks = append(fn.Blocks,
		&ir.BasicBlock{Label: "entry", Lines: entryLines},
		&ir.BasicBlock{Label: "unrun", Lines: unrunLines},
		&ir.BasicBlock{Label: "run", Lines: lines})
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	if l.p6() {
		if l.p6Frames == nil {
			l.p6Frames = map[*ir.Function]bool{}
		}
		l.p6Frames[fn] = true // its own test (above), not the helpers' rewrite
	}
	return name
}

// taskSlotDecode turns a task's result slot back into a value of type ty.
func (l *lowerer) taskSlotDecode(raw, ty string) value {
	if taskSlotScalar(ty) {
		return slotDecode(l.b, raw, ty)
	}
	p := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", p, raw)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: ty, Addr: p})
	return value{reg: r, ty: ty}
}

// joinAll joins each task in order and gathers the results into a fresh
// List (R-13-JOIN-1: a task's panic re-raises at its join).
// The List, of type ti, owns the results join hands over.
func (l *lowerer) joinAll(hs string, ti *check.TypeInfo) string {
	out := l.b.FreshReg()
	l.emitSeqNew(out, ti)
	n := l.seqCount(hs)
	pre := l.b.Block.Label
	headL := l.b.FreshLabel("join_all_head")
	bodyL := l.b.FreshLabel("join_all_body")
	endL := l.b.FreshLabel("join_all_end")
	// the back edge leaves its own block: the body's checked read
	// (seqAt) ends the block it starts in
	stepL := l.b.FreshLabel("join_all_step")
	// Named, not numbered: the loop counter's next value is defined after
	// the values numbered in the body (LLVM numbers unnamed values in
	// definition order).
	i := "%" + l.b.FreshLabel("join_i")
	i1 := "%" + l.b.FreshLabel("join_next")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	l.b.Emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, pre, i1, stepL)
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, endL)
	l.b.StartBlock(bodyL)
	hr := l.seqAt(hs, i)
	hp := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", hp, hr)
	v := l.b.FreshReg()
	l.emitRTCallAssign(v, "i64 @brava_rt_task_join(ptr %s)", hp)
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", out, v)
	// a counted result is the task record's: the List's slot takes a
	// reference of its own (its descriptor's dup, phase P9)
	l.emitRTCall("void @brava_rt_seq_dup_last(ptr %s)", out)
	l.b.Emit("br label %%%s", stepL)
	l.b.StartBlock(stepL)
	l.b.Emit("%s = add i64 %s, 1", i1, i)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(endL)
	return out
}

// isTaskScopeInit reports a with binding initialised by Task.scope()
// (the TaskScope class reaches the lowerer without a symbol of its own).
func (l *lowerer) isTaskScopeInit(init parse.Expr) bool {
	ce, ok := init.(*parse.CallExpr)
	if !ok {
		return false
	}
	name, pkg := l.callNameAndPkg(ce)
	return name == "scope" && pkg == "Task" && l.resolvedExternal(ce)
}

// startsTasks reports a unit that calls Task.start or Task.detach: its
// loops carry preemption points.
func startsTasks(pkg *parse.Package) bool {
	found := false
	for _, f := range pkg.Files {
		parse.Walk(f, func(n parse.Node) {
			if found {
				return
			}
			ce, ok := n.(*parse.CallExpr)
			if !ok {
				return
			}
			if m, ok := ce.Func.(*parse.MemberExpr); ok {
				if id, ok := m.Object.(*parse.IdentExpr); ok && (id.Name.Name == "Task" || id.Name.Name == "Concurrent") &&
					(m.Member.Name == "start" || m.Member.Name == "detach") {
					found = true
				}
			}
		})
	}
	return found
}

// preemptPoint emits a preemption point (§13.10.1, R-13-SCHED-3/4) at the
// top of a loop iteration in a unit that starts tasks: the iteration
// budget is decremented and, when it runs out, the scheduler may switch
// to another ready task and delivers a pending kill (R-13-KILL-1). Units
// that start no task carry none, so their loops pay nothing. A function
// call needs no point of its own: the loops of the callee carry them.
func (l *lowerer) preemptPoint() {
	if !l.usesTasks || l.inRuntimeBody() {
		return
	}
	if !l.declaredExterns["@brava_sched_budget"] {
		l.declaredExterns["@brava_sched_budget"] = true
		l.b.Mod.AddGlobal("@brava_sched_budget = external thread_local global i64")
	}
	b := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: b, Ty: "i64", Addr: "@brava_sched_budget"})
	b1 := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, 1", b1, b)
	l.b.Emit("store i64 %s, ptr @brava_sched_budget", b1)
	out := l.b.FreshReg()
	l.b.Emit("%s = icmp sle i64 %s, 0", out, b1)
	yieldL := l.b.FreshLabel("preempt")
	goL := l.b.FreshLabel("preempt_go")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", out, yieldL, goL)
	l.b.StartBlock(yieldL)
	l.emitRTCall("void @brava_rt_sched_preempt()")
	l.b.Emit("br label %%%s", goL)
	l.b.StartBlock(goL)
}

// taskInlineArg returns the inline block and capacity of a Task.start
// argument a at parameter position i of fd when a names an inline local
// or an inline field and fd only reads the parameter in place.
func (l *lowerer) taskInlineArg(fd *parse.FunctionDecl, i int, a parse.Argument) (string, int64, bool) {
	if fd == nil || a.Mutable || a.From || a.Name.Name != "" || !l.paramReadOnly(fd, i) {
		return "", 0, false
	}
	return "", 0, false
}

// inRuntimeBody reports that the function being lowered is the runtime's
// own (package Runtime) or an instance of a RuntimeCollections operation
// lowered into this module (typed_collections.go): its loops move slots
// between two states a kill must not interrupt, so they hold no
// preemption point (docs/implement/rc_migration_plan.md 2.3, phase P3). Such a loop is
// bounded by the collection it walks.
func (l *lowerer) inRuntimeBody() bool {
	if l.runtime {
		return true
	}
	if l.foreignInstCR == nil {
		return false
	}
	for _, ext := range l.externs {
		if ext.CR != nil && ext.CR == l.foreignInstCR && ext.CR.RuntimeUnit {
			return true
		}
	}
	return false
}

// p6EdgeUnwound follows a call where Brava meets foreign code (a C export's
// entry, a callback's trampoline): a panic the call brings back is
// unrecovered and ends there (panic_unwound: the walk, the floor sink, the
// process's end; no panic returns into foreign code, D-RC-16). It is the
// emitter's marker test, which the status pass turns into the test of the
// call's status (or removes after a callee that raises nothing); the code
// continues at `done`.
var p6EdgeUnwound = "  %pw = load i64, ptr @brava_rt_pword, " + pAl8 + "\n  %pz = icmp ne i64 %pw, 0\n  br i1 %pz, label %unwound, label %done\nunwound:\n  call void @brava_rt_panic_unwound()\n  " + pUnreachNoRet + "\ndone:\n"
