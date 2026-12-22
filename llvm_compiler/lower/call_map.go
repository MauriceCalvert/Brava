package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// lowerMapGet emits coll_get[/_str] for the function-call form
// `get(map, key)`. The subscript form `map[key]` (expr.go's
// TkCollection arm at lowerExprV) already does this dispatch, but
// the runtimeCalls table maps the bare `get` name to coll_get
// (non-string) and so the function-call form silently mishandles
// String-keyed Maps â€” the ptr-int compare misses every put-site
// allocation and coll_get panics IndexOutOfRange. Surfaced
// while landing finding #104 (R-08-MAP_OPT-2 exercises
// `get(routes, "eth1")` after a contains gate). Returns
// (value, true) for TkCollection args[0]; (zero, false) otherwise
// (List subscript and other shapes route through the standard
// dispatch chain unchanged).
func (l *lowerer) lowerMapGet(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "get" {
		return value{}, false
	}
	if len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil || ti.Kind != check.TkCollection {
		return value{}, false
	}
	keyTy := ti.Key
	if keyTy == nil && len(ti.Params) >= 1 {
		keyTy = ti.Params[0]
	}
	rtName := "@brava_rt_coll_get"
	containsName := "@brava_rt_coll_contains"
	var keyPtr string
	if seqByContent(keyTy) {
		rtName = "@brava_rt_coll_get_seq"
		containsName = "@brava_rt_coll_contains_seq"
		keyPtr = coerce(l.b, args[1], "ptr")
	} else {
		keyInt := slotKey(l.b, l.keyFor(args[1], ti))
		keyPtr = l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", keyPtr, keyInt)
	}
	// #401: a group / class key compares by content through its `==`.
	eqArg := ""
	if eqFn, ok := l.collKeyEq(ti); ok {
		rtName = "@brava_rt_coll_get_eq"
		containsName = "@brava_rt_coll_contains_eq"
		eqArg = ", ptr " + eqFn
	}
	l.ensureExtern(rtName)
	l.ensureExtern(containsName)
	arg0 := coerce(l.b, args[0], "ptr")

	// `get` returns `@Value` (R-17-MAP-1: "[] with missing key panics;
	// get returns NONE"). The result is the inline-optional box
	// `{i1, P}` for a scalar value type, or a bare `ptr` (null == NONE)
	// for a pointer-backed value type (ir.LLVMType, TkRef). Finding #235:
	// the seq-backed coll_get panics IndexOutOfRange on a miss, so the
	// lookup is gated behind coll_contains and NONE is synthesised on the
	// absent path â€” the safe accessor never reaches the panic that the
	// eager `[]` subscript (expr.go TkCollection arm) is specified to
	// raise. Only call coll_get on the present branch so the panic is
	// unreachable here.
	resultTy := "i64"
	if rti, ok := l.cr.TypeOf[x]; ok && rti != nil && rti.Kind != check.TkBad {
		resultTy = ir.LLVMType(rti)
	}
	isBox := strings.HasPrefix(resultTy, "{i1,")

	pres, typedPres := l.emitTypedColl("coll_contains", "i1", ti, "ptr "+arg0, "ptr "+keyPtr)
	if !typedPres || containsName != "@brava_rt_coll_contains" {
		pres = l.b.FreshReg()
		l.b.Emit("%s = call i1 %s(ptr %s, ptr %s%s)", pres, containsName, arg0, keyPtr, eqArg)
	}
	presentL := l.b.FreshLabel("get_present")
	absentL := l.b.FreshLabel("get_absent")
	joinL := l.b.FreshLabel("get_join")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", pres, presentL, absentL)

	// Present: the key is bound â€” read its value and shape it to resultTy.
	l.b.StartBlock(presentL)
	raw, typedRaw := l.emitTypedColl("coll_get", "i64", ti, "ptr "+arg0, "ptr "+keyPtr)
	if !typedRaw || rtName != "@brava_rt_coll_get" {
		raw = l.b.FreshReg()
		l.b.Emit("%s = call i64 %s(ptr %s, ptr %s%s)", raw, rtName, arg0, keyPtr, eqArg)
	}
	valTy := ti.Value
	if valTy == nil && len(ti.Params) >= 2 {
		valTy = ti.Params[1]
	}
	var presentVal, noneVal string
	switch {
	case isBox && isOptElem(valTy):
		// A Map of an optional value: the slot holds the box of the
		// value's own option, which is the result (R-08-MAP_OPT-1: `get`
		// is `@V`, NONE for an absent key and for a present NONE alike).
		presentVal = slotDecode(l.b, raw, resultTy).reg
	case isBox:
		payloadTy := resultTy[len("{i1, ") : len(resultTy)-1]
		payload := slotDecode(l.b, raw, payloadTy).reg // bit-preserve a real value (#284)
		boxP := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s zeroinitializer, i1 true, 0", boxP, resultTy)
		boxPV := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s %s, %s %s, 1", boxPV, resultTy, boxP, payloadTy, payload)
		presentVal = boxPV
	case resultTy == "ptr":
		pv := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", pv, raw)
		presentVal = pv
	default:
		// Non-@T result (defensive): pass the raw value through.
		presentVal = slotDecode(l.b, raw, resultTy).reg // bit-preserve a real value (#284)
	}
	presentPred := l.b.Block.Label
	l.b.Emit("br label %%%s", joinL)

	// Absent: synthesise NONE in the result representation.
	l.b.StartBlock(absentL)
	switch {
	case isBox:
		boxN := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s zeroinitializer, i1 false, 0", boxN, resultTy)
		noneVal = boxN
	case resultTy == "ptr":
		noneVal = "null"
	default:
		noneVal = "0"
	}
	absentPred := l.b.Block.Label
	l.b.Emit("br label %%%s", joinL)

	l.b.StartBlock(joinL)
	res := l.b.FreshReg()
	l.b.Emit("%s = phi %s [%s, %%%s], [%s, %%%s]",
		res, resultTy, presentVal, presentPred, noneVal, absentPred)
	return value{reg: res, ty: resultTy}, true
}

// lowerCollContains emits the membership primitive for `contains(c, e)`
// and the Map-specific `contains_key(m, k)` when args[0] resolves to a
// built-in collection:
//
//   - Map  (TkCollection) → coll_contains[/_seq] (key lookup; a List key
//     keys route to the byte-wise _str variant). Finding #104.
//     `contains_key` is the Â§17.1.3 Map spelling of the same key-lookup
//     primitive and routes here too (finding #155 â€” it was unrouted and
//     fell through to a constant-FALSE default).
//   - Set  (TkSet)        â†’ set_contains[/_str] (finding #148 / #154).
//     Only `contains` reaches the Set arm; `contains_key` is Map-only.
//
// Returns (value, true) on either match; (zero, false) otherwise so
// List and other shapes fall through to the standard dispatch (which
// today produces an unimplemented-builtin panic â€” separate findings).
//
// The Map key-type discovery mirrors the Map-subscript and merge paths:
// instantiated generics carry type args on Params, not Key/Value.
func (l *lowerer) lowerCollContains(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "contains" && calleeName != "contains_key" {
		return value{}, false
	}
	if len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	// Resolve the collection from the RECEIVER expression, not x.Args[0]:
	// for a method call `xs.contains(e)` the receiver is x.Func.Object and
	// x.Args[0] is the *element* `e`. Reading x.Args[0]'s type there saw the
	// element type (e.g. a TkRange Score), missed the TkSequence/TkSet arm,
	// and fell through to the unimplemented-builtin panic — #287 (the free
	// form `contains(xs, e)` worked because there x.Args[0] IS the
	// collection). The value `args` slice already has the receiver prepended
	// for the method form, so args[0]/args[1] are correct in both forms.
	recv := listReceiverExpr(x)
	if recv == nil {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[recv]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil {
		return value{}, false
	}
	// Finding #157 â€” List membership. A List is seq-backed exactly like
	// a Set, so contains(list, e) reuses the same seq-scanning runtime
	// helpers (set_contains / set_contains_str). The List dispatch was
	// never wired (Set #148, Map #104 were), so it hit the
	// unimplemented-builtin assert. `contains_key` stays Map-only.
	if calleeName == "contains" && (ti.Kind == check.TkSet || ti.Kind == check.TkSequence) {
		arg0 := coerce(l.b, args[0], "ptr")
		// Finding #154 â€” String elements compare by byte content, not
		// buffer identity. Route String elements to set_contains_str
		// (element passed as ptr); other element types keep the i64
		// identity form that matches set_add / set_remove / seq storage.
		if elemTy := setElemType(ti); seqByContent(elemTy) {
			elem := coerce(l.b, args[1], "ptr")
			r := l.b.FreshReg()
			l.ensureExtern("@brava_rt_set_contains_seq")
			l.b.Emit("%s = call i1 @brava_rt_set_contains_seq(ptr %s, ptr %s)", r, arg0, elem)
			return value{reg: r, ty: "i1"}, true
		}
		// Finding #312: group / class elements are stored as object
		// POINTERS, so the i64 identity probe below can never match a
		// freshly constructed probe value — `contains` answered FALSE
		// for the very element just inserted. When the element type
		// supplies an equality (derived `_eq`, user `==`, or a consumed
		// stdlib class operator), emit an inline scan loop comparing
		// content per element. Types with no equality keep the
		// identity form (status quo).
		if elemTy := setElemType(ti); slotByFn(elemTy) {
			if eqFn, ok := l.contentEqFn(elemTy); ok {
				probe := coerce(l.b, args[1], "ptr")
				lenReg := l.seqCount(arg0)
				resSlot := l.b.FreshReg()
				l.b.Emit("%s = alloca i1", resSlot)
				l.b.Emit("store i1 false, ptr %s", resSlot)
				iSlot := l.b.FreshReg()
				l.b.Emit("%s = alloca i64", iSlot)
				l.b.Emit("store i64 0, ptr %s", iSlot)
				headL := l.b.FreshLabel("cont_head")
				bodyL := l.b.FreshLabel("cont_body")
				matchL := l.b.FreshLabel("cont_match")
				nextL := l.b.FreshLabel("cont_next")
				doneL := l.b.FreshLabel("cont_done")
				l.b.Emit("br label %%%s", headL)
				l.b.StartBlock(headL)
				iV := l.b.FreshReg()
				l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
				cmp := l.b.FreshReg()
				l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, lenReg)
				l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, doneL)
				l.b.StartBlock(bodyL)
				raw := l.seqAt(arg0, iV)
				ep := l.b.FreshReg()
				l.b.Emit("%s = inttoptr i64 %s to ptr", ep, raw)
				eq := l.b.FreshReg()
				l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", eq, eqFn, ep, probe)
				l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, matchL, nextL)
				l.b.StartBlock(matchL)
				l.b.Emit("store i1 true, ptr %s", resSlot)
				l.b.Emit("br label %%%s", doneL)
				l.b.StartBlock(nextL)
				nextI := l.b.FreshReg()
				l.b.Emit("%s = add i64 %s, 1", nextI, iV)
				l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
				l.b.Emit("br label %%%s", headL)
				l.b.StartBlock(doneL)
				r := l.b.FreshReg()
				l.b.EmitLoad(ir.Load{Dst: r, Ty: "i1", Addr: resSlot})
				return value{reg: r, ty: "i1"}, true
			}
		}
		// Set membership: element passed as i64, i1 return.
		elem := slotKey(l.b, l.keyFor(args[1], ti))
		if tr, ok := l.emitTypedSeqBool("set_contains", setElem(ti), "ptr "+arg0, "i64 "+elem); ok {
			return value{reg: tr, ty: "i1"}, true
		}
		l.ensureExtern("@brava_rt_set_contains")
		r := l.b.FreshReg()
		l.b.Emit("%s = call i1 @brava_rt_set_contains(ptr %s, i64 %s)", r, arg0, elem)
		return value{reg: r, ty: "i1"}, true
	}
	if ti.Kind != check.TkCollection {
		return value{}, false
	}
	keyTy := ti.Key
	if keyTy == nil && len(ti.Params) >= 1 {
		keyTy = ti.Params[0]
	}
	rtName := "@brava_rt_coll_contains"
	keyArg := slotKey(l.b, l.keyFor(args[1], ti))
	keyPtr := l.b.FreshReg()
	if seqByContent(keyTy) {
		rtName = "@brava_rt_coll_contains_seq"
		// args[1] is already a ptr (Brava String) for string-keyed Maps.
		keyArg = coerce(l.b, args[1], "ptr")
		keyPtr = keyArg
	} else {
		l.b.Emit("%s = inttoptr i64 %s to ptr", keyPtr, keyArg)
	}
	eqArg := ""
	if eqFn, ok := l.collKeyEq(ti); ok {
		rtName = "@brava_rt_coll_contains_eq"
		eqArg = ", ptr " + eqFn
	}
	arg0 := coerce(l.b, args[0], "ptr")
	if rtName == "@brava_rt_coll_contains" {
		if tr, ok := l.emitTypedColl("coll_contains", "i1", ti, "ptr "+arg0, "ptr "+keyPtr); ok {
			return value{reg: tr, ty: "i1"}, true
		}
	}
	l.ensureExtern(rtName)
	r := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s%s)", r, rtName, arg0, keyPtr, eqArg)
	return value{reg: r, ty: "i1"}, true
}

// lowerSetAdd emits brava_rt_set_add (persistent) or
// brava_rt_set_add_inplace (mutable) for `add(s, e)` when the first
// argument's TypeOf resolves to TkSet. Returns (value, true) on
// match; (zero, false) otherwise so non-Set shapes (List append-as-
// add, etc.) fall through to the standard dispatch /
// notImplementedBuiltins panic chain. Finding #116 (persistent
// landing, sibling of #101); finding #138 (mutable disambiguation).
//
// The element argument is coerced to i64 â€” matching the seq-backed
// Set storage shape that set_merge / set_intersect / set_difference
// already use. Set(String) elements would lose byte-content equality
// here (each source-position literal allocates a fresh ptr); a
// `set_add_str` variant would mirror coll_merge_str when needed.
//
// Both overloads (collections_set.brava lines 65 and 88) share the
// `add` name. The type checker's overload resolver does not weigh
// param mutability, so on a tie source-order picks the persistent
// declaration regardless of whether args[0] is a mutable variable.
// Disambiguating here instead: if args[0] resolves to a mutable
// symbol (mutable local, mutable parameter), the mutable overload
// is the intended target â€” emit set_add_inplace. Otherwise emit
// the persistent set_add. Calling the persistent form against a
// mutable variable to capture a new set without mutating it would
// have been awkward anyway (the language idiom is to bind the
// fresh set with an immutable local first), and no test in the
// corpus exercises that shape today.
// lowerListPrepend emits List `prepend` (finding #160). It was
// unrouted in the call lowerer and folded to a null pointer, so the
// first downstream op segfaulted. The persistent form
// `prepend(s, e) -> List` reuses seq_insert_persistent(s, 0, e); the
// mutable form `prepend(mutable s, e)` calls seq_prepend_inplace.
// Persistent vs mutable is decided the same way lowerSetAdd /
// lowerCollRemove do it â€” by whether args[0] is a mutable variable.
// Returns (value, true) on match; (zero, false) otherwise.
func (l *lowerer) lowerListPrepend(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "prepend" {
		return value{}, false
	}
	if len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil || (ti.Kind != check.TkSequence && ti.Kind != check.TkClass) {
		return value{}, false
	}
	arg0 := coerce(l.b, args[0], "ptr")
	elem := slotEncode(l.b, args[1]) // bit-preserve a real element (#284)
	if tr, ok := l.emitTypedSeqPtr("seq_insert_persistent", listElem(ti), "ptr "+arg0, "i64 0", "i64 "+elem); ok {
		return value{reg: tr, ty: "ptr"}, true
	}
	l.ensureExtern("@brava_rt_seq_insert_persistent")
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_seq_insert_persistent(ptr %s, i64 0, i64 %s)", r, arg0, elem)
	return value{reg: r, ty: "ptr"}, true
}

// lowerListInsert emits List `insert` (finding #238), the 3-arg sibling
// of lowerListPrepend. The persistent form `insert(s, i, e) -> List`
// calls seq_insert_persistent(s, i, e); the mutable form
// `insert(mutable s, i, e)` calls seq_insert_inplace(s, i, e). Persistent
// vs mutable is decided by whether args[0] is a mutable variable, the
// same discriminator lowerListPrepend / lowerSeqAppendPersistent use.
// This supersedes the older retInfo-gated insert arm of
// lowerPersistentCollDispatch, which had no mutable path and folded the
// stub-typed (TkBad return) call to a null pointer. Returns
// (value, true) on match; (zero, false) otherwise.
func (l *lowerer) lowerListInsert(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "insert" {
		return value{}, false
	}
	// Both call forms reach here with args == [seq, index, elem]: the
	// method form `s.insert(i, e)` prepends the receiver to args, so the
	// layout matches the free-function `insert(s, i, e)`. The receiver
	// EXPRESSION, however, lives in x.Func.Object for a method call and
	// in x.Args[0] for a free call — pick the right one for the
	// seq-type and mutability discriminators.
	if len(args) < 3 {
		return value{}, false
	}
	recvExpr := listReceiverExpr(x)
	if recvExpr == nil {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[recvExpr]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil || (ti.Kind != check.TkSequence && ti.Kind != check.TkClass) {
		return value{}, false
	}
	arg0 := coerce(l.b, args[0], "ptr")
	// Finding #258 — the insert index is 1-based at the user surface
	// (`insert(s, 1, e)` puts e before the first element); the runtime
	// seq_insert_* helpers count 0-based slots to the left of the new
	// element. Convert once here, the single boundary, exactly as the
	// scalar `[]` lowering does. A user index must be a position of s,
	// 1..n (R-17-LIST-3: inserting at the end is append); it maps to the
	// runtime's 0..n-1, checked here since the runtime accepts n too.
	idx := l.subOneIndex(args[1])
	l.emitSeqPositionCheck(arg0, idx) // i in 1..count(s) (R-17-LIST-3)
	elem := slotEncode(l.b, args[2])  // bit-preserve a real element (#284)
	if tr, ok := l.emitTypedSeqPtr("seq_insert_persistent", l.listElemOfArg(x), "ptr "+arg0, "i64 "+idx, "i64 "+elem); ok {
		return value{reg: tr, ty: "ptr"}, true
	}
	l.ensureExtern("@brava_rt_seq_insert_persistent")
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_seq_insert_persistent(ptr %s, i64 %s, i64 %s)", r, arg0, idx, elem)
	return value{reg: r, ty: "ptr"}, true
}

// subOneIndex lowers the 1-based→0-based boundary conversion for a
// positional index argument (finding #258): it coerces the argument to
// i64 and subtracts 1, returning the fresh register holding the runtime
// (0-based) index. This is the single conversion layer the named index
// functions (`insert`, `remove`, `get`) share, mirroring the scalar `[]`
// lowering in expr.go. `seq_at` and the seq_* helpers remain the only
// 0-based primitives; user code never sees the bias.
func (l *lowerer) subOneIndex(arg value) string {
	idxUser := coerce(l.b, arg, "i64")
	idx := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, 1", idx, idxUser)
	return idx
}

// listReceiverExpr returns the source expression naming the collection a
// List op acts on, for either call form: x.Func.Object for a method call
// (`s.insert(...)`) or x.Args[0] for a free-function call
// (`insert(s, ...)`). Returns nil when neither is available. Used by the
// mutable-vs-persistent discriminators so the method form is handled the
// same as the free form (finding #238).
func listReceiverExpr(x *parse.CallExpr) parse.Expr {
	if m, ok := x.Func.(*parse.MemberExpr); ok {
		return m.Object
	}
	if len(x.Args) >= 1 {
		return x.Args[0].Value
	}
	return nil
}

// lowerListSort emits List `sort` (brief 85). It computes the comparator
// discriminant from the compile-time element type and emits a single call
// to the runtime kernel @brava_rt_seq_sort, which sorts the backing buffer
// in place with an adaptive stable merge (minrun insertion base + bottom-up
// merge) written in ordinary Brava. The kernel uses the memory intrinsics
// (load_i64/store_i64/ptr_add) and raw_* arithmetic â€” each lowers 1:1 to an
// LLVM instruction, so the hot loop has no per-element call. Returns
// (value, true) on match; (zero, false) for element kinds the kernel cannot
// order, which fall through. A delta/i128 element now sorts under kind 0
// (signed i64 on the stored slot), correct within the storable range (#248).
func (l *lowerer) lowerListSort(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "sort" && calleeName != "sort_minrun" {
		return value{}, false
	}
	if len(args) < 1 || len(x.Args) < 1 {
		return value{}, false
	}
	// An inline literal (`sort(List(Score(9), ...))`) carries the
	// unparameterised List type; its element type is the first element's
	// (finding #546).
	ti := l.argTypeForUnify(x.Args[0].Value)
	if ti == nil || ti.Kind != check.TkSequence {
		return value{}, false
	}
	seqReg := coerce(l.b, args[0], "ptr")
	// Persistent sort = clone + in-place kernel + return the clone; the
	// in-place form sorts the source buffer and returns the same handle.
	// The decision is the dead-value pass (transitionally OR'd with the
	// grandfathered mutable signal). sort_minrun (the verification hook
	// forcing the run length) is a sort: the same decision, so a shared
	// List is never sorted under another holder.
	target := l.emitCollCloneTI(value{reg: seqReg, ty: "ptr"}, ti).reg
	return l.emitSortKernel(calleeName, ti, target, args)
}

// emitSortKernel sorts the List target of type ti in place (stable,
// rationale 25): by the element type's `<` through the comparator kernel,
// else by the kind-dispatch kernel; sort_minrun forces the run length
// (args[1]). Shared by both paths (the OIR emitter decides in place or a
// copy at run time, D-RC-4).
func (l *lowerer) emitSortKernel(calleeName string, ti *check.TypeInfo, target string, args []value) (value, bool) {
	elemTI := setElemType(ti)
	// Finding #239 — a group / class element with its own `<` orders via
	// the comparator kernel: resolve the type's `<` and pass it as a
	// function pointer to @brava_rt_seq_sort_cmp, which calls it indirectly
	// per comparison. The kind-dispatch kernel below has no group/class arm.
	// sort_minrun is a kind-dispatch-only verification hook, so the
	// comparator path supports plain sort() only.
	// An unsigned wide element orders through its unsigned `<` (finding
	// #722), by the same comparator kernel.
	if elemTI != nil && (elemTI.Kind == check.TkGroup || elemTI.Kind == check.TkClass || check.IsWideUnsigned(elemTI)) {
		if calleeName != "sort" {
			return value{}, false
		}
		mangled, ok := l.groupLtMangled(elemTI)
		if !ok {
			return value{}, false
		}
		l.ensureExtern("@brava_rt_seq_sort_cmp")
		l.b.Emit("call void @brava_rt_seq_sort_cmp(ptr %s, ptr %s)", target, l.cmpClosure(mangled))
		return value{reg: target, ty: "ptr"}, true
	}
	if needsDeepLt(elemTI) && calleeName == "sort" {
		// a List of Lists of Lists of ..., of groups: the nested
		// lexicographic `<` (slotLtFn; R-17-LIST-9, #1620)
		if lt, ok := l.slotLtFn(elemTI); ok {
			l.ensureExtern("@brava_rt_seq_sort_cmp")
			l.b.Emit("call void @brava_rt_seq_sort_cmp(ptr %s, ptr %s)", target, l.cmpClosure(lt))
			return value{reg: target, ty: "ptr"}, true
		}
	}
	kind, ok := sortKeyKind(elemTI)
	if !ok {
		return value{}, false
	}
	// sort_minrun(s, run) — verification hook: forces the merge run length.
	if calleeName == "sort_minrun" {
		if len(args) < 2 {
			return value{}, false
		}
		runReg := coerce(l.b, args[1], "i64")
		l.ensureExtern("@brava_rt_seq_sort_minrun")
		l.b.Emit("call void @brava_rt_seq_sort_minrun(ptr %s, i64 %d, i64 %s)", target, kind, runReg)
		return value{reg: target, ty: "ptr"}, true
	}
	l.ensureExtern("@brava_rt_seq_sort")
	l.b.Emit("call void @brava_rt_seq_sort(ptr %s, i64 %d)", target, kind)
	return value{reg: target, ty: "ptr"}, true
}

// sortKeyKind maps a List element type to the seq_sort comparator
// discriminant: 0 integer scalar (inline icmp), 2 List-scalar (a String
// among them), 4 List-of-List (List(String) among them; both callback
// comparators), 5 Real64 (inline fcmp). Scalar/real compare call-free;
// pointer keys (2, 4) take a
// comparator call per comparison. delta/i128 and other kinds are
// unsupported (false → fall through).
func sortKeyKind(elemTI *check.TypeInfo) (int, bool) {
	if elemTI == nil {
		return 0, false
	}
	if isBoxedElem(elemTI) {
		// A wide range or a delta: the slots are boxes (slotEncode),
		// ordered by their signed 128-bit values (finding #514).
		return 6, true
	}
	if check.IsWord(elemTI) {
		return 7, true // unsigned 64-bit word values (finding #514)
	}
	switch check.AsList(elemTI).Kind {
	case check.TkSequence:
		elemTI = check.AsList(elemTI) // a String is a List(CodePoint)
		switch seqLtSuffix(setElemType(elemTI)) {
		case "_nested":
			return 4, true
		case "_word":
			return 8, true // finding #543
		case "_box":
			return 9, true
		}
		return 2, true
	case check.TkReal:
		return 5, true
	case check.TkIntegral, check.TkCountable, check.TkByte, check.TkEnum, check.TkRange, check.TkChar:
		// A CodePoint orders by its scalar (R-02-CODE-2).
		return 0, true
	}
	return 0, false
}

// collKeyEq returns the `==` of a group / class Set element or Map key
// (finding #401): those are stored as object pointers, so the i64 slot
// forms compare identity. ("", false) for any other element / key type.
func (l *lowerer) collKeyEq(ti *check.TypeInfo) (string, bool) {
	if ti == nil {
		return "", false
	}
	kt := collOrderKeyType(ti)
	if !slotByFn(kt) {
		return "", false
	}
	eq, ok := l.contentEqFn(kt)
	if !ok {
		return "", false
	}
	// Handed to a runtime kernel: a closure record (#322).
	return l.cmpClosure(eq), true
}

// collOrderKeyType returns a Set's element type or a Map's key type
// (nil when the type carries no parameters).
func collOrderKeyType(ti *check.TypeInfo) *check.TypeInfo {
	switch ti.Kind {
	case check.TkSet:
		return setElemType(ti)
	case check.TkCollection:
		if ti.Key != nil {
			return ti.Key
		}
		if len(ti.Params) >= 1 {
			return ti.Params[0]
		}
	}
	return nil
}

// mapKeyByFn reports whether the Maps of key type ti order their keys by
// the key type's `<` as a function value (coll order kind 31, held in the
// descriptor): a group, a class, a 128-bit key (a delta, a wide range) and
// a deeply nested List key, which no word compare orders.
func mapKeyByFn(ti *check.TypeInfo) bool {
	if keyByUserLt(ti) || slotByFn(ti) || needsDeepLt(ti) {
		return true
	}
	kind, ok := sortKeyKind(ti)
	return ok && (kind == 4 || kind == 6)
}

// mapKeyLt returns the closure record of the `<` of the by-function key
// type ti (mapKeyByFn).
func (l *lowerer) mapKeyLt(ti *check.TypeInfo) (string, bool) {
	var lt string
	var ok bool
	if keyByUserLt(ti) {
		lt, ok = l.groupLtMangled(ti)
	} else {
		lt, ok = l.slotLtFn(ti)
	}
	if !ok {
		return "", false
	}
	return l.cmpClosure(lt), true
}

// mapOrderWord is the key order word of a Map whose key type is ti: the
// key kind + 1 (sortKeyKind, or 32 for a by-function key, mapKeyByFn) that
// the runtime's ordered kernels (coll_put_ord, coll_find_ord, coll_settle
// ...) order, search and merge by; 0 when they do not serve the key type
// (no known order), which keeps the linear kernels and the eager
// emitAscendingOrder. The second result is the `<` closure of a
// by-function key.
func (l *lowerer) mapOrderWord(ti *check.TypeInfo) (int, string) {
	if ti == nil {
		return 0, ""
	}
	if mapKeyByFn(ti) {
		if clo, ok := l.mapKeyLt(ti); ok {
			return 32, clo
		}
		return 0, ""
	}
	kind, ok := sortKeyKind(ti)
	if !ok {
		return 0, ""
	}
	return kind + 1, ""
}

// orderedMap reports whether ti is a Map served by the ordered runtime
// kernels: its puts and removals keep the pairs in a main run and a
// log-structured tail the kernels read directly, and every other reader
// settles first.
func (l *lowerer) orderedMap(ti *check.TypeInfo) bool {
	ti = check.AsList(ti)
	if ti == nil || ti.Kind != check.TkCollection {
		return false
	}
	w, _ := l.mapOrderWord(collOrderKeyType(ti))
	return w > 0
}

// emitCollOrdered is the Map in reg with its pairs in ascending order, for
// a reader that walks them (finding #2091): reg itself, settled in place
// when it has no pending run or its holder is the only one, else a
// settled copy of the reader's own. A value another holder keeps is never
// written. emitCollOrderedDone gives the copy back after the walk.
func (l *lowerer) emitCollOrdered(reg string) string {
	l.ensureExtern("@brava_rt_coll_ordered")
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_coll_ordered(ptr %s)", reg)
	return r
}

// emitCollOrderedDone gives back the copy emitCollOrdered made of reg, if
// it made one.
func (l *lowerer) emitCollOrderedDone(reg, view string) {
	l.ensureExtern("@brava_rt_coll_ordered_done")
	l.emitRTCall("void @brava_rt_coll_ordered_done(ptr %s, ptr %s)", reg, view)
}

// emitCollOrderedOwned is emitCollOrdered as a reference of the caller's
// own, which its holder gives back like any other: an iterator's source.
func (l *lowerer) emitCollOrderedOwned(reg string) string {
	l.ensureExtern("@brava_rt_coll_ordered_owned")
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_coll_ordered_owned(ptr %s)", reg)
	return r
}

// emitCollSettleAny makes the Map in reg ascending (one run) in place,
// whatever its key type (a no-op with no pending run). Only the Map's
// last holder may call it, its release walk: a reader takes
// emitCollOrdered (finding #2091).
func (l *lowerer) emitCollSettleAny(reg string) {
	l.ensureExtern("@brava_rt_coll_settle")
	l.emitRTCall("void @brava_rt_coll_settle(ptr %s)", reg)
}

// emitAscendingOrderPut is emitAscendingOrder after a put: an ordered Map
// (orderedMap) needs nothing, its put kernel keeps the pairs in the two
// ascending runs every other reader settles.
func (l *lowerer) emitAscendingOrderPut(reg string, ti *check.TypeInfo) {
	if l.orderedMap(ti) {
		return
	}
	l.emitAscendingOrder(reg, ti)
}

// emitAscendingOrder restores the R-07-COLL-4 invariant on a Set or Map
// handle after an operation that may have added elements or keys: every
// Set and Map iterates in ascending order, independent of insertion
// history (finding #408). A Set sorts its element slots with the List.sort
// kernels; a Map sorts its (key, value) pairs by key with coll_sort. A
// group / class element or key orders by its derived `<` through the
// comparator channel. A type with no known order is left as stored.
func (l *lowerer) emitAscendingOrder(reg string, ti *check.TypeInfo) {
	if ti == nil {
		return
	}
	switch ti.Kind {
	case check.TkSet:
		elemTI := setElemType(ti)
		if elemTI != nil && keyByUserLt(elemTI) {
			// An unsigned 128-bit element orders by its unsigned value
			// (FX14: kind 6 compared the boxes signed).
			if lt, ok := l.groupLtMangled(elemTI); ok {
				l.ensureExtern("@brava_rt_seq_sort_cmp")
				l.b.Emit("call void @brava_rt_seq_sort_cmp(ptr %s, ptr %s)", reg, l.cmpClosure(lt))
			}
			return
		}
		if needsDeepLt(elemTI) {
			// a List of Lists of Lists, of groups: ordered by the nested
			// lexicographic `<` (slotLtFn, #1621)
			if lt, ok := l.slotLtFn(elemTI); ok {
				l.ensureExtern("@brava_rt_seq_sort_cmp")
				l.b.Emit("call void @brava_rt_seq_sort_cmp(ptr %s, ptr %s)", reg, l.cmpClosure(lt))
				return
			}
		}
		if kind, ok := sortKeyKind(elemTI); ok {
			l.ensureExtern("@brava_rt_seq_sort")
			l.b.Emit("call void @brava_rt_seq_sort(ptr %s, i64 %d)", reg, kind)
		}
	case check.TkCollection:
		keyTI := ti.Key
		if keyTI == nil && len(ti.Params) >= 1 {
			keyTI = ti.Params[0]
		}
		if l.orderedMap(ti) {
			// the ordered kernels' sort: settles the tail, then merge sorts
			// in O(n log n) (O(n) when the pairs already ascend)
			l.ensureExtern("@brava_rt_coll_sort_ord")
			l.emitRTCall("void @brava_rt_coll_sort_ord(ptr %s)", reg)
			return
		}
		if keyTI != nil && keyByUserLt(keyTI) {
			if lt, ok := l.groupLtMangled(keyTI); ok {
				l.ensureExtern("@brava_rt_coll_sort_cmp")
				l.b.Emit("call void @brava_rt_coll_sort_cmp(ptr %s, ptr %s)", reg, l.cmpClosure(lt))
			}
			return
		}
		if needsDeepLt(keyTI) {
			if lt, ok := l.slotLtFn(keyTI); ok {
				l.ensureExtern("@brava_rt_coll_sort_cmp")
				l.b.Emit("call void @brava_rt_coll_sort_cmp(ptr %s, ptr %s)", reg, l.cmpClosure(lt))
				return
			}
		}
		if kind, ok := sortKeyKind(keyTI); ok {
			l.ensureExtern("@brava_rt_coll_sort")
			l.b.Emit("call void @brava_rt_coll_sort(ptr %s, i64 %d)", reg, kind)
		}
	}
}

// lowerCollViews emits the Map view accessors `keys(m)` and
// `values(m)` (finding #156). Both were unrouted in the call lowerer
// and folded to a null pointer, so the first downstream op (count /
// iterate) dereferenced null and segfaulted. They route to
// brava_rt_coll_keys / brava_rt_coll_values, which collect the key /
// value slot of every (key, value) pair into a fresh seq (the shared
// List / Set backing). Returns (value, true) on match; (zero, false)
// otherwise so non-Map shapes fall through.
func (l *lowerer) lowerCollViews(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "keys" && calleeName != "values" {
		return value{}, false
	}
	if len(args) < 1 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil || ti.Kind != check.TkCollection {
		return value{}, false
	}
	rtName := "@brava_rt_coll_values"
	if calleeName == "keys" {
		rtName = "@brava_rt_coll_keys"
	}
	arg0 := coerce(l.b, args[0], "ptr")
	if tr, ok := l.emitTypedColl(strings.TrimPrefix(rtName, "@brava_rt_"), "ptr", ti, "ptr "+arg0); ok {
		return value{reg: tr, ty: "ptr"}, true
	}
	l.ensureExtern(rtName)
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s)", r, rtName, arg0)
	return value{reg: r, ty: "ptr"}, true
}

// setElemType returns the element TypeInfo of a Set TypeInfo. The
// resolver's instantiate() records the type argument in Params (not
// Elem) for parameterised collection types (Set(String) â†’ Params[0]),
// so check both. Finding #154.
func setElemType(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	if ti.Elem != nil {
		return ti.Elem
	}
	if len(ti.Params) >= 1 {
		return ti.Params[0]
	}
	return nil
}

func (l *lowerer) lowerSetAdd(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "add" {
		return value{}, false
	}
	if len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil || ti.Kind != check.TkSet {
		return value{}, false
	}
	return l.emitSetAddV(ti, args[0], args[1], false), true
}

// lowerCollPutPersistent emits brava_rt_coll_put_persistent[/_str]
// for `put(map, key, value)` when args[0] is an *immutable*
// TkCollection variable. Returns (value, true) on match;
// (zero, false) otherwise so the existing runtimeCalls["put"] ->
// brava_rt_coll_put (void, mutable) path continues to serve the
// mutable overload. Finding #143.
//
// The lowerer previously routed both overloads through the void
// mutable helper. The persistent caller's `result = put(m, k, v)`
// then assigned a void register / fall-through zero into the Map
// variable, segfaulting on the next access.
//
// Disambiguating persistent vs mutable here mirrors lowerSetAdd
// (finding #138): the type checker resolves `put` to the universe
// stub Symbol (universe.go::builtinFunctions includes "put") whose
// Decl is nil and whose arity scoring returns "unknown â€” auto-fit",
// short-circuiting the Map.put overload pool. cr.Overload[x] thus
// always points at the universe stub regardless of whether the
// caller wants the persistent or mutable shape. We instead read
// args[0]'s underlying Symbol.Mutable: an immutable variable
// indicates the persistent form (mutating it would violate Brava
// semantics anyway), and a mutable variable indicates the in-place
// shape (fall through to runtimeCalls coll_put). Same caveat as
// #138 â€” `m = put(mutable_m, k, v)` is unsupported (no corpus
// fixture exercises it); the right long-term fix is overload-
// resolution improvement in check/check.go.
func (l *lowerer) lowerCollPutPersistent(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "put" {
		return value{}, false
	}
	if len(args) < 3 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil || ti.Kind != check.TkCollection {
		return value{}, false
	}
	return l.emitCollPut(ti, args[0], args[1], args[2], false), true
}

// emitCollPut puts key k with value v into the Map m of type ti: in place
// on m's handle (the result is m) when inPlace, else into a copy (the
// result is the new handle). `put(m, k, v)` and `m[k] = v` (R-17-MAP-2)
// share it.
func (l *lowerer) emitCollPut(ti *check.TypeInfo, m, k, v value, inPlace bool) value {
	rel, ok := l.mapValueRelease(ti)
	if !ok {
		return l.emitCollPutRaw(ti, m, k, v, inPlace)
	}
	// R-15-WITH-24: a put over a present key of a Map whose values are
	// Releasable stores the new value, then releases the one it
	// replaced. The new value is owned by the map before the release
	// runs, so a panic of that release leaves no value without an owner.
	keyPtr, containsName, getName, eqArg := l.mapKeyLookup(ti, k)
	arg0 := coerce(l.b, m, "ptr")
	l.ensureExtern(containsName)
	l.ensureExtern(getName)
	pres := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s%s)", pres, containsName, arg0, keyPtr, eqArg)
	entryL := l.b.Block.Label
	getL := l.b.FreshLabel("put_old")
	joinL := l.b.FreshLabel("put_old_join")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", pres, getL, joinL)
	l.b.StartBlock(getL)
	raw := l.b.FreshReg()
	l.b.Emit("%s = call i64 %s(ptr %s, ptr %s%s)", raw, getName, arg0, keyPtr, eqArg)
	l.b.Emit("br label %%%s", joinL)
	l.b.StartBlock(joinL)
	old := l.b.FreshReg()
	l.b.Emit("%s = phi i64 [%s, %%%s], [0, %%%s]", old, raw, getL, entryL)
	res := l.emitCollPutRaw(ti, m, k, v, inPlace)
	relL := l.b.FreshLabel("put_release")
	doneL := l.b.FreshLabel("put_done")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", pres, relL, doneL)
	l.b.StartBlock(relL)
	oldPtr := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", oldPtr, old)
	l.emitRTCall("void %s(ptr %s)", rel.mangled, oldPtr)
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(doneL)
	return res
}

// mapValueRelease returns the release function of a Map type's value
// type when that type is a Releasable class with a declared release.
func (l *lowerer) mapValueRelease(ti *check.TypeInfo) (funcEntry, bool) {
	if ti == nil || ti.Kind != check.TkCollection {
		return funcEntry{}, false
	}
	vt := ti.Value
	if vt == nil && len(ti.Params) >= 2 {
		vt = ti.Params[1]
	}
	if vt == nil || vt.Kind != check.TkClass {
		return funcEntry{}, false
	}
	name := check.DisplayName(l.cr, vt)
	if name == "" {
		return funcEntry{}, false
	}
	return l.findReleaseFunc(name)
}

// mapKeyLookup encodes key k of a Map of type ti and names the matching
// contains / get runtime helpers (as lowerMapGet).
func (l *lowerer) mapKeyLookup(ti *check.TypeInfo, k value) (keyPtr, containsName, getName, eqArg string) {
	keyTy := ti.Key
	if keyTy == nil && len(ti.Params) >= 1 {
		keyTy = ti.Params[0]
	}
	containsName, getName = "@brava_rt_coll_contains", "@brava_rt_coll_get"
	if seqByContent(keyTy) {
		containsName, getName = "@brava_rt_coll_contains_seq", "@brava_rt_coll_get_seq"
		keyPtr = coerce(l.b, k, "ptr")
	} else {
		keyInt := slotKey(l.b, l.keyFor(k, ti))
		keyPtr = l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", keyPtr, keyInt)
	}
	if eqFn, ok := l.collKeyEq(ti); ok {
		containsName, getName = "@brava_rt_coll_contains_eq", "@brava_rt_coll_get_eq"
		eqArg = ", ptr " + eqFn
	}
	return
}

func (l *lowerer) emitCollPutRaw(ti *check.TypeInfo, m, k, v value, inPlace bool) value {
	keyTy := ti.Key
	if keyTy == nil && len(ti.Params) >= 1 {
		keyTy = ti.Params[0]
	}
	strKey := seqByContent(keyTy)
	var keyPtr string
	if strKey {
		keyPtr = coerce(l.b, k, "ptr")
	} else {
		keyInt := slotKey(l.b, l.keyFor(k, ti))
		keyPtr = l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", keyPtr, keyInt)
	}
	arg0 := coerce(l.b, m, "ptr")
	val := slotEncode(l.b, v) // bit-preserve a real value (#284)
	if eqFn, ok := l.collKeyEq(ti); ok {
		// #401: a group / class key replaces a content-equal key.
		if inPlace {
			l.ensureExtern("@brava_rt_coll_put_eq")
			l.b.Emit("call void @brava_rt_coll_put_eq(ptr %s, ptr %s, i64 %s, ptr %s)", arg0, keyPtr, val, eqFn)
			l.putDoneAt(value{reg: arg0, ty: "ptr"})
			l.emitAscendingOrderPut(arg0, ti)
			return value{reg: arg0, ty: "ptr"}
		}
		l.ensureExtern("@brava_rt_coll_put_persistent_eq")
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr @brava_rt_coll_put_persistent_eq(ptr %s, ptr %s, i64 %s, ptr %s)", r, arg0, keyPtr, val, eqFn)
		l.putDoneAt(value{reg: r, ty: "ptr"})
		l.emitAscendingOrderPut(r, ti)
		return value{reg: r, ty: "ptr"}
	}
	if inPlace {
		// In-place put: mutate the existing map, rebind the same handle.
		// The runtime coll_put helper takes (coll, key_ptr, val) for both
		// string and non-string keys (the key is always a ptr).
		// A String key compares by content (coll_put_str, finding #408).
		putName := "@brava_rt_coll_put"
		if strKey {
			putName = "@brava_rt_coll_put_seq"
		}
		if _, typed := l.emitTypedColl("coll_put", "void", ti, "ptr "+arg0, "ptr "+keyPtr, "i64 "+val); !typed {
			l.ensureExtern(putName)
			l.b.Emit("call void %s(ptr %s, ptr %s, i64 %s)", putName, arg0, keyPtr, val)
		}
		l.putDoneAt(value{reg: arg0, ty: "ptr"})
		l.emitAscendingOrderPut(arg0, ti)
		return value{reg: arg0, ty: "ptr"}
	}
	rtName := "@brava_rt_coll_put_persistent"
	if strKey {
		rtName = "@brava_rt_coll_put_persistent_seq"
	}
	r, typed := l.emitTypedColl("coll_put_persistent", "ptr", ti, "ptr "+arg0, "ptr "+keyPtr, "i64 "+val)
	if !typed {
		l.ensureExtern(rtName)
		r = l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(ptr %s, ptr %s, i64 %s)", r, rtName, arg0, keyPtr, val)
	}
	l.putDoneAt(value{reg: r, ty: "ptr"})
	l.emitAscendingOrderPut(r, ti)
	return value{reg: r, ty: "ptr"}
}

// putDoneAt runs the putDone hook once (r: the Map the put leaves).
func (l *lowerer) putDoneAt(r value) {
	if f := l.putDone; f != nil {
		l.putDone = nil
		f(r)
	}
}

// lowerCollRemove emits brava_rt_set_remove / coll_remove[/_str]
// (persistent) or the corresponding _inplace variants (mutable)
// for `remove(coll, key)` when args[0] is TkSet or TkCollection.
// Returns (value, true) on match; (zero, false) for TkSequence
// (List) and other shapes so the standard runtimeCalls dispatch
// (which routes "remove" to brava_rt_seq_remove for List's
// index-based shape) handles them. Finding #117 (persistent);
// finding #140 (mutable).
//
// Before this dispatch, remove(set, e) and remove(map, k) routed
// through the runtimeCalls["remove"] = seq_remove entry, which is
// position-based â€” passing an element value as the i64 index
// produced IndexOutOfRange for any value past the seq length.
// The new routes implement the Â§17.1.2 / Â§17.1.3 contract that
// remove of an absent element / key is a no-op (no panic, no
// count change).
//
// Mutable vs persistent disambiguation mirrors lowerSetAdd
// (finding #138): the type checker's overload resolver does not
// weigh param mutability, so on a tie the persistent declaration
// wins source order regardless of whether args[0] is a mutable
// variable. We instead consult `cr.Refs[args[0] as IdentExpr]`
// for the underlying Symbol.Mutable flag.
func (l *lowerer) lowerCollRemove(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "remove" {
		return value{}, false
	}
	if len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil {
		return value{}, false
	}
	return l.emitCollRemoveV(ti, args[0], args[1], false)
}

// lowerListGet emits the positional List `get(s, i)` accessor (finding
// #258), the safe 1-based sibling of the `[]` subscript: it returns
// `@Element` — the present element when i is in [1, count], NONE
// otherwise — converting the 1-based index to the runtime's 0-based
// `seq_at` once here. Fires only for a List (TkSequence) args[0]; the Map
// `get(map, key)` form is key-based and claimed earlier by lowerMapGet,
// so this arm must run after it. Returns (value, true) on a List get;
// (zero, false) otherwise. The box/ptr result shaping mirrors lowerMapGet.
func (l *lowerer) lowerListGet(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "get" {
		return value{}, false
	}
	if len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	// Inside package Collections a List is typed by the library's own
	// `class List(T)`; it is the built-in List (finding #822).
	ti = libView(ti)
	if !ok || ti == nil || ti.Kind != check.TkSequence {
		return value{}, false
	}
	arg0 := coerce(l.b, args[0], "ptr")
	idxUser := coerce(l.b, args[1], "i64")

	// `get` returns `@Element`. Derive that representation from the List's
	// element type rather than the call's resolved type: a scalar element
	// yields the inline box {i1, <elem>} (#236), a pointer-backed element
	// (String / group / class / nested List) yields a bare ptr (null ==
	// NONE). Building a synthetic @Element reuses ir.LLVMType's exact
	// box/ptr decision, and is robust to how the checker happens to type
	// the get call site (a bare List class method may not resolve to
	// @Element for a consumer — finding #262 — leaving TypeOf[x] as the
	// element rather than the reference).
	refTy := check.OptionalOf(setElemType(ti))
	resultTy := ir.LLVMType(refTy)
	isBox := strings.HasPrefix(resultTy, "{i1,")

	lenR := l.seqCount(arg0)
	ge1 := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i64 %s, 1", ge1, idxUser)
	lele := l.b.FreshReg()
	l.b.Emit("%s = icmp sle i64 %s, %s", lele, idxUser, lenR)
	pres := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", pres, ge1, lele)
	presentL := l.b.FreshLabel("lget_present")
	absentL := l.b.FreshLabel("lget_absent")
	joinL := l.b.FreshLabel("lget_join")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", pres, presentL, absentL)

	// Present: read seq_at(arg0, i-1) and shape it to the @Element repr.
	l.b.StartBlock(presentL)
	idx0 := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, 1", idx0, idxUser)
	raw := l.seqAt(arg0, idx0)
	var presentVal, noneVal string
	switch {
	case isBox && isOptElem(setElemType(ti)):
		// A List of optional elements: the slot holds the box of the
		// element's own option, which is the result (R-08-MAP_OPT-1).
		presentVal = slotDecode(l.b, raw, resultTy).reg
	case isBox:
		payloadTy := resultTy[len("{i1, ") : len(resultTy)-1]
		payload := slotDecode(l.b, raw, payloadTy).reg // bit-preserve a real value (#284)
		boxP := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s zeroinitializer, i1 true, 0", boxP, resultTy)
		boxPV := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s %s, %s %s, 1", boxPV, resultTy, boxP, payloadTy, payload)
		presentVal = boxPV
	case resultTy == "ptr":
		pv := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", pv, raw)
		presentVal = pv
	default:
		presentVal = slotDecode(l.b, raw, resultTy).reg // bit-preserve a real value (#284)
	}
	presentPred := l.b.Block.Label
	l.b.Emit("br label %%%s", joinL)

	// Absent: synthesise NONE in the result representation.
	l.b.StartBlock(absentL)
	switch {
	case isBox:
		boxN := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s zeroinitializer, i1 false, 0", boxN, resultTy)
		noneVal = boxN
	case resultTy == "ptr":
		noneVal = "null"
	default:
		noneVal = "0"
	}
	absentPred := l.b.Block.Label
	l.b.Emit("br label %%%s", joinL)

	l.b.StartBlock(joinL)
	res := l.b.FreshReg()
	l.b.Emit("%s = phi %s [%s, %%%s], [%s, %%%s]",
		res, resultTy, presentVal, presentPred, noneVal, absentPred)
	return value{reg: res, ty: resultTy}, true
}

// lowerListIndexOf emits List `index_of(s, e)` (finding #258): the
// 1-based position of the first element equal to e, or NONE when absent.
// The runtime seq_index_of[/_str] returns a 1-based position or 0 (not
// found); this arm maps the 0 sentinel to NONE and a non-zero position to
// a present @Count box. String elements compare by byte content via the
// _str variant. Fires only for a List (TkSequence) args[0].
func (l *lowerer) lowerListIndexOf(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "index_of" {
		return value{}, false
	}
	if len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil || ti.Kind != check.TkSequence {
		return value{}, false
	}
	arg0 := coerce(l.b, args[0], "ptr")
	var pos string
	if elemTy := setElemType(ti); seqByContent(elemTy) {
		l.ensureExtern("@brava_rt_seq_index_of_nested")
		target := coerce(l.b, args[1], "ptr")
		pos = l.b.FreshReg()
		l.b.Emit("%s = call i64 @brava_rt_seq_index_of_nested(ptr %s, ptr %s)", pos, arg0, target)
	} else if slotByFn(elemTy) {
		// A 128-bit element (finding #514) or an optional one (finding
		// #1005): compare the boxed values; a group or class element by
		// its `==` (FX7 sweep: it compared the object pointers).
		eqFn, _ := l.contentEqFn(elemTy)
		probe := l.toSlotForm(args[1], elemTy)
		pos = l.emitSeqIndexOfEq(arg0, coerce(l.b, probe, "ptr"), eqFn)
	} else {
		l.ensureExtern("@brava_rt_seq_index_of")
		target := coerce(l.b, args[1], "i64")
		pos = l.b.FreshReg()
		l.b.Emit("%s = call i64 @brava_rt_seq_index_of(ptr %s, i64 %s)", pos, arg0, target)
	}
	resultTy := "{i1, i64}"
	if rti, ok := l.cr.TypeOf[x]; ok && rti != nil && rti.Kind != check.TkBad {
		resultTy = ir.LLVMType(rti)
	}
	found := l.b.FreshReg()
	l.b.Emit("%s = icmp ne i64 %s, 0", found, pos)
	presentL := l.b.FreshLabel("idxof_present")
	absentL := l.b.FreshLabel("idxof_absent")
	joinL := l.b.FreshLabel("idxof_join")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", found, presentL, absentL)

	l.b.StartBlock(presentL)
	boxP := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s zeroinitializer, i1 true, 0", boxP, resultTy)
	boxPV := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s %s, i64 %s, 1", boxPV, resultTy, boxP, pos)
	presentPred := l.b.Block.Label
	l.b.Emit("br label %%%s", joinL)

	l.b.StartBlock(absentL)
	boxN := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s zeroinitializer, i1 false, 0", boxN, resultTy)
	absentPred := l.b.Block.Label
	l.b.Emit("br label %%%s", joinL)

	l.b.StartBlock(joinL)
	res := l.b.FreshReg()
	l.b.Emit("%s = phi %s [%s, %%%s], [%s, %%%s]", res, resultTy, boxPV, presentPred, boxN, absentPred)
	return value{reg: res, ty: resultTy}, true
}

// lowerListRemove emits List `remove(s, i)` (finding #258), the positional
// sibling of lowerListInsert. The 1-based index is converted once here.
// The in-place form (dead source, `s = remove(s, i)`) shifts in place via
// seq_remove and rebinds the same handle (its i64 removed-value return is
// discarded); the persistent form returns a fresh List via
// seq_remove_persistent. Fires only for a List (TkSequence/TkClass);
// Set/Map remove is key-based and claimed earlier by lowerCollRemove.
func (l *lowerer) lowerListRemove(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "remove" {
		return value{}, false
	}
	if len(args) < 2 {
		return value{}, false
	}
	recvExpr := listReceiverExpr(x)
	if recvExpr == nil {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[recvExpr]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil || (ti.Kind != check.TkSequence && ti.Kind != check.TkClass) {
		return value{}, false
	}
	arg0 := coerce(l.b, args[0], "ptr")
	return l.emitListRemoveV(ti, value{reg: arg0, ty: "ptr"}, args[1], false), true
}

// emitListRemoveV removes the element at the 1-based position pos of the
// List coll of type ti: in place when inPlace (the runtime gives back the
// removed slot's reference), else into a new List (the result). Shared
// by both paths.
func (l *lowerer) emitListRemoveV(ti *check.TypeInfo, coll, pos value, inPlace bool) value {
	arg0 := coerce(l.b, coll, "ptr")
	idx := l.subOneIndex(pos)
	if inPlace {
		if _, ok := l.emitTypedSeqI64("seq_remove", listElem(ti), "ptr "+arg0, "i64 "+idx); !ok {
			l.ensureExtern("@brava_rt_seq_remove")
			discard := l.b.FreshReg()
			l.b.Emit("%s = call i64 @brava_rt_seq_remove(ptr %s, i64 %s)", discard, arg0, idx)
		}
		return value{reg: arg0, ty: "ptr"}
	}
	if tr, ok := l.emitTypedSeqPtr("seq_remove_persistent", listElem(ti), "ptr "+arg0, "i64 "+idx); ok {
		return value{reg: tr, ty: "ptr"}
	}
	l.ensureExtern("@brava_rt_seq_remove_persistent")
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_seq_remove_persistent(ptr %s, i64 %s)", r, arg0, idx)
	return value{reg: r, ty: "ptr"}
}

// lowerCollClear emits `clear(c)` for a List/Set/Map. The single value-
// returning form (BRIEF 241-4) returns an empty collection: in-place
// (dead-value pass or transitional mutable signal) resets the existing
// buffer to length 0 via brava_rt_seq_clear and rebinds the same handle;
// persistent returns a fresh empty seq via brava_rt_seq_new(). Returns
// (value, true) on a recognised collection receiver; (zero, false)
// otherwise so non-collection `clear` callees fall through.
func (l *lowerer) lowerCollClear(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "clear" {
		return value{}, false
	}
	if len(args) < 1 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil {
		return value{}, false
	}
	switch ti.Kind {
	case check.TkSequence, check.TkSet, check.TkCollection:
		// recognised
	default:
		return value{}, false
	}
	arg0 := coerce(l.b, args[0], "ptr")
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_seq_new_like(ptr %s)", arg0)
	return value{reg: r, ty: "ptr"}, true
}

// lowerCollectionCount intercepts the free-function `count(c)` over a
// built-in collection *before* the overload / ordinary dispatch routes
// it to the Query stdlib `@brava_Query_count`. `use Query` binds the
// bare name `count` as a resolved overload (cr.Overload[x] is set), so
// lowerCallOverload would otherwise win over the lowerMapCount /
// runtimeCalls fallbacks in lowerCallOrdinary. Routing List / Set to
// brava_rt_seq_length (and Map to half that) here mirrors the way
// `first` / `last` already resolve to runtime helpers, and fixes the
// whereâ†’to_listâ†’count path. Finding #123 M3.
func (l *lowerer) lowerCollectionCount(x *parse.CallExpr) (value, bool) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "count" || len(x.Args) != 1 {
		return value{}, false
	}
	// A range value's count (R-09-RANGE-2, finding #1075).
	if a := x.Args[0].Value; l.isRangeValueExpr(a) && !l.isTypeRangeAttr(a) {
		return l.rangeCount(l.rangeBoundsOf(a)), true
	}
	fam := l.argCollectionFamily(x.Args[0].Value)
	if fam == "" {
		return value{}, false
	}
	argv := l.lowerExprV(x.Args[0].Value)
	arg0 := coerce(l.b, argv, "ptr")
	r := l.seqCount(arg0)
	if fam == "map" {
		half := l.b.FreshReg()
		l.b.Emit("%s = sdiv i64 %s, 2", half, r)
		return value{reg: half, ty: "i64"}, true
	}
	return value{reg: r, ty: "i64"}, true
}

// lowerCollIsEmpty lowers `c.is_empty()` / `is_empty(c)` over a
// built-in collection (List / Set / Map) to `count(c) == 0`. The
// built-in collection classes are skipped wholesale by
// registerExternClassMethods (isBuiltinDispatchedClass), so the real
// `is_empty` body in standard_source (`return count(c) == 0`) never
// registers in knownFuncs; without this arm the call folds to the
// unknown-function placeholder (finding #289 cluster A4). The length
// test is identical for every family — a collection is empty iff its
// backing seq length is zero (the Map 2-slots-per-entry doubling does
// not change the == 0 test), so no per-family halving is needed.
func (l *lowerer) lowerCollIsEmpty(x *parse.CallExpr) (value, bool) {
	var recvExpr parse.Expr
	switch fn := x.Func.(type) {
	case *parse.MemberExpr:
		if fn.Member.Name != "is_empty" || len(x.Args) != 0 {
			return value{}, false
		}
		recvExpr = fn.Object
	case *parse.IdentExpr:
		if fn.Name.Name != "is_empty" || len(x.Args) != 1 {
			return value{}, false
		}
		recvExpr = x.Args[0].Value
	default:
		return value{}, false
	}
	// Only a built-in collection receiver is handled here; a String
	// (StringOps.is_empty) or user type returns "" and falls through to
	// its own registered dispatch.
	if l.argCollectionFamily(recvExpr) == "" {
		return value{}, false
	}
	argv := l.lowerExprV(recvExpr)
	arg0 := coerce(l.b, argv, "ptr")
	n := l.seqCount(arg0)
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 0", cmp, n)
	return value{reg: cmp, ty: "i1"}, true
}

// lowerCollFill lowers the collection factory methods
// `List(T).fill(count, value)` and `Map(K, V).fill(value)` (§7.8.3).
// The receiver is a *type* instantiation (`List(Score)` /
// `Map(Priority, String)`), not a value, so dispatch is by the call's
// result type: TkSequence → List, TkCollection → Map. `fill` has no
// stdlib body (only a doc signature in collections_list/map.brava), so
// without this arm the call folds to the unknown-function placeholder
// (finding #289 cluster A4).
//
// List.fill replicates v `count` times via the runtime loop primitive
// brava_rt_seq_fill. Map.fill maps every key in K's static discrete
// range to v; the range is compile-time-known (the spec requires a
// discrete key type with a statically known range), so the per-key
// brava_rt_coll_put calls are unrolled — all keys share the single
// slot-encoded value register (fill = same value for every key).
func (l *lowerer) lowerCollFill(x *parse.CallExpr) (value, bool) {
	me, ok := x.Func.(*parse.MemberExpr)
	if !ok || me.Member.Name != "fill" {
		return value{}, false
	}
	// Dispatch on the *receiver* type (`List(Score)` / `Map(Priority,
	// String)`): `fill` is unknown to the checker, so the call's own
	// TypeOf is TkBad — but the receiver type instantiation is fully
	// resolved and carries the element / key-value shape.
	recvTy := l.fillReceiver(me.Object) // `List(T)` of a generic body's instance included
	recvTy = check.AsList(recvTy)       // a String is a List(CodePoint)
	if recvTy == nil {
		return value{}, false
	}
	switch recvTy.Kind {
	case check.TkSequence, check.TkSet:
		if len(x.Args) != 2 {
			return value{}, false
		}
		cnt := coerce(l.b, l.lowerExprV(x.Args[0].Value), "i64")
		val := slotEncode(l.b, l.lowerExprV(x.Args[1].Value))
		if listSlotTag(recvTy) == check.SlotTagWord {
			if tr, ok := l.emitTypedSeqPtr("seq_fill", listElem(recvTy), "i64 "+cnt, "i64 "+val); ok {
				return value{reg: tr, ty: "ptr"}, true
			}
		}
		// The List's every slot takes its reference to v, and v, moved
		// in, gives back its own (the runtime, by the List's record).
		d := l.collDescriptor(recvTy)
		if d == "" {
			d = l.collDescriptorOf(check.TkSequence, l.litElemType(x.Args[1].Value))
		}
		desc := fmt.Sprintf("%d", storeKindCollection)
		if d != "" {
			desc = "ptrtoint (ptr " + d + " to i64)"
		}
		l.ensureExtern("@brava_rt_seq_fill_desc")
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr @brava_rt_seq_fill_desc(i64 %s, i64 %s, i64 %s)", r, desc, cnt, val)
		return value{reg: r, ty: "ptr"}, true
	case check.TkCollection:
		if len(x.Args) != 1 {
			return value{}, false
		}
		// The receiver's TypeInfo does not carry Key/Value for a bare
		// `Map(K, V)` instantiation, so read the key type from the
		// receiver expression's first type argument (`Map(Priority,
		// String)` → `Priority` → its SymType).
		keyTy := recvTy.Key
		if keyTy == nil && len(recvTy.Params) >= 1 {
			keyTy = recvTy.Params[0]
		}
		if keyTy == nil {
			keyTy = l.mapKeyTypeFromReceiver(me.Object)
		}
		lo, hi, ok := discreteKeyRange(keyTy)
		if !ok {
			return value{}, false
		}
		val := slotEncode(l.b, l.lowerExprV(x.Args[0].Value))
		obj := l.b.FreshReg()
		if d := l.collDescriptor(recvTy); d != "" {
			l.emitSeqNewDesc(obj, d)
		} else {
			// A `Map(K, V)` receiver names its parts by expression only.
			valTy := l.exprTypeInfo(x.Args[0].Value)
			if len(recvTy.Params) >= 2 && recvTy.Params[1] != nil {
				valTy = recvTy.Params[1]
			}
			l.emitSeqNewDesc(obj, l.collDescriptorOf(check.TkCollection, keyTy, valTy))
		}
		for k := lo; k <= hi; k++ {
			kp := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %d to ptr", kp, k)
			l.emitRTCall("void @brava_rt_coll_put(ptr %s, ptr %s, i64 %s)", obj, kp, val)
		}
		// Every value slot takes its reference to the one value, which,
		// moved in, gives back its own (by the Map's record).
		l.ensureExtern("@brava_rt_seq_dup_all")
		l.ensureExtern("@brava_rt_seq_drop_slot")
		l.emitRTCall("void @brava_rt_seq_dup_all(ptr %s)", obj)
		l.emitRTCall("void @brava_rt_seq_drop_slot(ptr %s, i64 1, i64 %s)", obj, val)
		return value{reg: obj, ty: "ptr"}, true
	}
	return value{}, false
}

// mapKeyTypeFromReceiver extracts the Map key TypeInfo from the
// receiver type-instantiation expression `Map(K, V)`: its first
// argument is the key type name, resolving to a SymType whose .Type is
// the key TypeInfo. Used because a bare `Map(K, V)` receiver's TypeInfo
// does not populate Key/Value.
func (l *lowerer) mapKeyTypeFromReceiver(obj parse.Expr) *check.TypeInfo {
	rc, ok := obj.(*parse.CallExpr)
	if !ok || len(rc.Args) < 1 {
		return nil
	}
	id, ok := rc.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	if sym, ok := l.cr.Refs[id]; ok && sym != nil && sym.Kind == check.SymType {
		return sym.Type
	}
	return nil
}

// discreteKeyRange returns the inclusive [lo, hi] ordinal range of a
// statically-known discrete Map key type: a bounded integer subrange
// (TkRange) by its declared bounds, or an enum by its 0-based ordinal
// span. Returns false for any other key type (Map.fill then folds
// rather than emitting an unbounded or ill-defined enumeration).
func discreteKeyRange(t *check.TypeInfo) (int64, int64, bool) {
	if t == nil {
		return 0, 0, false
	}
	switch t.Kind {
	case check.TkRange:
		return t.Low, t.High, true
	case check.TkEnum:
		return 0, int64(len(t.EnumNames)) - 1, true
	}
	return 0, 0, false
}

// lowerMapCount intercepts `count(c)` over a built-in collection.
//
// For a Map (TkCollection) the underlying coll seq holds two slots per
// entry (key, value), so brava_rt_seq_length over-counts by 2Ã— â€” the
// length is halved (finding #118).
//
// For a List (TkSequence) or Set (TkSet) the runtime length is the
// element count directly. This arm exists because `use Query` binds
// the bare name `count` to the Query stdlib symbol `@brava_Query_count`,
// which wins the knownFuncs dispatch over the runtimeCalls["count"] =
// brava_rt_seq_length fallback. Intercepting here (before the knownFuncs
// resolution) routes List/Set counts straight to the runtime helper,
// the way `first` / `last` already resolve â€” fixing the
// whereâ†’to_listâ†’count path. Finding #123 M3.
//
// Targets whose argument type is neither a built-in collection fall
// through to the generic dispatch with unchanged behaviour.
// (lowerMapCount deleted 2026-06-10: shadowed dead code — every
// collection-family `count(c)` is claimed by lowerCollectionCount at
// the top of lowerCall via the same argCollectionFamily classifier,
// so this function could never fire.)

// argCollectionFamily classifies a `count(arg)` argument as a built-in
// collection family: "map" (Map â€” 2 seq slots per entry), "seq" (List
// or Set â€” one slot per element), or "" (not a built-in collection).
//
// The classification is resolved in three tiers because the checker's
// TypeInfo population is patchy for parametric collection bindings
// (the TypedVarDecl annotation `List(Score)` often leaves cr.TypeOf and
// even the bound symbol's Type as TkBad â€” the same gap receiverElemInfo
// works around for DSL receivers): (1) the expression's resolved
// TypeOf, (2) the bound symbol's declared Type, (3) the AST type
// annotation's base name (List / Set / Map). Finding #123 M3.
func (l *lowerer) argCollectionFamily(e parse.Expr) string {
	if l.toSetType(e) != nil {
		return "seq" // `xs.to_set()`: the Set lowerToSet builds (R-17-QUERY-30)
	}
	classify := func(ti *check.TypeInfo) string {
		if ti == nil {
			return ""
		}
		switch check.AsList(ti).Kind { // a String is a List(CodePoint)
		case check.TkCollection:
			return "map"
		case check.TkSequence, check.TkSet:
			return "seq"
		}
		return ""
	}
	if ti, ok := l.cr.TypeOf[e]; ok {
		if fam := classify(ti); fam != "" {
			return fam
		}
	}
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return ""
	}
	sym, ok := l.cr.Refs[id]
	if !ok || sym == nil {
		return ""
	}
	if fam := classify(sym.Type); fam != "" {
		return fam
	}
	// Tier 3: the spelled-out type annotation base name.
	var te parse.TypeExpr
	switch d := sym.Decl.(type) {
	case *parse.TypedVarDecl:
		te = d.Typ
	case *parse.MutableVarDecl:
		te = d.Typ
	}
	pt, ok := te.(*parse.ParamType)
	if !ok {
		return ""
	}
	nt, ok := pt.Base.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return ""
	}
	switch nt.Name[len(nt.Name)-1].Name {
	case "List", "Set":
		return "seq"
	case "Map":
		return "map"
	}
	return ""
}

// lowerSeqAppendPersistent dispatches the persistent `append(s, e)`
// overload (returns List(Element)) to @brava_rt_seq_append_persistent,
// which clones the source before applying the mutable seq_append.
// The void-returning mutable form (`append(mutable s, e)`) is left
// for the standard runtimeCalls["append"] = @brava_rt_seq_append
// dispatch. Discrimination key: the first argument is NOT a mutable
// variable (see firstArgIsMutableVar).
//
// Closes finding #141 (sibling of #142 insert, #143 put).
func (l *lowerer) lowerSeqAppendPersistent(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "append" {
		return value{}, false
	}
	if len(args) != 2 {
		return value{}, false
	}
	// Discriminator (finding #141): the mutable overload's parameter
	// is declared `mutable s`; calling it with a non-mutable variable
	// (or any non-IdentExpr first argument like a function-call
	// result) cannot match the mutable form, so the persistent
	// overload is the only resolution. When the first argument IS
	// a mutable variable, both forms are syntactically applicable;
	// we default to the mutable runtime call (seq_append) in that
	// case, matching the spec's `mutable s` intent â€” the user took
	// the trouble to declare `working` as mutable and call append
	// on it as a statement.
	//
	// cr.Overload and cr.TypeOf are not reliable discriminators here
	// because the resolver picks the same Symbol for both overloads
	// (the picked Symbol's Decl is nil, mirroring stdlib-body-less
	// extern shape â€” see extern.go:116) and the call expression's
	// resolved type is left TkBad.
	arg0 := coerce(l.b, args[0], "ptr")
	arg1 := slotEncode(l.b, args[1]) // bit-preserve a real element (#284)
	if tr, ok := l.emitTypedSeqPtr("seq_append_persistent", l.listElemOfArg(x), "ptr "+arg0, "i64 "+arg1); ok {
		return value{reg: tr, ty: "ptr"}, true
	}
	l.ensureExtern("@brava_rt_seq_append_persistent")
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", r, arg0, arg1)
	return value{reg: r, ty: "ptr"}, true
}

// lowerSetMapCombiner emits the type-aware runtime call for merge,
// intersect, and difference. Returns (value, true) when the call site
// matches one of the supported shapes; (zero, false) otherwise so the
// caller falls through to the standard knownFuncs / runtimeCalls
// dispatch chain. Finding #101.
//
// Supported shapes:
//   - merge|intersect|difference(a: Set, b: Set) -> Set
//   - merge(a: Map(K, V), b: Map(K, V))          -> Map(K, V)
//     (key comparison: seq_eq when K is a List of words, i64 otherwise)
//   - merge(a: List(E), b: List(E))              -> List(E)
//     (concatenation; finding #149)
//
// The first argument's TypeOf entry decides Set vs Map vs List; the
// args have already been lowered by the caller and need only coercion
// to ptr before the call.
func (l *lowerer) lowerSetMapCombiner(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "merge" && calleeName != "intersect" && calleeName != "difference" {
		return value{}, false
	}
	if len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	ti, ok := l.cr.TypeOf[x.Args[0].Value]
	ti = check.AsList(ti) // a String is a List(CodePoint)
	if !ok || ti == nil {
		return value{}, false
	}
	var rtName string
	switch ti.Kind {
	case check.TkSequence:
		// List merge is concatenation (Â§17.1). intersect / difference
		// are Set-only; let those fall through to the standard dispatch
		// for a diagnostic. Finding #149.
		if calleeName != "merge" {
			return value{}, false
		}
		rtName = "@brava_rt_seq_concat"
	case check.TkSet:
		switch calleeName {
		case "merge":
			rtName = "@brava_rt_set_merge"
		case "intersect":
			rtName = "@brava_rt_set_intersect"
		case "difference":
			rtName = "@brava_rt_set_difference"
		}
	case check.TkCollection:
		// intersect / difference are not defined on Map; let the
		// standard dispatch chain handle the diagnostic.
		if calleeName != "merge" {
			return value{}, false
		}
		// Mirror the key-type discovery the Map subscript path uses
		// (expr.go::lowerExprV at the TkCollection arm): instantiated
		// generics store the type args on Params, not Key/Value.
		keyTy := ti.Key
		if keyTy == nil && len(ti.Params) >= 1 {
			keyTy = ti.Params[0]
		}
		if seqByContent(keyTy) {
			rtName = "@brava_rt_coll_merge_seq"
		} else {
			rtName = "@brava_rt_coll_merge"
		}
	default:
		return value{}, false
	}
	if rtName == "" {
		return value{}, false
	}
	// #401: group / class elements and keys merge by content; #930: a
	// Set's intersect and difference compare by content alike.
	eqArg := ""
	if eqFn, ok := l.combinerEq(x, ti, calleeName); ok {
		if ti.Kind == check.TkSet {
			rtName = map[string]string{"merge": "@brava_rt_set_merge_eq", "intersect": "@brava_rt_set_intersect_eq",
				"difference": "@brava_rt_set_difference_eq"}[calleeName]
		} else {
			rtName = "@brava_rt_coll_merge_eq"
		}
		eqArg = ", ptr " + eqFn
	}
	arg0 := coerce(l.b, args[0], "ptr")
	arg1 := coerce(l.b, args[1], "ptr")
	var r string
	if tr, ok := l.emitTypedSeqPtr("seq_concat", listElem(ti), "ptr "+arg0, "ptr "+arg1); ok && rtName == "@brava_rt_seq_concat" {
		r = tr
	} else if tr, ok := l.emitTypedColl("coll_merge", "ptr", ti, "ptr "+arg0, "ptr "+arg1); ok && rtName == "@brava_rt_coll_merge" {
		r = tr
	} else {
		l.ensureExtern(rtName)
		r = l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(ptr %s, ptr %s%s)", r, rtName, arg0, arg1, eqArg)
	}
	if calleeName == "merge" {
		// An inline literal argument (`merge(Map(3 = 1), m)`) can carry
		// the unparameterised universe type; the call's own type then
		// supplies the element / key type.
		orderTI := ti
		if rti, ok := l.cr.TypeOf[x]; ok && rti != nil && check.AsList(rti).Kind == ti.Kind && collOrderKeyType(ti) == nil {
			orderTI = rti
		}
		l.emitAscendingOrder(r, orderTI)
	}
	return value{reg: r, ty: "ptr"}, true
}

// combinerEq is the equality a Set's merge, intersect or difference, or a
// Map's merge, x (its first operand of type ti) compares elements or keys
// by when no word compare does: the type's `==` (#401, #930), a String
// element's content (seq_eq). False for a word compare (a Map's String
// key: by content, coll_merge_seq).
func (l *lowerer) combinerEq(x *parse.CallExpr, ti *check.TypeInfo, calleeName string) (string, bool) {
	if ti.Kind != check.TkSet && (calleeName != "merge" || ti.Kind != check.TkCollection) {
		return "", false
	}
	eqTI := ti
	if collOrderKeyType(ti) == nil {
		if rti, ok := l.cr.TypeOf[x]; ok && rti != nil && check.AsList(rti).Kind == ti.Kind {
			eqTI = rti
		}
	}
	eqFn, ok := l.collKeyEq(eqTI)
	if et := collOrderKeyType(eqTI); !ok && ti.Kind == check.TkSet && seqByContent(et) {
		// A String element compares by its code points (#930).
		l.ensureExtern("@brava_rt_seq_eq")
		eqFn, ok = l.cmpClosure("@brava_rt_seq_eq"), true
	}
	return eqFn, ok
}

// combinerInPlace emits `a = merge(a, b)`, `a = intersect(a, b)` or
// `a = difference(a, b)` (x, of type ti) on the collection a its holder
// holds alone (the D-RC-4 test made, rebindUpdate): a List's merge extends
// a (seq_extend), a Set's or Map's runs the in-place kernel of the
// persistent one's comparison (runtime collections.brava, finding #2271),
// a merge ordering the result as the persistent one does; only for a
// shape combinerInPlaceOK accepts.
func (l *lowerer) combinerInPlace(x *parse.CallExpr, calleeName string, ti *check.TypeInfo, a, b value) {
	if !l.combinerInPlaceOK(x, calleeName, ti) {
		panic("lower: combinerInPlace of a shape with no in-place kernel")
	}
	ti = check.AsList(ti)
	arg0, arg1 := coerce(l.b, a, "ptr"), coerce(l.b, b, "ptr")
	switch ti.Kind {
	case check.TkSequence:
		l.emitRTCall("void @brava_rt_seq_extend(ptr %s, ptr %s)", arg0, arg1)
	case check.TkSet, check.TkCollection:
		by, eqFn := 0, "null"
		if fn, ok := l.combinerEq(x, ti, calleeName); ok {
			by, eqFn = 2, fn
		} else if ti.Kind == check.TkCollection && seqByContent(collKeyType(ti)) {
			by = 1
		}
		switch {
		case ti.Kind == check.TkCollection:
			l.ensureExtern("@brava_rt_coll_merge_inplace")
			l.b.Emit("call void @brava_rt_coll_merge_inplace(ptr %s, ptr %s, i64 %d, ptr %s)", arg0, arg1, by, eqFn)
		case calleeName == "merge":
			l.ensureExtern("@brava_rt_set_merge_inplace")
			l.b.Emit("call void @brava_rt_set_merge_inplace(ptr %s, ptr %s, i64 %d, ptr %s)", arg0, arg1, by, eqFn)
		default:
			keep := map[string]int{"intersect": 1, "difference": 0}[calleeName]
			l.ensureExtern("@brava_rt_set_filter_inplace")
			l.b.Emit("call void @brava_rt_set_filter_inplace(ptr %s, ptr %s, i64 %d, i64 %d, ptr %s)", arg0, arg1, keep, by, eqFn)
		}
		if calleeName == "merge" {
			orderTI := ti
			if rti, ok := l.cr.TypeOf[x]; ok && rti != nil && check.AsList(rti).Kind == ti.Kind && collOrderKeyType(ti) == nil {
				orderTI = rti
			}
			l.emitAscendingOrder(arg0, orderTI)
		}
	}
}

// combinerInPlaceOK reports whether combinerInPlace has a kernel for the
// combination x of type ti: a List's merge, a Set's merge, intersect and
// difference, a Map's merge but of Releasable values (whose replaced
// value is released, R-15-WITH-24: the persistent merge keeps both).
func (l *lowerer) combinerInPlaceOK(x *parse.CallExpr, calleeName string, ti *check.TypeInfo) bool {
	ti = check.AsList(ti)
	if ti == nil || len(x.Args) < 2 {
		return false
	}
	switch ti.Kind {
	case check.TkSequence, check.TkCollection:
		if calleeName != "merge" {
			return false
		}
		_, rel := l.mapValueRelease(ti)
		return !rel
	case check.TkSet:
		return true
	}
	return false
}

// emitSetAddV adds elem to the Set coll of type ti: in place on coll's
// handle when inPlace, else into a new Set (the result). Shared by both
// paths (the OIR emitter decides inPlace at run time, D-RC-4).
func (l *lowerer) emitSetAddV(ti *check.TypeInfo, coll, elem value, inPlace bool) value {
	arg0 := coerce(l.b, coll, "ptr")
	// Finding #154 â€” Set(String) add dedups by byte content. Route
	// String elements to the _str variants (element passed as ptr).
	if elemTy := setElemType(ti); seqByContent(elemTy) {
		velem := coerce(l.b, elem, "ptr")
		if inPlace {
			l.ensureExtern("@brava_rt_set_add_inplace_seq")
			l.b.Emit("call void @brava_rt_set_add_inplace_seq(ptr %s, ptr %s)", arg0, velem)
			l.emitAscendingOrder(arg0, ti)
			return value{reg: arg0, ty: "ptr"}
		}
		l.ensureExtern("@brava_rt_set_add_seq")
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr @brava_rt_set_add_seq(ptr %s, ptr %s)", r, arg0, velem)
		l.emitAscendingOrder(r, ti)
		return value{reg: r, ty: "ptr"}
	}
	arg1 := slotKey(l.b, l.keyFor(elem, ti))
	if eqFn, ok := l.collKeyEq(ti); ok {
		// #401: a group / class element deduplicates by content.
		if inPlace {
			l.ensureExtern("@brava_rt_set_add_inplace_eq")
			l.b.Emit("call void @brava_rt_set_add_inplace_eq(ptr %s, i64 %s, ptr %s)", arg0, arg1, eqFn)
			l.emitAscendingOrder(arg0, ti)
			return value{reg: arg0, ty: "ptr"}
		}
		l.ensureExtern("@brava_rt_set_add_eq")
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr @brava_rt_set_add_eq(ptr %s, i64 %s, ptr %s)", r, arg0, arg1, eqFn)
		l.emitAscendingOrder(r, ti)
		return value{reg: r, ty: "ptr"}
	}
	if inPlace {
		if !l.emitTypedSeqVoid("set_add_inplace", setElem(ti), "ptr "+arg0, "i64 "+arg1) {
			l.ensureExtern("@brava_rt_set_add_inplace")
			l.b.Emit("call void @brava_rt_set_add_inplace(ptr %s, i64 %s)", arg0, arg1)
		}
		l.emitAscendingOrder(arg0, ti)
		return value{reg: arg0, ty: "ptr"}
	}
	r, typed := l.emitTypedSeqPtr("set_add", setElem(ti), "ptr "+arg0, "i64 "+arg1)
	if !typed {
		l.ensureExtern("@brava_rt_set_add")
		r = l.b.FreshReg()
		l.b.Emit("%s = call ptr @brava_rt_set_add(ptr %s, i64 %s)", r, arg0, arg1)
	}
	l.emitAscendingOrder(r, ti)
	return value{reg: r, ty: "ptr"}
}

// emitCollRemoveV removes elem (a Set element or a Map key) from coll of
// type ti: in place when inPlace, else into a new collection (the
// result). Shared by both paths; false for another kind.
func (l *lowerer) emitCollRemoveV(ti *check.TypeInfo, coll, elem value, inPlace bool) (value, bool) {
	switch ti.Kind {
	case check.TkSet:
		arg0 := coerce(l.b, coll, "ptr")
		// Finding #154 â€” Set(String) remove matches by byte content.
		if elemTy := setElemType(ti); seqByContent(elemTy) {
			velem := coerce(l.b, elem, "ptr")
			if inPlace {
				l.ensureExtern("@brava_rt_set_remove_inplace_seq")
				l.b.Emit("call void @brava_rt_set_remove_inplace_seq(ptr %s, ptr %s)", arg0, velem)
				return value{reg: arg0, ty: "ptr"}, true
			}
			l.ensureExtern("@brava_rt_set_remove_seq")
			r := l.b.FreshReg()
			l.b.Emit("%s = call ptr @brava_rt_set_remove_seq(ptr %s, ptr %s)", r, arg0, velem)
			return value{reg: r, ty: "ptr"}, true
		}
		arg1 := slotKey(l.b, l.keyFor(elem, ti))
		if eqFn, ok := l.collKeyEq(ti); ok {
			// #401: remove a content-equal group / class element.
			if inPlace {
				l.ensureExtern("@brava_rt_set_remove_inplace_eq")
				l.b.Emit("call void @brava_rt_set_remove_inplace_eq(ptr %s, i64 %s, ptr %s)", arg0, arg1, eqFn)
				return value{reg: arg0, ty: "ptr"}, true
			}
			l.ensureExtern("@brava_rt_set_remove_eq")
			r := l.b.FreshReg()
			l.b.Emit("%s = call ptr @brava_rt_set_remove_eq(ptr %s, i64 %s, ptr %s)", r, arg0, arg1, eqFn)
			return value{reg: r, ty: "ptr"}, true
		}
		if inPlace {
			if !l.emitTypedSeqVoid("set_remove_inplace", setElem(ti), "ptr "+arg0, "i64 "+arg1) {
				l.ensureExtern("@brava_rt_set_remove_inplace")
				l.b.Emit("call void @brava_rt_set_remove_inplace(ptr %s, i64 %s)", arg0, arg1)
			}
			return value{reg: arg0, ty: "ptr"}, true
		}
		r, typed := l.emitTypedSeqPtr("set_remove", setElem(ti), "ptr "+arg0, "i64 "+arg1)
		if !typed {
			l.ensureExtern("@brava_rt_set_remove")
			r = l.b.FreshReg()
			l.b.Emit("%s = call ptr @brava_rt_set_remove(ptr %s, i64 %s)", r, arg0, arg1)
		}
		return value{reg: r, ty: "ptr"}, true
	case check.TkCollection:
		keyTy := ti.Key
		if keyTy == nil && len(ti.Params) >= 1 {
			keyTy = ti.Params[0]
		}
		strKey := seqByContent(keyTy)
		var rtName string
		var keyPtr string
		if strKey {
			keyPtr = coerce(l.b, elem, "ptr")
		} else {
			keyInt := slotKey(l.b, l.keyFor(elem, ti))
			keyPtr = l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %s to ptr", keyPtr, keyInt)
		}
		arg0 := coerce(l.b, coll, "ptr")
		if eqFn, ok := l.collKeyEq(ti); ok {
			// #401: remove a content-equal group / class key.
			if inPlace {
				l.ensureExtern("@brava_rt_coll_remove_inplace_eq")
				l.b.Emit("call void @brava_rt_coll_remove_inplace_eq(ptr %s, ptr %s, ptr %s)", arg0, keyPtr, eqFn)
				return value{reg: arg0, ty: "ptr"}, true
			}
			l.ensureExtern("@brava_rt_coll_remove_eq")
			r := l.b.FreshReg()
			l.b.Emit("%s = call ptr @brava_rt_coll_remove_eq(ptr %s, ptr %s, ptr %s)", r, arg0, keyPtr, eqFn)
			return value{reg: r, ty: "ptr"}, true
		}
		if inPlace {
			if strKey {
				rtName = "@brava_rt_coll_remove_inplace_seq"
			} else {
				rtName = "@brava_rt_coll_remove_inplace"
			}
			if _, typed := l.emitTypedColl("coll_remove_inplace", "void", ti, "ptr "+arg0, "ptr "+keyPtr); !typed {
				l.ensureExtern(rtName)
				l.b.Emit("call void %s(ptr %s, ptr %s)", rtName, arg0, keyPtr)
			}
			return value{reg: arg0, ty: "ptr"}, true
		}
		if strKey {
			rtName = "@brava_rt_coll_remove_seq"
		} else {
			rtName = "@brava_rt_coll_remove"
		}
		r, typed := l.emitTypedColl("coll_remove", "ptr", ti, "ptr "+arg0, "ptr "+keyPtr)
		if !typed {
			l.ensureExtern(rtName)
			r = l.b.FreshReg()
			l.b.Emit("%s = call ptr %s(ptr %s, ptr %s)", r, rtName, arg0, keyPtr)
		}
		return value{reg: r, ty: "ptr"}, true
	}
	return value{}, false
}
