package lower

import (
	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// The operations of a Releasable map (R-15-WITH-10, -24, -27, -28, -30)
// in the OIR emitter. The builder makes each one an operation in place on
// the map, which it is lent (oir build.go releasingUpdate): a put or a
// store over a present key, a remove and a clear release the values they
// drop, as part of the operation, after the map no longer holds them, so
// a panic of such a release leaves the map holding what the operation
// made of it and goes on, on the operation's edge. A value moved in is the
// operation's from the call (oir.Instr.Takes): if the store itself fails
// (AllocationFailure) the operation releases it, with that panic kept
// aside (R-15-WITH-20, R-15-WITH-14). The map's storage follows the old
// path's operations (emitCollPut, coll_remove, coll_values), which both
// paths share.

// releasingMapOp emits in when it is one of these operations.
func (e *oirEmitter) releasingMapOp(in *oir.Instr) bool {
	if e.releasingMerge(in) {
		return true
	}
	switch in.What {
	case "put-releasing", "store-releasing", "remove-releasing", "clear-releasing":
	case "take":
		if len(in.Args) != 2 || in.Args[0].M != oir.Loan || len(in.T) != 1 || e.releasableElem(e.ti[in.Args[0].V]) == nil {
			return false
		}
	default:
		return false
	}
	l := e.l
	mv := in.Args[0].V
	ti := e.ti[mv]
	el := e.releasableElem(ti)
	if ti == nil || ti.Kind != check.TkCollection || el == nil || in.Args[0].M != oir.Loan {
		e.refuse("releasing-map-form")
	}
	rel, ok := l.findReleaseFuncTI(el)
	if !ok {
		e.refuse("releasing-map-release")
	}
	kt := collKeyType(ti)
	strKey := seqByContent(kt)
	if kt == nil || (e.countedTI(kt) && !strKey) {
		e.refuse("releasing-map-key") // a counted key's reference moved into the entry
	}
	key := func() value {
		kv := in.Args[1].V
		return e.fit(e.load(kv), e.ti[kv], kt, e.llOf(kt))
	}
	m := e.load(mv)
	switch in.What {
	case "put-releasing", "store-releasing":
		if len(in.Args) != 3 {
			e.refuse("releasing-map-form")
		}
		k := key()
		v := e.load(in.Args[2].V)
		// the new value is the operation's: a raise before the map holds
		// it releases it (R-15-WITH-20)
		e.p6Own(func() { e.p6ReleaseRegUnwinding(v.reg, rel) })
		keyPtr, containsName, getName, eqArg := l.mapKeyLookup(ti, k)
		l.ensureExtern(containsName)
		l.ensureExtern(getName)
		pres := e.reg()
		l.emitRTCallAssign(pres, "i1 %s(ptr %s, ptr %s%s)", containsName, m.reg, keyPtr, eqArg)
		old := e.p6Lookup(pres, getName, m.reg, keyPtr, eqArg)
		if strKey {
			// a String key moves into the entry as its own reference (the
			// kernel gives it back when the key is there, P8)
			e.dup(k, kt)
		}
		res := l.emitCollPutRaw(ti, m, k, v, true)
		e.p6OwnEnd()
		e.storeSlot(mv, res)
		// the replaced value, released once the map holds the new one
		// (R-15-WITH-24); its panic takes the operation's edge
		l.emitIf(pres, func() { e.releaseRaw(rel, old) })
	case "remove-releasing", "take":
		if len(in.Args) != 2 {
			e.refuse("releasing-map-form")
		}
		k := key()
		keyPtr, containsName, getName, eqArg := l.mapKeyLookup(ti, k)
		l.ensureExtern(containsName)
		l.ensureExtern(getName)
		pres := e.reg()
		l.emitRTCallAssign(pres, "i1 %s(ptr %s, ptr %s%s)", containsName, m.reg, keyPtr, eqArg)
		old := e.p6Lookup(pres, getName, m.reg, keyPtr, eqArg)
		rt := "@brava_rt_coll_remove"
		switch {
		case eqArg != "":
			rt = "@brava_rt_coll_remove_eq"
		case seqByContent(kt):
			rt = "@brava_rt_coll_remove_seq"
		}
		l.ensureExtern(rt)
		nm := e.reg()
		l.emitRTCallAssign(nm, "ptr %s(ptr %s, ptr %s%s)", rt, m.reg, keyPtr, eqArg)
		e.storeSlot(mv, value{reg: nm, ty: "ptr"})
		l.emitRTCall("void @brava_rt_seq_free(ptr %s)", m.reg) // the old storage (its values moved)
		if in.What == "take" {
			// the value moves out to the caller's `with` (R-15-WITH-30)
			p := e.reg()
			e.emit("%s = inttoptr i64 %s to ptr", p, old)
			r := e.reg()
			e.emit("%s = select i1 %s, ptr %s, ptr null", r, pres, p)
			e.store(in.T[0], value{reg: r, ty: "ptr"})
			return true
		}
		// the removed value, released once the map no longer holds it
		// (R-15-WITH-27)
		l.emitIf(pres, func() { e.releaseRaw(rel, old) })
	case "clear-releasing":
		if len(in.Args) != 1 {
			e.refuse("releasing-map-form")
		}
		// the values in ascending key order, then the empty map, then
		// each value released (R-15-WITH-28): every one of them, a
		// release's panic kept aside to the end (p6ReleaseColl)
		l.ensureExtern("@brava_rt_coll_values")
		vals := e.reg()
		l.emitRTCallAssign(vals, "ptr @brava_rt_coll_values(ptr %s)", m.reg)
		e.p6Own(func() { l.emitRTCall("void @brava_rt_seq_free(ptr %s)", vals) })
		nm := e.reg()
		l.emitRTCallAssign(nm, "ptr @brava_rt_seq_new_like(ptr %s)", m.reg)
		e.p6OwnEnd()
		e.storeSlot(mv, value{reg: nm, ty: "ptr"})
		l.emitRTCall("void @brava_rt_seq_free(ptr %s)", m.reg)
		e.p6ReleaseColl(vals, &check.TypeInfo{Kind: check.TkSequence}, el, "")
	}
	return true
}

// p6Lookup is the raw slot of the value under the key the lookup found
// (pres), or 0.
func (e *oirEmitter) p6Lookup(pres, getName, m, keyPtr, eqArg string) string {
	l := e.l
	entryL := l.b.Block.Label
	getL := l.b.FreshLabel("rel_old")
	joinL := l.b.FreshLabel("rel_old_join")
	e.emit("br i1 %s, label %%%s, label %%%s", pres, getL, joinL)
	l.b.StartBlock(getL)
	raw := e.reg()
	l.emitRTCallAssign(raw, "i64 %s(ptr %s, ptr %s%s)", getName, m, keyPtr, eqArg)
	getEnd := l.b.Block.Label
	e.emit("br label %%%s", joinL)
	l.b.StartBlock(joinL)
	old := e.reg()
	e.emit("%s = phi i64 [%s, %%%s], [0, %%%s]", old, raw, getEnd, entryL)
	return old
}

// storeSlot writes the map's new handle into the slot of the lent map v.
func (e *oirEmitter) storeSlot(v int, x value) {
	e.emit("store ptr %s, ptr %s", x.reg, e.slot[v])
}

// p6ReleaseRegUnwinding releases the Releasable value in register x by
// rel while a panic is in flight (a landing): the panic's state is kept
// aside, a panic of the release is recorded in it as suppressed
// (R-15-WITH-14), then the kept panic goes on.
func (e *oirEmitter) p6ReleaseRegUnwinding(x string, rel funcEntry) {
	l := e.l
	buf := e.p6StateBuf()
	l.emitRTCall("void @brava_rt_panic_save_state(ptr %s)", buf)
	sup, cont := l.b.FreshLabel("p6.sup"), l.b.FreshLabel("p6.released")
	site := e.p6Sites[len(e.p6Sites)-1]
	e.p6Mark(p6Site{land: sup})
	l.emitRTCall("void %s(ptr %s)", rel.mangled, x)
	e.p6Mark(site)
	e.emit("br label %%%s", cont)
	l.b.StartBlock(sup)
	l.emitRTCall("void @brava_rt_panic_record_suppressed(ptr %s)", buf)
	e.emit("store i64 0, ptr %s, "+pAl8+"", p6Word)
	e.emit("br label %%%s", cont)
	l.b.StartBlock(cont)
	e.freeReleased(x)
	l.emitRTCall("void @brava_rt_panic_restore_state(ptr %s)", buf)
}

// releaseRaw releases the Releasable value in the raw slot word raw, then
// gives back its storage (#1135).
func (e *oirEmitter) releaseRaw(rel funcEntry, raw string) {
	p := e.reg()
	e.emit("%s = inttoptr i64 %s to ptr", p, raw)
	e.l.emitRTCall("void %s(ptr %s)", rel.mangled, p)
	e.freeReleased(p)
}

// releasingMerge is `merge(a, b, resolve = f)` of two Releasable maps
// (R-15-WITH-29): both maps move into the result (the operation takes them
// from the call, oir.Instr.Takes). The keys of both are walked in ascending
// order, a two-way merge of their stored (ascending) entries: a key one map
// holds moves its value into the result unchanged; for a key both hold the
// result stores f's value, then the two values f received (borrowed) are
// released, a's first. A panic anywhere in the operation (an allocation, f,
// a release) releases, with that panic kept aside and each further panic
// recorded in it as suppressed (R-15-WITH-14, R-15-WITH-20), every value
// the operation still holds: those of the partial result and those of a
// and b not yet moved or released; then it goes on, on the operation's
// edge. Keys are words or Strings (ordered without a call that raises).
func (e *oirEmitter) releasingMerge(in *oir.Instr) bool {
	if in.What != "merge" || len(in.T) != 1 || len(in.Pos) != 3 || len(in.Args) < 3 {
		return false
	}
	av, bv, fv := in.Pos[0], in.Pos[1], in.Pos[2]
	if av < 0 || bv < 0 || fv < 0 || !e.linear[av] || !e.linear[bv] {
		return false
	}
	l := e.l
	ti := e.ti[av]
	el := e.releasableElem(ti)
	if ti == nil || ti.Kind != check.TkCollection || el == nil || e.ti[bv] == nil {
		return false
	}
	for _, a := range in.Args {
		if (a.V == av || a.V == bv) && a.M != oir.Consume {
			e.refuse("releasing-merge-borrowed")
		}
	}
	rel, ok := l.findReleaseFuncTI(el)
	if !ok {
		e.refuse("releasing-merge-release")
	}
	kt := collKeyType(ti)
	strKey := seqByContent(kt)
	if kt == nil || (e.countedTI(kt) && !strKey) || (!strKey && e.llOf(kt) != "i64") {
		e.refuse("releasing-merge-key")
	}
	if _, eq := l.collKeyEq(ti); eq {
		e.refuse("releasing-merge-key-eq")
	}
	vt := collValueType(ti)
	a, b, f := e.load(av), e.load(bv), e.load(fv)
	site := e.p6Sites[len(e.p6Sites)-1]
	cleanup := l.b.FreshLabel("merge.cleanup")
	// the state the cleanup reads: the result (null until made), the
	// positions in a and b, the phase of a key both hold (0 before f, 1 its
	// value stored, 2 a's value's release started, 3 b's)
	rslot, ia, jb, ph, both := e.p6EntryAlloca("ptr"), e.p6EntryAlloca("i64"), e.p6EntryAlloca("i64"), e.p6EntryAlloca("i64"), e.p6EntryAlloca("i1")
	e.emit("store ptr null, ptr %s", rslot)
	e.emit("store i64 0, ptr %s", ia)
	e.emit("store i64 0, ptr %s", jb)
	e.emit("store i64 0, ptr %s", ph)
	e.emit("store i1 0, ptr %s", both)
	mark := func() {
		e.p6Mark(p6Site{land: cleanup})
	}
	mark()
	na, nb := e.reg(), e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: na, Ty: "i64", Addr: a.reg})
	e.l.b.EmitLoad(ir.Load{Dst: nb, Ty: "i64", Addr: b.reg})
	r := e.reg()
	l.emitRTCallAssign(r, "ptr @brava_rt_seq_new_like(ptr %s)", a.reg)
	e.emit("store ptr %s, ptr %s", r, rslot)
	room := e.reg()
	e.emit("%s = add i64 %s, %s", room, na, nb)
	l.emitRTCall("void @brava_rt_seq_reserve(ptr %s, i64 %s)", r, room)
	cell := func(seq, i string) string {
		dp := e.reg()
		e.emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 16", dp, seq)
		data := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: data, Ty: "ptr", Addr: dp})
		c := e.reg()
		e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %s", c, data, i)
		return c
	}
	get := func(seq, i string) string {
		x := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: x, Ty: "i64", Addr: cell(seq, i)})
		return x
	}
	// push appends the pair (k, v) to r in its reserved room
	push := func(k, v string) {
		if strKey {
			// a String key: the result's slot takes its own reference
			// (the sources' slots keep theirs until their storage is
			// given back, P8)
			kp := e.reg()
			e.emit("%s = inttoptr i64 %s to ptr", kp, k)
			l.dupString(kp)
		}
		n := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: n, Ty: "i64", Addr: r})
		e.emit("store i64 %s, ptr %s", k, cell(r, n))
		n1 := e.reg()
		e.emit("%s = add i64 %s, 1", n1, n)
		e.emit("store i64 %s, ptr %s", v, cell(r, n1))
		n2 := e.reg()
		e.emit("%s = add i64 %s, 2", n2, n)
		e.emit("store i64 %s, ptr %s", n2, r)
	}
	head, step, done := l.b.FreshLabel("merge.head"), l.b.FreshLabel("merge.step"), l.b.FreshLabel("merge.done")
	e.emit("br label %%%s", head)
	l.b.StartBlock(head)
	i, j := e.reg(), e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: ia})
	e.l.b.EmitLoad(ir.Load{Dst: j, Ty: "i64", Addr: jb})
	ma, mb := e.reg(), e.reg()
	e.emit("%s = icmp slt i64 %s, %s", ma, i, na)
	e.emit("%s = icmp slt i64 %s, %s", mb, j, nb)
	any := e.reg()
	e.emit("%s = or i1 %s, %s", any, ma, mb)
	e.emit("br i1 %s, label %%%s, label %%%s", any, step, done)
	l.b.StartBlock(step)
	takeA, takeB, takeBoth, cmpL := l.b.FreshLabel("merge.a"), l.b.FreshLabel("merge.b"), l.b.FreshLabel("merge.both"), l.b.FreshLabel("merge.cmp")
	onlyB := l.b.FreshLabel("merge.onlyb")
	e.emit("br i1 %s, label %%%s, label %%%s", ma, onlyB, takeB)
	l.b.StartBlock(onlyB)
	e.emit("br i1 %s, label %%%s, label %%%s", mb, cmpL, takeA)
	l.b.StartBlock(cmpL)
	ka, kb := get(a.reg, i), get(b.reg, j)
	var lt, eq string
	if strKey {
		pa, pb := e.reg(), e.reg()
		e.emit("%s = inttoptr i64 %s to ptr", pa, ka)
		e.emit("%s = inttoptr i64 %s to ptr", pb, kb)
		eq, lt = e.reg(), e.reg()
		l.emitRTCallAssign(eq, "i1 @brava_rt_seq_eq(ptr %s, ptr %s)", pa, pb)
		l.emitRTCallAssign(lt, "i1 @brava_rt_seq_lt(ptr %s, ptr %s)", pa, pb)
	} else {
		eq, lt = e.reg(), e.reg()
		e.emit("%s = icmp eq i64 %s, %s", eq, ka, kb)
		e.emit("%s = icmp slt i64 %s, %s", lt, ka, kb)
	}
	notEq := l.b.FreshLabel("merge.ne")
	e.emit("br i1 %s, label %%%s, label %%%s", eq, takeBoth, notEq)
	l.b.StartBlock(notEq)
	e.emit("br i1 %s, label %%%s, label %%%s", lt, takeA, takeB)
	// a key only a holds: its entry moves into the result
	l.b.StartBlock(takeA)
	i1 := e.reg()
	e.emit("%s = add i64 %s, 1", i1, i)
	push(get(a.reg, i), get(a.reg, i1))
	i2 := e.reg()
	e.emit("%s = add i64 %s, 2", i2, i)
	e.emit("store i64 %s, ptr %s", i2, ia)
	e.emit("br label %%%s", head)
	// a key only b holds
	l.b.StartBlock(takeB)
	j1 := e.reg()
	e.emit("%s = add i64 %s, 1", j1, j)
	push(get(b.reg, j), get(b.reg, j1))
	j2 := e.reg()
	e.emit("%s = add i64 %s, 2", j2, j)
	e.emit("store i64 %s, ptr %s", j2, jb)
	e.emit("br label %%%s", head)
	// a key both hold: f's value stored, then a's value released, then b's
	l.b.StartBlock(takeBoth)
	e.emit("store i1 1, ptr %s", both)
	e.emit("store i64 0, ptr %s", ph)
	ai1, bj1 := e.reg(), e.reg()
	e.emit("%s = add i64 %s, 1", ai1, i)
	e.emit("%s = add i64 %s, 1", bj1, j)
	vaRaw, vbRaw := get(a.reg, ai1), get(b.reg, bj1)
	vTy := ir.LLVMType(vt)
	kArg := slotDecode(l.b, ka, ir.LLVMType(kt))
	widen := func(v value, t *check.TypeInfo) value {
		if fnABIType(t) == "i128" && v.ty != "i128" {
			return value{reg: l.liftI128(v, false), ty: "i128"}
		}
		return v
	}
	res := l.callClosure(f.reg, vTy, []value{widen(kArg, kt), slotDecode(l.b, vaRaw, vTy), slotDecode(l.b, vbRaw, vTy)})
	push(ka, slotEncode(l.b, res))
	e.emit("store i64 2, ptr %s", ph)
	e.releaseRaw(rel, vaRaw)
	e.emit("store i64 3, ptr %s", ph)
	e.releaseRaw(rel, vbRaw)
	e.emit("store i1 0, ptr %s", both)
	i3, j3 := e.reg(), e.reg()
	e.emit("%s = add i64 %s, 2", i3, i)
	e.emit("%s = add i64 %s, 2", j3, j)
	e.emit("store i64 %s, ptr %s", i3, ia)
	e.emit("store i64 %s, ptr %s", j3, jb)
	e.emit("br label %%%s", head)
	l.b.StartBlock(done)
	// both maps' values have moved: their storage is given back
	l.emitRTCall("void @brava_rt_seq_free(ptr %s)", a.reg)
	l.emitRTCall("void @brava_rt_seq_free(ptr %s)", b.reg)
	e.p6Mark(site)
	e.store(in.T[0], value{reg: r, ty: "ptr"})
	after := l.b.FreshLabel("merge.after")
	e.emit("br label %%%s", after)
	// the cleanup: the word cleared by the test's stub, the panic kept
	l.b.StartBlock(cleanup)
	e.p6Mark(p6Site{})
	buf := e.p6StateBuf()
	l.emitRTCall("void @brava_rt_panic_save_state(ptr %s)", buf)
	cb, cp := e.reg(), e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: cb, Ty: "i1", Addr: both})
	e.l.b.EmitLoad(ir.Load{Dst: cp, Ty: "i64", Addr: ph})
	ci, cj := e.reg(), e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: ci, Ty: "i64", Addr: ia})
	e.l.b.EmitLoad(ir.Load{Dst: cj, Ty: "i64", Addr: jb})
	// a's values from i (past the current key's once its release started),
	// b's from j (past it once b's release started)
	ge2, ge3 := e.reg(), e.reg()
	e.emit("%s = icmp uge i64 %s, 2", ge2, cp)
	e.emit("%s = icmp uge i64 %s, 3", ge3, cp)
	sa, sb := e.reg(), e.reg()
	e.emit("%s = and i1 %s, %s", sa, cb, ge2)
	e.emit("%s = and i1 %s, %s", sb, cb, ge3)
	da, db := e.reg(), e.reg()
	e.emit("%s = select i1 %s, i64 2, i64 0", da, sa)
	e.emit("%s = select i1 %s, i64 2, i64 0", db, sb)
	fa, fb := e.reg(), e.reg()
	e.emit("%s = add i64 %s, %s", fa, ci, da)
	e.emit("%s = add i64 %s, %s", fb, cj, db)
	rr := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: rr, Ty: "ptr", Addr: rslot})
	hasR := e.reg()
	e.emit("%s = icmp ne ptr %s, null", hasR, rr)
	l.emitIf(hasR, func() {
		e.p6ReleaseCells(rr, "1", rel, buf)
		l.emitRTCall("void @brava_rt_seq_free(ptr %s)", rr)
	})
	fa1, fb1 := e.reg(), e.reg()
	e.emit("%s = add i64 %s, 1", fa1, fa)
	e.emit("%s = add i64 %s, 1", fb1, fb)
	e.p6ReleaseCells(a.reg, fa1, rel, buf)
	e.p6ReleaseCells(b.reg, fb1, rel, buf)
	l.emitRTCall("void @brava_rt_seq_free(ptr %s)", a.reg)
	l.emitRTCall("void @brava_rt_seq_free(ptr %s)", b.reg)
	l.emitRTCall("void @brava_rt_panic_restore_state(ptr %s)", buf)
	to := e.p6Edge(site)
	if to == "" {
		e.refuse("releasing-merge-unedged")
	}
	e.emit("br label %%%s", to)
	l.b.StartBlock(after)
	e.p6Mark(site)
	return true
}

// p6ReleaseCells releases the Releasable value in every other cell of the
// map storage seq from cell from on (the values of its pairs), each panic
// recorded as suppressed in the panic kept in buf (R-15-WITH-14).
func (e *oirEmitter) p6ReleaseCells(seq, from string, rel funcEntry, buf string) {
	l := e.l
	n := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: n, Ty: "i64", Addr: seq})
	dp := e.reg()
	e.emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 16", dp, seq)
	data := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: data, Ty: "ptr", Addr: dp})
	islot := e.p6EntryAlloca("i64")
	e.emit("store i64 %s, ptr %s", from, islot)
	head, body, sup, next, end := l.b.FreshLabel("cells.head"), l.b.FreshLabel("cells.body"),
		l.b.FreshLabel("cells.sup"), l.b.FreshLabel("cells.next"), l.b.FreshLabel("cells.end")
	e.emit("br label %%%s", head)
	l.b.StartBlock(head)
	i := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: islot})
	more := e.reg()
	e.emit("%s = icmp slt i64 %s, %s", more, i, n)
	e.emit("br i1 %s, label %%%s, label %%%s", more, body, end)
	l.b.StartBlock(body)
	c := e.reg()
	e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %s", c, data, i)
	x := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: x, Ty: "ptr", Addr: c})
	e.p6Mark(p6Site{land: sup})
	l.emitRTCall("void %s(ptr %s)", rel.mangled, x)
	e.p6Mark(p6Site{})
	e.emit("br label %%%s", next)
	l.b.StartBlock(sup)
	l.emitRTCall("void @brava_rt_panic_record_suppressed(ptr %s)", buf)
	e.emit("br label %%%s", next)
	l.b.StartBlock(next)
	e.freeReleased(x)
	i1 := e.reg()
	e.emit("%s = add i64 %s, 2", i1, i)
	e.emit("store i64 %s, ptr %s", i1, islot)
	e.emit("br label %%%s", head)
	l.b.StartBlock(end)
}

// mapTake is `take(mutable m, k)` of a Map whose values are not
// Releasable (R-17-MAP-10): the value under k, or NONE, and m without
// the entry. The result takes its own reference to the value before the
// entry goes (owned, D-RC-12); the removal is in place when the lent
// slot's map is its value's sole holder, else a copy without the entry
// replaces it in the slot and the old map is dropped (D-RC-4, as
// rebindUpdate's `m = remove(m, k)`). A Releasable map's take moves the
// value out (releasingMapOp).
func (e *oirEmitter) mapTake(in *oir.Instr, call *parse.CallExpr) {
	l := e.l
	if len(in.Pos) != 2 || len(in.T) != 1 || len(in.Args) < 2 || in.Args[0].M != oir.Loan || in.Args[0].V != in.Pos[0] {
		e.refuse("coll-take")
	}
	mv := in.Pos[0]
	ct := e.ti[mv]
	if ct == nil || ct.Kind != check.TkCollection || check.IsBounded(ct) || e.llOf(ct) != "ptr" ||
		e.frame[mv] != nil || e.slot[mv] == "" || e.loanBlock(mv) {
		e.refuse("take-%s", typeName(ct))
	}
	kt, vt := collKeyType(ct), collValueType(ct)
	if kt == nil || vt == nil || isBoxedElem(vt) || isBoxedElem(kt) {
		e.refuse("take-wide")
	}
	m := e.load(mv)
	k := e.fit(e.load(in.Pos[1]), e.ti[in.Pos[1]], kt, e.llOf(kt))
	r, ok := l.probing(func() (value, bool) { return l.lowerMapGet(call, "get", []value{m, k}) })
	if !ok || r.ty != e.ll[in.T[0]] {
		e.refuse("take-result-%s", r.ty)
	}
	e.dup(r, e.ti[in.T[0]]) // the result's own reference (the walks skip a NONE)
	l.ensureStoreHelpers()
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, m.reg)
	inL, cpL, jn := l.b.FreshLabel("o.take.inplace"), l.b.FreshLabel("o.take.copy"), l.b.FreshLabel("o.take.done")
	e.emit("br i1 %s, label %%%s, label %%%s", u, inL, cpL)
	l.b.StartBlock(inL)
	if _, ok := l.probing(func() (value, bool) { return l.emitCollRemoveV(ct, m, k, true) }); !ok {
		e.refuse("take-remove")
	}
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	nm, ok := l.probing(func() (value, bool) { return l.emitCollRemoveV(ct, m, k, false) })
	if !ok {
		e.refuse("take-remove")
	}
	e.drop(m, ct)
	e.storeSlot(mv, value{reg: nm.reg, ty: "ptr"})
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	e.store(in.T[0], r)
}
