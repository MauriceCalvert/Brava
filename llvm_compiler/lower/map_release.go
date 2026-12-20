package lower

import (
	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Finding #713, §15.4.3 R-15-WITH-27..29 and §17.1.3 R-17-MAP-10: the
// operations that drop a value out of a Releasable map release it, and
// `take` moves a value out to the caller.

// emitPairLoop walks the (key, value) slot pairs of the Map handle coll
// in stored (ascending key) order, calling body with the two raw i64
// slots of each entry.
func (l *lowerer) emitPairLoop(coll string, body func(keyRaw, valRaw string)) {
	n := l.seqCount(coll)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)
	head := l.b.FreshLabel("pairs_head")
	bodyL := l.b.FreshLabel("pairs_body")
	end := l.b.FreshLabel("pairs_end")
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(head)
	i := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, end)
	l.b.StartBlock(bodyL)
	k := l.seqAt(coll, i)
	i1 := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", i1, i)
	v := l.seqAt(coll, i1)
	body(k, v)
	i2 := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 2", i2, i)
	l.b.Emit("store i64 %s, ptr %s", i2, iSlot)
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(end)
}

// rawKeyValue is the stored key slot raw as a key value that
// mapKeyLookup / emitCollPutRaw re-encode to the same slot.
func rawKeyValue(b *ir.Builder, ti *check.TypeInfo, raw string) value {
	kt := collOrderKeyType(ti)
	if seqByContent(kt) {
		p := b.FreshReg()
		b.Emit("%s = inttoptr i64 %s to ptr", p, raw)
		return value{reg: p, ty: "ptr"}
	}
	return value{reg: raw, ty: "i64"}
}

// emitReleaseRaw releases the Releasable value held in the raw slot.
func (l *lowerer) emitReleaseRaw(rel funcEntry, raw string) {
	p := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", p, raw)
	l.emitRTCall("void %s(ptr %s)", rel.mangled, p)
}

// emitMapLookupRaw returns (present, raw value slot or 0) for key k.
func (l *lowerer) emitMapLookupRaw(ti *check.TypeInfo, m string, k value) (pres, raw string) {
	keyPtr, containsName, getName, eqArg := l.mapKeyLookup(ti, k)
	l.ensureExtern(containsName)
	l.ensureExtern(getName)
	pres = l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s%s)", pres, containsName, m, keyPtr, eqArg)
	entryL := l.b.Block.Label
	getL := l.b.FreshLabel("lookup_get")
	joinL := l.b.FreshLabel("lookup_join")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", pres, getL, joinL)
	l.b.StartBlock(getL)
	g := l.b.FreshReg()
	l.b.Emit("%s = call i64 %s(ptr %s, ptr %s%s)", g, getName, m, keyPtr, eqArg)
	getEnd := l.b.Block.Label
	l.b.Emit("br label %%%s", joinL)
	l.b.StartBlock(joinL)
	raw = l.b.FreshReg()
	l.b.Emit("%s = phi i64 [%s, %%%s], [0, %%%s]", raw, g, getEnd, entryL)
	return pres, raw
}

// lowerMapRemoveReleasing is `remove(m, k)` on a Releasable map
// (R-15-WITH-27): the entry is removed, then its value is released.
func (l *lowerer) lowerMapRemoveReleasing(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "remove" || len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	ti := l.cr.TypeOf[x.Args[0].Value]
	rel, ok := l.mapValueRelease(ti)
	if !ok {
		return value{}, false
	}
	pres, raw := l.emitMapLookupRaw(ti, coerce(l.b, args[0], "ptr"), args[1])
	res, ok := l.probing(func() (value, bool) { return l.lowerCollRemove(x, calleeName, args) })
	if !ok {
		return value{}, false
	}
	l.emitIf(pres, func() { l.emitReleaseRaw(rel, raw) })
	return res, true
}

// emitIf runs then when cond (an i1) holds.
func (l *lowerer) emitIf(cond string, then func()) {
	thenL := l.b.FreshLabel("if_rel")
	doneL := l.b.FreshLabel("if_rel_done")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cond, thenL, doneL)
	l.b.StartBlock(thenL)
	then()
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(doneL)
}

// lowerMapClearReleasing is `clear(m)` on a Releasable map
// (R-15-WITH-28): the map is emptied, then the values it held are
// released in ascending key order.
func (l *lowerer) lowerMapClearReleasing(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "clear" || len(args) < 1 || len(x.Args) < 1 {
		return value{}, false
	}
	ti := l.cr.TypeOf[x.Args[0].Value]
	rel, ok := l.mapValueRelease(ti)
	if !ok {
		return value{}, false
	}
	l.ensureExtern("@brava_rt_coll_values")
	vals := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_coll_values(ptr %s)", vals, coerce(l.b, args[0], "ptr"))
	res, ok := l.lowerCollClear(x, calleeName, args)
	if !ok {
		return value{}, false
	}
	l.emitSeqLoop(vals, func(raw string) { l.emitReleaseRaw(rel, raw) })
	l.emitRTCall("void @brava_rt_with_release(ptr %s)", vals)
	return res, true
}

// lowerMapMergeResolve is `merge(a, b, resolve = f)` on a Map
// (R-17-MAP-4): every key of a and b; a key in both gets
// f(key, value_in_a, value_in_b). On a Releasable map each of the two
// values the resolver did not return is released (R-15-WITH-29), in
// ascending key order.
func (l *lowerer) lowerMapMergeResolve(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "merge" || len(x.Args) < 1 {
		return value{}, false
	}
	ti := l.cr.TypeOf[x.Args[0].Value]
	if ti == nil || ti.Kind != check.TkCollection {
		return value{}, false
	}
	rel, isRel := l.mapValueRelease(ti)
	if len(args) < 3 && !isRel {
		return value{}, false
	}
	if len(args) < 2 {
		return value{}, false
	}
	a := coerce(l.b, args[0], "ptr")
	bm := coerce(l.b, args[1], "ptr")
	r, ok := l.lowerSetMapCombiner(x, calleeName, args[:2])
	if !ok {
		return value{}, false
	}
	kt := collOrderKeyType(ti)
	vt := ti.Value
	if vt == nil && len(ti.Params) >= 2 {
		vt = ti.Params[1]
	}
	l.emitPairLoop(bm, func(kRaw, vbRaw string) {
		kv := rawKeyValue(l.b, ti, kRaw)
		pres, vaRaw := l.emitMapLookupRaw(ti, a, kv)
		l.emitIf(pres, func() {
			kept := vbRaw // the plain merge keeps b's value
			if len(args) >= 3 {
				kArg := slotDecode(l.b, kRaw, ir.LLVMType(kt))
				vTy := ir.LLVMType(vt)
				va := slotDecode(l.b, vaRaw, vTy)
				vb := slotDecode(l.b, vbRaw, vTy)
				clo := coerce(l.b, args[2], "ptr")
				// The resolver is a function value: its Integral slots
				// use the 128-bit function-type ABI (fnABIType, #721).
				widen := func(v value, t *check.TypeInfo) value {
					if fnABIType(t) == "i128" && v.ty != "i128" {
						return value{reg: l.liftI128(v, false), ty: "i128"}
					}
					return v
				}
				cargs := []value{widen(kArg, kt), widen(va, vt), widen(vb, vt)}
				var res value
				if fnABIType(vt) == "i128" && vTy != "i128" {
					res = l.narrowWideTo(l.callClosure(clo, "i128", cargs).reg, vt)
				} else {
					res = l.callClosure(clo, vTy, cargs)
				}
				l.emitCollPutRaw(ti, r, rawKeyValue(l.b, ti, kRaw), res, true)
				kept = slotEncode(l.b, res)
			}
			if isRel {
				for _, dropped := range []string{vaRaw, vbRaw} {
					same := l.b.FreshReg()
					l.b.Emit("%s = icmp eq i64 %s, %s", same, dropped, kept)
					other := l.b.FreshReg()
					l.b.Emit("%s = xor i1 %s, true", other, same)
					d := dropped
					l.emitIf(other, func() { l.emitReleaseRaw(rel, d) })
				}
			}
		})
	})
	return r, true
}

// lowerMapTake is `take(mutable m, k)` (R-17-MAP-10): the entry under k
// is removed from m and its value returned, or NONE when k is absent.
func (l *lowerer) lowerMapTake(x *parse.CallExpr, calleeName string, args []value) (value, bool) {
	if calleeName != "take" || len(args) < 2 || len(x.Args) < 1 {
		return value{}, false
	}
	ti := l.cr.TypeOf[x.Args[0].Value]
	if ti == nil || ti.Kind != check.TkCollection {
		return value{}, false
	}
	m := coerce(l.b, args[0], "ptr")
	pres, raw := l.emitMapLookupRaw(ti, m, args[1])
	keyPtr, _, _, eqArg := l.mapKeyLookup(ti, args[1])
	kt := collOrderKeyType(ti)
	// The map is the caller's `mutable` loan: the persistent remove's
	// result is stored back into its slot, so another binding of the
	// same map keeps its entries.
	rt := "@brava_rt_coll_remove"
	switch {
	case eqArg != "":
		rt = "@brava_rt_coll_remove_eq"
	case seqByContent(kt):
		rt = "@brava_rt_coll_remove_seq"
	}
	l.ensureExtern(rt)
	nm := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s, ptr %s%s)", nm, rt, m, keyPtr, eqArg)
	slot, ok := l.argSlotAddr(x.Args[0].Value)
	if !ok {
		panic("lower: take: the map argument has no slot (R-17-MAP-10)")
	}
	l.b.Emit("store ptr %s, ptr %s", nm, coerce(l.b, slot, "ptr"))
	resultTy := "ptr"
	if rti, ok := l.cr.TypeOf[x]; ok && rti != nil && rti.Kind != check.TkBad {
		resultTy = ir.LLVMType(rti)
	}
	if len(resultTy) > 5 && resultTy[:5] == "{i1, " {
		payloadTy := resultTy[5 : len(resultTy)-1]
		payload := slotDecode(l.b, raw, payloadTy).reg
		b0 := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s zeroinitializer, i1 %s, 0", b0, resultTy, pres)
		b1 := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s %s, %s %s, 1", b1, resultTy, b0, payloadTy, payload)
		return value{reg: b1, ty: resultTy}, true
	}
	p := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", p, raw) // 0 (NONE) when absent
	return value{reg: p, ty: "ptr"}, true
}
