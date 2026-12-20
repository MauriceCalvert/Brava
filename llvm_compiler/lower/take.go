package lower

import (
	"bravac/check"
	"bravac/oir"
)

// Rule T in the emitter (docs/implement/ir_codegen_review.md 5.7; the OIR
// side is oir/take.go): the take `%f1, …, %tok = op get:take-apart consume
// %x`, the rebuild `%y = op new:reuse consume %tok, …` and the drop of a
// token.
//
//   - The take tests x's object for its sole holding (brava_store_unique,
//     the count 1). Sole: each named field is loaded into its result and
//     the field cleared (its reference moves: W3 reads the load and the
//     clearing as the move), every other counted field is released and
//     cleared, and the cell moves into the token; x's slot is left null.
//     Otherwise: each named field is loaded and copied (a retain), x's
//     reference is given back, x's slot and the token are null. The take
//     raises nothing.
//   - The rebuild writes every field into the token's cell, or into a new
//     object when the token is null (the allocation is the one raise). The
//     cell's fields are all null or plain words, so nothing is given back.
//   - A token's drop frees the cell (brava_token_free: null is nothing).
//
// The class's layout is one of plain fields (takeOK): no inline field, no
// boxed word, no runtime record, nothing Releasable or holding a channel
// end. The builder asks before it takes (oir.Builder.TakeOK); an emitter
// refusal of a function with takes rebuilds it without them (oirEmitOne).

// takeOK is oir.Builder.TakeOK.
func (l *lowerer) takeOK(ti *check.TypeInfo) bool {
	if l.runtime || ti == nil || ti.Kind != check.TkClass || rawRecord(ti) != nil {
		return false
	}
	if l.debugMode && (check.DebugRecordOwner(ti) || check.DebugUnionOwner(ti)) {
		return false
	}
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok || !gl.counted || gl.inlineCaps != nil || len(gl.fieldNames) == 0 || len(gl.fieldTypes) != len(gl.fieldNames) {
		return false
	}
	switch gl.typeName {
	case "PanicInfo", "PanicRecord", "PanicRecordInfo", "PanicSuppressed", "SinkOptions":
		return false
	}
	if l.holdsChanEnd(ti) || l.implementsReleasable(ti) {
		return false
	}
	e := &oirEmitter{l: l}
	for j, name := range gl.fieldNames {
		ft := e.fieldTI(ti, name)
		if ft == nil || check.IsSinkBudget(groupFieldType(ti, name)) || l.implementsReleasable(ft) || l.holdsChanEnd(ft) {
			return false
		}
		ll := e.llOf(ft)
		switch slot := gl.fieldTypes[j]; {
		case ll == "":
			return false
		case slot == "ptr" && ll != "ptr":
			if !slotWord(ll) {
				return false // a boxed word: the object owns the box
			}
		case slot != ll:
			return false
		}
	}
	return true
}

// typeTake types a take's results and a rebuild's; it reports a new type.
func (e *oirEmitter) typeTake(in *oir.Instr) bool {
	changed := false
	switch {
	case in.Class == oir.CGet && in.What == "take-apart":
		ot := e.ti[in.Args[0].V]
		if ot == nil {
			return false
		}
		for i, name := range in.Fields {
			ft := e.fieldTI(ot, name)
			if ft == nil {
				e.refuse("take-field-type")
			}
			if plainIntegral(ft) {
				ft = integralTI
			}
			if e.setType(in.T[i], ft) {
				changed = true
			}
		}
		tok := in.T[len(in.T)-1]
		if e.token == nil {
			e.token = map[int]bool{}
		}
		e.token[tok] = true
		if e.setType(tok, ot) {
			changed = true
		}
	case in.Class == oir.CNew && in.What == "reuse":
		if tt := e.ti[in.Args[0].V]; tt != nil && e.setType(in.T[0], tt) {
			changed = true
		}
	}
	return changed
}

// takeApart emits a take.
func (e *oirEmitter) takeApart(in *oir.Instr) {
	l := e.l
	x := in.Args[0].V
	tok := in.T[len(in.T)-1]
	ot := e.ti[x]
	gl, ok := l.layoutForTypeInfo(ot)
	if !ok || !l.takeOK(ot) || e.borrowed[x] || e.fgroup[x] != nil || e.frame[x] != nil || e.linear[x] ||
		e.ll[x] != "ptr" || e.slot[x] == "" || e.slot[tok] == "" || e.ll[tok] != "ptr" {
		e.refuse("take-operand")
	}
	if _, v := e.viewSlots[x]; v {
		e.refuse("take-view")
	}
	if _, h := e.iterHold[x]; h {
		e.refuse("take-held")
	}
	want := map[string]int{}
	for i, n := range in.Fields {
		if _, found := gl.fieldIndex(n); !found {
			e.refuse("take-field")
		}
		want[n] = in.T[i]
	}
	l.ensureStoreHelpers()
	obj := e.load(x)
	u := e.reg()
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, obj.reg)
	soleL, cpL, jn := l.b.FreshLabel("o.take.sole"), l.b.FreshLabel("o.take.copy"), l.b.FreshLabel("o.take.done")
	e.emit("br i1 %s, label %%%s, label %%%s", u, soleL, cpL)
	field := func(j int, name string) (value, string, *check.TypeInfo) {
		fp := l.fieldGEP(gl, obj.reg, j)
		ft := e.fieldTI(ot, name)
		r := l.loadField(gl, fp, j, ft)
		return value{reg: r, ty: gl.fieldTypes[j]}, fp, ft
	}
	result := func(r int, v value) {
		want := e.ll[r]
		if v.ty == "ptr" && want != "ptr" && slotWord(want) {
			v = value{reg: coerce(l.b, v, want), ty: want}
		}
		if v.ty != want {
			e.refuse("take-result-%s-%s", v.ty, want)
		}
		e.store(r, v)
	}
	// the sole holder: the fields move out of the cell, which becomes the
	// token
	l.b.StartBlock(soleL)
	for j, name := range gl.fieldNames {
		r, wanted := want[name]
		counted := gl.fieldTypes[j] == "ptr" && e.countedTI(e.fieldTI(ot, name))
		if !wanted && !counted {
			continue
		}
		v, fp, ft := field(j, name)
		if counted {
			e.emit("store ptr null, ptr %s", fp)
		}
		if wanted {
			result(r, v)
		} else {
			e.drop(v, ft)
		}
	}
	e.store(tok, obj)
	e.emit("store ptr null, ptr %s", e.slot[x])
	e.emit("br label %%%s", jn)
	// another holder: copies of the fields, x's reference given back
	l.b.StartBlock(cpL)
	for j, name := range gl.fieldNames {
		r, wanted := want[name]
		if !wanted {
			continue
		}
		v, _, ft := field(j, name)
		if gl.fieldTypes[j] == "ptr" {
			e.dup(v, ft)
		}
		result(r, v)
	}
	e.drop(obj, ot)
	e.emit("store ptr null, ptr %s", e.slot[x])
	e.emit("store ptr null, ptr %s", e.slot[tok])
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
}

// rebuild emits `%y = op new:reuse consume %tok, …`.
func (e *oirEmitter) rebuild(in *oir.Instr) {
	l := e.l
	tok, t := in.Args[0].V, in.T[0]
	ti := e.ti[t]
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok || !l.takeOK(ti) || len(in.Fields) != len(gl.fieldNames) || len(in.Args) != len(in.Fields)+1 ||
		e.ll[t] != "ptr" || e.slot[tok] == "" || e.fgroup[t] != nil {
		e.refuse("reuse-operand")
	}
	vals := make([]value, len(gl.fieldNames))
	set := make([]bool, len(gl.fieldNames))
	for k, name := range in.Fields {
		j, found := gl.fieldIndex(name)
		if !found || set[j] {
			e.refuse("reuse-field")
		}
		set[j] = true
		a := in.Args[k+1].V
		ft := e.fieldTI(ti, name)
		if ft == nil || e.ti[a] == nil {
			e.refuse("reuse-field-type")
		}
		v := e.load(a)
		if slot := gl.fieldTypes[j]; slot == "ptr" && slotWord(e.llOf(ft)) {
			x := e.bindStore(a, v, ft, e.llOf(ft))
			if !slotWord(x.ty) {
				e.refuse("reuse-param-slot-%s", x.ty)
			}
			vals[j] = value{reg: coerce(l.b, x, "ptr"), ty: "ptr"}
			continue
		}
		vals[j] = e.bindStore(a, v, ft, gl.fieldTypes[j])
	}
	tk := e.load(tok)
	isNull := e.reg()
	e.emit("%s = icmp eq ptr %s, null", isNull, tk.reg)
	reuseL, allocL, jn := l.b.FreshLabel("o.reuse.cell"), l.b.FreshLabel("o.reuse.alloc"), l.b.FreshLabel("o.reuse.done")
	e.emit("br i1 %s, label %%%s, label %%%s", isNull, allocL, reuseL)
	l.b.StartBlock(reuseL)
	e.store(t, tk)
	e.emit("store ptr null, ptr %s", e.slot[tok])
	e.emit("br label %%%s", jn)
	l.b.StartBlock(allocL)
	obj := l.allocObject(gl) // (its raise leaves the token to the landing)
	e.freeToken(tk)          // (null: nothing)
	e.store(t, value{reg: obj, ty: "ptr"})
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	o := e.load(t)
	for j, v := range vals {
		if v.ty != gl.fieldTypes[j] {
			e.refuse("reuse-store-%s", v.ty)
		}
		l.storeField(gl, l.fieldGEP(gl, o.reg, j), j, v.reg)
	}
}

// freeToken frees a token's cell: its fields were moved out, so the cell
// alone (brava_token_free; a null token is nothing).
func (e *oirEmitter) freeToken(x value) {
	l := e.l
	if !l.tokenFree {
		l.tokenFree = true
		l.ensureExtern("@brava_rt_free")
		l.b.Mod.AddGlobal("define internal void @brava_token_free(ptr %t) {\nentry:\n  call void @brava_rt_free(ptr %t)\n  ret void\n}")
	}
	e.emit("call void @brava_token_free(ptr %s)", x.reg)
}
