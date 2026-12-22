package lower

import (
	"slices"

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
		for _, name := range in.Kept {
			if ft := e.fieldTI(ot, name); ft != nil && e.countedTI(ft) {
				if e.tokenHeld == nil {
					e.tokenHeld = map[int]bool{}
				}
				e.tokenHeld[tok] = true
			}
		}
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
	// The count test is sound only for a counted x: the template of a
	// copy-with-changes is never a borrowed local (borrows() elides a
	// borrowed binding's count, so an object with two real holders would
	// look sole and be changed in place). e.borrowed[x] is refused above;
	// borrows() keeps a take's operand counted (a take consumes it).
	e.emit("%s = call i1 @brava_store_unique(ptr %s)", u, obj.reg)
	soleL, cpL, jn := l.b.FreshLabel("o.take.sole"), l.b.FreshLabel("o.take.copy"), l.b.FreshLabel("o.take.done")
	e.emit("br i1 %s, label %%%s, label %%%s", u, soleL, cpL)
	tp := &takeParts{e: e, gl: gl, ot: ot, obj: obj, want: want}
	l.b.StartBlock(soleL)
	e.takeSole(tp, in.Kept, tok, x)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(cpL)
	e.takeCopy(tp, tok, x)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
}

// takeParts is a take being emitted: the class's layout and type, the
// object, and the result of each field the take gives.
type takeParts struct {
	e    *oirEmitter
	gl   groupLayout
	ot   *check.TypeInfo
	obj  value
	want map[string]int
}

// field loads field j of the object: its value, address and type.
func (tp *takeParts) field(j int, name string) (value, string, *check.TypeInfo) {
	l := tp.e.l
	fp := l.fieldGEP(tp.gl, tp.obj.reg, j)
	ft := tp.e.fieldTI(tp.ot, name)
	r := l.loadField(tp.gl, fp, j, ft)
	return value{reg: r, ty: tp.gl.fieldTypes[j]}, fp, ft
}

// result stores a field's value into its result r.
func (tp *takeParts) result(r int, v value) {
	e := tp.e
	want := e.ll[r]
	if v.ty == "ptr" && want != "ptr" && slotWord(want) {
		v = value{reg: coerce(e.l.b, v, want), ty: want}
	}
	if v.ty != want {
		e.refuse("take-result-%s-%s", v.ty, want)
	}
	e.store(r, v)
}

// takeSole is the sole holder's path: the fields move out of the cell,
// which becomes the token; a kept field stays in it (its result is null,
// or a word no one reads on this path).
func (e *oirEmitter) takeSole(tp *takeParts, keptNames []string, tok, x int) {
	for j, name := range tp.gl.fieldNames {
		r, wanted := tp.want[name]
		counted := tp.gl.fieldTypes[j] == "ptr" && e.countedTI(e.fieldTI(tp.ot, name))
		switch {
		case slices.Contains(keptNames, name):
			if counted {
				e.emit("store ptr null, ptr %s", e.slot[r])
			}
			continue
		case !wanted && !counted:
			continue
		}
		v, fp, ft := tp.field(j, name)
		if counted {
			e.emit("store ptr null, ptr %s", fp)
		}
		if wanted {
			tp.result(r, v)
		} else {
			e.drop(v, ft)
		}
	}
	e.store(tok, tp.obj)
	e.emit("store ptr null, ptr %s", e.slot[x])
}

// takeCopy is another holder's path: copies of the fields, x's reference
// given back, the token null.
func (e *oirEmitter) takeCopy(tp *takeParts, tok, x int) {
	for j, name := range tp.gl.fieldNames {
		r, wanted := tp.want[name]
		if !wanted {
			continue
		}
		v, _, ft := tp.field(j, name)
		if tp.gl.fieldTypes[j] == "ptr" {
			e.dup(v, ft)
		}
		tp.result(r, v)
	}
	e.drop(tp.obj, tp.ot)
	e.emit("store ptr null, ptr %s", e.slot[x])
	e.emit("store ptr null, ptr %s", e.slot[tok])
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
	rp := &rebuildParts{e: e, gl: gl, ti: ti, vals: make([]value, len(gl.fieldNames)),
		kept: make([]bool, len(gl.fieldNames)), operand: make([]int, len(gl.fieldNames))}
	set := make([]bool, len(gl.fieldNames))
	for k, name := range in.Fields {
		j, found := gl.fieldIndex(name)
		if !found || set[j] {
			e.refuse("reuse-field")
		}
		set[j] = true
		a := in.Args[k+1].V
		if e.fieldTI(ti, name) == nil || e.ti[a] == nil {
			e.refuse("reuse-field-type")
		}
		rp.operand[j] = a
		if slices.Contains(in.Kept, name) {
			rp.kept[j] = true // (written only into a new object)
			continue
		}
		rp.vals[j] = rp.val(j)
	}
	tk := e.load(tok)
	isNull := e.reg()
	e.emit("%s = icmp eq ptr %s, null", isNull, tk.reg)
	reuseL, allocL, jn := l.b.FreshLabel("o.reuse.cell"), l.b.FreshLabel("o.reuse.alloc"), l.b.FreshLabel("o.reuse.done")
	e.emit("br i1 %s, label %%%s, label %%%s", isNull, allocL, reuseL)
	l.b.StartBlock(reuseL)
	e.rebuildReuse(rp, t, tk, tok)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(allocL)
	e.rebuildAlloc(rp, t, tk)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	rp.store(e.load(t).reg, false)
}

// rebuildParts is a rebuild being emitted: the class's layout and type,
// each field's operand, whether it is kept, and the value of each field
// the rebuild writes into a reused cell.
type rebuildParts struct {
	e       *oirEmitter
	gl      groupLayout
	ti      *check.TypeInfo
	vals    []value
	kept    []bool
	operand []int
}

// val is field j's operand as the field stores it (checked to the field's
// type).
func (rp *rebuildParts) val(j int) value {
	e, a := rp.e, rp.operand[j]
	ft := e.fieldTI(rp.ti, rp.gl.fieldNames[j])
	v := e.load(a)
	if slot := rp.gl.fieldTypes[j]; slot == "ptr" && slotWord(e.llOf(ft)) {
		x := e.bindStore(a, v, ft, e.llOf(ft))
		if !slotWord(x.ty) {
			e.refuse("reuse-param-slot-%s", x.ty)
		}
		return value{reg: coerce(e.l.b, x, "ptr"), ty: "ptr"}
	}
	return e.bindStore(a, v, ft, rp.gl.fieldTypes[j])
}

// store writes the fields into obj: the kept ones (a new object) or the
// others.
func (rp *rebuildParts) store(obj string, kept bool) {
	l := rp.e.l
	for j, v := range rp.vals {
		if rp.kept[j] != kept {
			continue
		}
		if v.ty != rp.gl.fieldTypes[j] {
			rp.e.refuse("reuse-store-%s", v.ty)
		}
		l.storeField(rp.gl, l.fieldGEP(rp.gl, obj, j), j, v.reg)
	}
}

// rebuildReuse is the path that builds into the token's cell, which still
// holds the kept fields: a kept counted field's operand is null here (the
// take left the field in the cell), so its drop is nothing.
func (e *oirEmitter) rebuildReuse(rp *rebuildParts, t int, tk value, tok int) {
	e.store(t, tk)
	e.emit("store ptr null, ptr %s", e.slot[tok])
	for j, name := range rp.gl.fieldNames {
		if ft := e.fieldTI(rp.ti, name); rp.kept[j] && rp.gl.fieldTypes[j] == "ptr" && e.countedTI(ft) {
			e.drop(e.load(rp.operand[j]), ft)
		}
	}
}

// rebuildAlloc is the path that builds a new object (the take copied): a
// kept field takes the copy the take made, read before the allocation
// while the token is still held, as every other field's is before the
// branch.
func (e *oirEmitter) rebuildAlloc(rp *rebuildParts, t int, tk value) {
	for j := range rp.gl.fieldNames {
		if rp.kept[j] {
			rp.vals[j] = rp.val(j)
		}
	}
	obj := e.l.allocObject(rp.gl) // (its raise leaves the token to the landing)
	e.freeToken(tk)               // (null: nothing)
	e.store(t, value{reg: obj, ty: "ptr"})
	rp.store(obj, true)
}

// dropToken drops a take's token a: the cell alone, its fields moved out;
// or, when the cell keeps a counted field (Instr.Kept), the object, whose
// taken fields are null (a release skips them). Null when the take copied.
func (e *oirEmitter) dropToken(a int, x value) {
	if e.tokenHeld[a] {
		e.drop(x, e.ti[a])
		return
	}
	e.freeToken(x)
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
