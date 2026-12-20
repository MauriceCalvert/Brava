// nested_eq.go — structural equality and order of nested collections
// (finding #1580).
//
// A collection's element, a Map's key or value, is stored in one i64
// slot: a word scalar holds its value, every other type a pointer to its
// object. Comparing the slots compares only words, so a List(Set(T)), a
// Map(K, List(V)), a List(List(List(T))) compared by pointer: two equal
// values built separately were unequal (R-17-LIST-5, R-17-SET-5,
// R-17-MAP-6: equality compares each element by its own type's equality,
// to any depth).
//
// slotEqFn resolves, for a value type, the function `i1 (ptr, ptr)` that
// compares two slot values of that type by content. The pair is the slot
// words as pointers (inttoptr), the form every existing element
// comparator takes (groupEqMangled, box128Fn, the runtime kernels). A
// word scalar compares as the slots are; a group or boxed value by its own
// `_eq`; a List, Set or Map by a runtime kernel when its elements are
// words or Strings, else by a generated function composed from its
// elements' own functions (emitNestedFuncs). slotLtFn is the same for the
// lexicographic order of a List (R-17-LIST-9).
//
// collCompareV and the derived equality of a group reach these only for a
// shape the older arms do not compare by content (needsDeepEq,
// needsDeepLt); a shape they already compare is left as it was.

package lower

import (
	"fmt"

	"bravac/check"
	"bravac/lower/ir"
)

// nestedFnEntry is one generated comparison function: kind "seq", "set",
// "map" (equality) or "seqlt" (order), composed from the element
// (a) and, for a Map, key (a) and value (b) functions.
type nestedFnEntry struct {
	kind    string
	mangled string
	a, b    string
}

// plainSlot reports whether a slot of type ti holds a value compared as
// the word it is: a scalar, an enumeration, a Boolean, a reference.
func plainSlot(ti *check.TypeInfo) bool {
	if ti == nil || byContent(ti) {
		return false
	}
	return fieldKind(ti) == fkScalar || ti.Kind == check.TkRef
}

// deepElem reports whether a collection's element, key or value of type
// et is compared by content only through slotEqFn: a Set, a Map, a union,
// a List that is not a List of words (a String), and, for a Map value (the
// only slot without an inline group arm), a group or class.
func deepElem(et *check.TypeInfo, mapValue bool) bool {
	et = check.AsList(et)
	if et == nil || isBoxedElem(et) || isOptElem(et) {
		return false
	}
	switch et.Kind {
	case check.TkSet, check.TkCollection, check.TkUnion:
		return true
	case check.TkSequence:
		return !seqByContent(et)
	case check.TkGroup, check.TkClass:
		return mapValue
	}
	return false
}

// slotByFn reports whether collection slots of element (or Map key) type ti
// compare through an equality function rather than as raw i64 slots: the
// shapes byContent names (a group, a class, a boxed 128-bit value, an
// optional) and the nested shapes deepElem names (a Set, a Map, a union, a
// List that is not a List of words), whose function is slotEqFn.
func slotByFn(ti *check.TypeInfo) bool {
	return byContent(ti) || deepElem(ti, false)
}

// contentEqFn resolves the `i1 (ptr, ptr)` equality of two slot values of
// type ti when slotByFn holds: groupEqMangled for the older shapes, slotEqFn
// for a nested collection (finding #1620). ok is false when ti compares as
// its word, or has no equality function here.
func (l *lowerer) contentEqFn(ti *check.TypeInfo) (string, bool) {
	if byContent(ti) {
		return l.groupEqMangled(ti)
	}
	if deepElem(ti, false) {
		return l.slotEqFn(ti)
	}
	return "", false
}

// keyOrderedByFn reports whether a Set element or Map key of type kt is
// ordered by a `<` function: a group, a class, an unsigned 128-bit value
// (their derived or user `<`), or a List whose elements are not words
// (slotLtFn: the lexicographic order of R-17-LIST-9, #1620).
func (l *lowerer) keyOrderedByFn(kt *check.TypeInfo) bool {
	if kt == nil {
		return false
	}
	if keyByUserLt(kt) {
		return true
	}
	kt = check.AsList(kt)
	return kt.Kind == check.TkSequence && !seqByContent(kt)
}

// keyLtFn resolves the `<` of a key keyOrderedByFn accepts.
func (l *lowerer) keyLtFn(kt *check.TypeInfo) (string, bool) {
	if keyByUserLt(kt) {
		return l.groupLtMangled(kt)
	}
	return l.slotLtFn(kt)
}

// keyByUserLt reports whether a Set element or Map key of type kt is ordered
// by its own `<` function, resolved by groupLtMangled: a group or class
// (derived or user `<`), an unsigned 128-bit value, or a union, whose `<` is
// always the user's (R-05-CONTRACT-2, R-07-COLL-KEY-1; finding #1691).
func keyByUserLt(kt *check.TypeInfo) bool {
	return kt != nil && (kt.Kind == check.TkGroup || kt.Kind == check.TkClass || kt.Kind == check.TkUnion || check.IsWideUnsigned(kt))
}

// needsDeepEq reports whether the equality of a List, Set or Map of type
// ti reaches an element that compares by content only through slotEqFn.
func needsDeepEq(ti *check.TypeInfo) bool {
	ti = check.AsList(ti)
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case check.TkSequence, check.TkSet:
		return deepElem(setElemType(ti), false)
	case check.TkCollection:
		return deepElem(collKeyType(ti), false) || deepElem(collValueType(ti), true)
	}
	return false
}

// nestedFn returns the generated function of the given kind composed from
// the functions a (and b), requesting its emission once per composition.
func (l *lowerer) nestedFn(kind, a, b string) string {
	key := kind + "|" + a + "|" + b
	if e, ok := l.nestedFns[key]; ok {
		return e.mangled
	}
	if l.nestedFns == nil {
		l.nestedFns = map[string]*nestedFnEntry{}
	}
	e := &nestedFnEntry{kind: kind, a: a, b: b, mangled: fmt.Sprintf("@brava_nested_%s_%d", kind, len(l.nestedFnOrder))}
	l.nestedFns[key] = e
	l.nestedFnOrder = append(l.nestedFnOrder, e)
	return e.mangled
}

// slotEqFn returns the function `i1 (ptr, ptr)` comparing two slot values
// of type ti by content (equality as the type defines it), requesting
// what it composes. ok is false for a type with no such equality here.
func (l *lowerer) slotEqFn(ti *check.TypeInfo) (string, bool) {
	ti = check.AsList(ti)
	if ti == nil {
		return "", false
	}
	raw := l.box128Fn("raw")
	if plainSlot(ti) {
		return raw, true
	}
	if byContent(ti) {
		return l.groupEqMangled(ti)
	}
	switch ti.Kind {
	case check.TkGroup, check.TkClass:
		return l.groupEqMangled(ti)
	case check.TkUnion:
		return l.unionEqFunc(ti)
	case check.TkSequence:
		ef, ok := l.slotEqFn(setElemType(ti))
		if !ok {
			return "", false
		}
		switch ef {
		case raw:
			l.ensureExtern("@brava_rt_seq_eq")
			return "@brava_rt_seq_eq", true
		case "@brava_rt_seq_eq":
			l.ensureExtern("@brava_rt_seq_eq_nested")
			return "@brava_rt_seq_eq_nested", true
		}
		return l.nestedFn("seq", ef, ""), true
	case check.TkSet:
		ef, ok := l.slotEqFn(setElemType(ti))
		if !ok {
			return "", false
		}
		switch ef {
		case raw:
			l.ensureExtern("@brava_rt_set_eq")
			return "@brava_rt_set_eq", true
		case "@brava_rt_seq_eq":
			l.ensureExtern("@brava_rt_set_eq_seq")
			return "@brava_rt_set_eq_seq", true
		}
		return l.nestedFn("set", ef, ""), true
	case check.TkCollection:
		kf, ok := l.slotEqFn(collKeyType(ti))
		if !ok {
			return "", false
		}
		vf, ok := l.slotEqFn(collValueType(ti))
		if !ok {
			return "", false
		}
		if vf == raw {
			switch kf {
			case raw:
				l.ensureExtern("@brava_rt_coll_eq")
				return "@brava_rt_coll_eq", true
			case "@brava_rt_seq_eq":
				l.ensureExtern("@brava_rt_coll_eq_seq")
				return "@brava_rt_coll_eq_seq", true
			}
		}
		return l.nestedFn("map", kf, vf), true
	}
	return "", false
}

// deepEqCall emits the content comparison of two collections of type ti
// through slotEqFn when ti needs it (needsDeepEq); ok is false when it does
// not, or the shape has no composed equality. The operands are pointers.
func (l *lowerer) deepEqCall(ti *check.TypeInfo, la, lb string) (string, bool) {
	if !needsDeepEq(ti) {
		return "", false
	}
	fn, ok := l.slotEqFn(ti)
	if !ok {
		return "", false
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, fn, la, lb)
	return r, true
}

// slotScalarLt returns `<` over two word slots: signed, unsigned for a
// 64-bit unsigned word.
func (l *lowerer) slotScalarLt(ti *check.TypeInfo) string {
	pred, name := "slt", "@brava_slot_slt"
	if check.IsWord(ti) {
		pred, name = "ult", "@brava_slot_ult"
	}
	if l.closures == nil {
		l.closures = map[string]bool{}
	}
	if l.closures[name] {
		return name
	}
	l.closures[name] = true
	fn := &ir.Function{Name: name, Sig: ir.MustSignature(fmt.Sprintf("internal i1 %s(ptr %%a, ptr %%b)", name))}
	fn.Blocks = append(fn.Blocks, &ir.BasicBlock{Label: "entry", Lines: []string{
		"  %x = ptrtoint ptr %a to i64",
		"  %y = ptrtoint ptr %b to i64",
		fmt.Sprintf("  %%r = icmp %s i64 %%x, %%y", pred),
		"  ret i1 %r",
	}})
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	return name
}

// needsDeepLt reports whether `<` on a List of type ti orders an element
// that compares only through slotLtFn: a group or class (its own `<`), a
// List whose elements are not plain words.
func needsDeepLt(ti *check.TypeInfo) bool {
	ti = check.AsList(ti)
	if ti == nil || ti.Kind != check.TkSequence {
		return false
	}
	et := check.AsList(setElemType(ti))
	if et == nil || isBoxedElem(et) || isOptElem(et) {
		return false
	}
	switch et.Kind {
	case check.TkGroup, check.TkClass:
		return true
	case check.TkSequence:
		ie := check.AsList(setElemType(et))
		return ie == nil || !plainSlot(ie)
	}
	return false
}

// slotLtFn returns the function `i1 (ptr, ptr)` ordering two slot values
// of type ti (`<`, R-17-LIST-9), requesting what it composes.
func (l *lowerer) slotLtFn(ti *check.TypeInfo) (string, bool) {
	ti = check.AsList(ti)
	if ti == nil {
		return "", false
	}
	if plainSlot(ti) {
		return l.slotScalarLt(ti), true
	}
	if isOptElem(ti) {
		return "", false
	}
	if byContent(ti) || ti.Kind == check.TkGroup || ti.Kind == check.TkClass {
		return l.groupLtMangled(ti)
	}
	if ti.Kind != check.TkSequence {
		return "", false
	}
	et := check.AsList(setElemType(ti))
	if et == nil {
		return "", false
	}
	switch {
	case isBoxedElem(et):
		l.ensureExtern("@brava_rt_seq_lt_box")
		return "@brava_rt_seq_lt_box", true
	case plainSlot(et):
		fn := "@brava_rt_seq_lt" + seqLtSuffix(et)
		l.ensureExtern(fn)
		return fn, true
	case et.Kind == check.TkSequence && plainSlot(check.AsList(setElemType(et))):
		l.ensureExtern("@brava_rt_seq_lt_nested")
		return "@brava_rt_seq_lt_nested", true
	}
	ef, ok := l.slotLtFn(et)
	if !ok {
		return "", false
	}
	return l.nestedFn("seqlt", ef, ""), true
}

// emitNestedFuncs emits every requested generated comparison function.
// A body composes only functions resolved at request time, so one pass
// emits them all.
func (l *lowerer) emitNestedFuncs() {
	for _, e := range l.nestedFnOrder {
		l.b.NewFunction("internal i1 "+e.mangled+"(ptr %a, ptr %b)", e.mangled)
		l.b.StartBlock("entry")
		var r string
		switch e.kind {
		case "seq":
			r = l.emitSeqEqInline("%a", "%b", e.a)
		case "set":
			r = l.emitSetEqInline("%a", "%b", e.a)
		case "map":
			vf := e.b
			if vf == l.box128Fn("raw") {
				vf = ""
			}
			r = l.emitCollEqInlineV("%a", "%b", e.a, vf)
		case "seqlt":
			r = l.emitSeqLtInline("%a", "%b", e.a)
		default:
			panic("lower: nested comparison: unknown kind " + e.kind)
		}
		l.b.Emit("ret i1 %s", r)
	}
}

// emitSeqLtInline emits the lexicographic `<` of two seq handles whose
// element slots are ordered by ltFn (`i1 (ptr, ptr)`): the first unequal
// pair decides, a proper prefix is less (R-17-LIST-9). Returns the i1
// result register.
func (l *lowerer) emitSeqLtInline(la, lb, ltFn string) string {
	naReg := l.seqCount(la)
	nbReg := l.seqCount(lb)
	// min(na, nb)
	useA := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", useA, naReg, nbReg)
	minReg := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", minReg, useA, naReg, nbReg)
	resSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i1", resSlot)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)
	headL := l.b.FreshLabel("seqlt_head")
	bodyL := l.b.FreshLabel("seqlt_body")
	chkL := l.b.FreshLabel("seqlt_chk")
	nextL := l.b.FreshLabel("seqlt_next")
	trueL := l.b.FreshLabel("seqlt_true")
	falseL := l.b.FreshLabel("seqlt_false")
	tailL := l.b.FreshLabel("seqlt_tail")
	doneL := l.b.FreshLabel("seqlt_done")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, minReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, tailL)
	l.b.StartBlock(bodyL)
	rawA := l.seqAt(la, iV)
	rawB := l.seqAt(lb, iV)
	ea := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", ea, rawA)
	eb := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", eb, rawB)
	lt := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", lt, ltFn, ea, eb)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", lt, trueL, chkL)
	l.b.StartBlock(chkL)
	gt := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", gt, ltFn, eb, ea)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", gt, falseL, nextL)
	l.b.StartBlock(nextL)
	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(trueL)
	l.b.Emit("store i1 true, ptr %s", resSlot)
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(falseL)
	l.b.Emit("store i1 false, ptr %s", resSlot)
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(tailL)
	short := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", short, naReg, nbReg)
	l.b.Emit("store i1 %s, ptr %s", short, resSlot)
	l.b.Emit("br label %%%s", doneL)
	l.b.StartBlock(doneL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "i1", Addr: resSlot})
	return r
}
