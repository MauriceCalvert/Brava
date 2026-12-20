package lower

// This file materialises the value an `Iterable(T)` slot receives when
// that value is not already sequence-backed (finding #1010).
//
// An `Iterable(T)` value is, at run time, the List it accumulates: a yield
// function's stream, a List or Set promoted to an Iterable and a query
// pipeline are all a seq, and a `for` over an `Iterable(T)` walks it by
// index (lowerForSeq). Every other source the §6.4 table makes Iterable —
// a range (R-09-RANGE-2), an enumeration's values (`Day'range`), a String
// (its code points, R-03-ITER_CHARS-3) and a class implementing Iterable
// (R-06-ITER-1) — has another representation, so where one meets an
// `Iterable(T)` slot (a call's argument, a declaration, an assignment, a
// return) it is materialised into a new List of its elements, which the
// Iterable then owns. Contracts are compile-time only (R-06-DEF-1): the
// source's type, known statically, chooses the materialisation.

import (
	"bravac/lower/ir"
	"strconv"

	"bravac/check"
	"bravac/parse"
)

// isIterableSlot reports whether ti is an `Iterable(T)` contract type.
func (l *lowerer) isIterableSlot(ti *check.TypeInfo) bool {
	return check.IsIterableContract(l.cr, ti)
}

// seqBacked reports whether e's value is already the seq an Iterable is:
// a List, a Set, an Iterable value, a yield function's stream.
func (l *lowerer) seqBacked(e parse.Expr) bool {
	if isYieldCall(l.cr, e) {
		return true
	}
	ti := l.cr.TypeOf[e]
	if ti == nil {
		return true // nothing known: the value's own lowering decides
	}
	switch check.AsList(ti).Kind { // a String is a List(CodePoint)
	case check.TkSequence, check.TkSet, check.TkContract, check.TkBad, check.TkTypeParam:
		return true
	}
	return false
}

// bindIterable lowers e bound to a slot of type dst: when dst is an
// `Iterable(T)` and e is not sequence-backed, the new List of e's
// elements; ok is false otherwise (the caller lowers e as usual).
func (l *lowerer) bindIterable(e parse.Expr, dst *check.TypeInfo) (value, bool) {
	if e == nil || l.collecting[e] {
		return value{}, false
	}
	if l.collecting == nil {
		l.collecting = map[parse.Expr]bool{}
	}
	l.collecting[e] = true
	defer delete(l.collecting, e)
	if l.isCollectSlot(dst) {
		// A range value or an Iterable object bound to a List or Set
		// (bounded or not) is collected there (R-09-IDX-8, finding #1232).
		return l.bindCollect(e, dst)
	}
	if !l.isIterableSlot(dst) {
		return value{}, false
	}
	if ax, isAttr := e.(*parse.AttrExpr); isAttr && ax.Attr.Name == "range" {
		// `T'range` of a discrete type T: its members (a value's
		// `xs'range`, its positions, is not a type's).
		if seq, ok := l.materialiseTypeRange(ax); ok {
			return value{reg: seq, ty: "ptr"}, true
		}
	}
	if _, isRange := e.(*parse.RangeExpr); !isRange && l.seqBacked(e) {
		return value{}, false
	}
	if l.isRangeValueExpr(e) {
		// A range's elements bind to T (R-02-ARITH-4): a non-empty range
		// whose ends T does not hold panics RangeOverflow at the binding.
		var t *check.TypeInfo
		if len(dst.Params) > 0 {
			t = dst.Params[0]
		}
		seq := l.materialiseRangeInto(e, t)
		return value{reg: seq, ty: "ptr"}, true
	}
	// The new List takes its own reference to each element: the source
	// is only read (D-RC-12), and an owned temporary source (a call's
	// result) is dropped once copied (FX9: a Map or object read here kept
	// a reference nobody gave back).
	switch e.(type) {
	case *parse.IdentExpr, *parse.MemberExpr, *parse.IndexExpr:
		seq := l.materialiseIterable(e)
		return value{reg: seq, ty: "ptr"}, true
	}
	ti := l.cr.TypeOf[e]
	if _, ok := e.(*parse.CallExpr); ok && l.isHolder(ti) {
		src := l.lowerExprV(e)
		l.exprOverride[e] = src
		seq := l.materialiseIterable(e)
		delete(l.exprOverride, e)
		l.walkHeld("release", src, ti)
		return value{reg: seq, ty: "ptr"}, true
	}
	seq := l.materialiseIterable(e)
	return value{reg: seq, ty: "ptr"}, true
}

// materialiseMapEntries is the List of a Map's entries, a fresh
// KeyValue(K, V) each (R-17-MAP-9, the element a Map's iterator yields),
// in the Map's ascending key order (R-07-COLL-4); each entry takes its
// own reference to a counted key or value (finding #1026).
func (l *lowerer) materialiseMapEntries(e parse.Expr, mt, kv *check.TypeInfo) string {
	if kv == nil || kv.Kind != check.TkGroup || hasTypeParam(kv) {
		panic("lower: a Map bound to an Iterable(T) slot whose T is not a concrete KeyValue(K, V) (finding #1026; the checker admits no other)")
	}
	kt, vt := collKeyType(mt), collValueType(mt)
	if _, ok := l.layoutForTypeInfo(kv); !ok {
		panic("lower: no layout for KeyValue(K, V) (R-17-MAP-9)")
	}
	m := coerce(l.b, l.lowerExprV(e), "ptr")
	orig := m
	if l.orderedMap(mt) {
		m = l.emitCollOrdered(orig) // ascending, no shared value written (finding #2091)
	}
	seq := l.b.FreshReg()
	l.emitSeqNew(seq, &check.TypeInfo{Kind: check.TkSequence, Elem: kv})
	n := l.seqCount(m)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)
	headL, bodyL, doneL := l.b.FreshLabel("kv_head"), l.b.FreshLabel("kv_body"), l.b.FreshLabel("kv_done")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	pos := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: pos, Ty: "i64", Addr: iSlot})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, pos, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, doneL)
	l.b.StartBlock(bodyL)
	// the entry holds its own reference to a counted key or value
	// (newKeyValueEntry retains each, as an iterator's next does)
	obj := l.newKeyValueEntry(m, pos, kt, vt, kv)
	cell := l.b.FreshReg()
	l.b.Emit("%s = ptrtoint ptr %s to i64", cell, obj)
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", seq, cell)
	np := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 2", np, pos)
	l.b.Emit("store i64 %s, ptr %s", np, iSlot)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
	if m != orig {
		l.emitCollOrderedDone(orig, m)
	}
	return seq
}

// isCollectSlot reports a List or Set slot type (bounded or not).
func (l *lowerer) isCollectSlot(ti *check.TypeInfo) bool {
	if ti != nil && ti.Kind == check.TkRef {
		ti = ti.Elem
	}
	return ti != nil && (ti.Kind == check.TkSequence || ti.Kind == check.TkSet)
}

// collectSource reports a value that a List or Set slot collects rather
// than holds: a range value (`a..b`, a Range binding or result, `T'range`)
// or an object of a class implementing Iterable (R-09-RANGE-2,
// R-09-IDX-8, finding #1232). A List, a Set, a String (a List of code
// points) and a stream already are one.
func (l *lowerer) collectSource(e parse.Expr, dst *check.TypeInfo) bool {
	if l.isRangeValueExpr(e) || l.isTypeRangeAttr(e) {
		return true
	}
	if dst.Kind == check.TkSet && l.setFromStream(e) {
		return true
	}
	if isYieldCall(l.cr, e) {
		return false // a stream already is the List
	}
	_, ok := l.userIterator(e)
	return ok
}

// bindCollect lowers e, a collect source bound to the List or Set slot
// dst: the new List of its elements, each bound to the slot's element
// type (R-02-ARITH-4: RangeOverflow where a bound is not one), as a
// Set ascending without duplicates (a range already is), a bounded
// slot's capacity checked (R-17-BOUNDED-3). The new value is owned
// (D-RC-12): a call's argument is the call's temporary, dropped after it
// (iterTemps, pushed by the caller); every other binding holds it
// (markHeld). ok is false for any other source.
func (l *lowerer) bindCollect(e parse.Expr, dst *check.TypeInfo) (value, bool) {
	if dst.Kind == check.TkRef {
		dst = dst.Elem
	}
	if !l.collectSource(e, dst) {
		return value{}, false
	}
	elem := setElemType(dst)
	if elem != nil && (elem.Kind == check.TkTypeParam || elem.Kind == check.TkBad) {
		elem = nil
	}
	var seq string
	switch {
	case l.isRangeValueExpr(e):
		// `T'range` included: its bounds in T's own representation (a
		// 64-bit word, a 128-bit type, a type with holes).
		seq = l.materialiseRangeIntoSlot(e, elem, dst.Kind == check.TkSet)
	case l.isTypeRangeAttr(e):
		s, ok := l.materialiseTypeRangeSlot(e.(*parse.AttrExpr), dst.Kind == check.TkSet)
		if !ok {
			return value{}, false
		}
		seq = s
	case dst.Kind == check.TkSet && l.setFromStream(e):
		// A stream (a yield function's, a Query step's) or an Iterable(T)
		// value gives its elements, in its order, to the Set, which takes
		// its own references, ascending and without duplicates
		// (R-07-COLL-4; finding #1232's survey: they were bound as the
		// Set in stream order). An owned stream is dropped once read; a
		// binding read, or a temporary the call drops itself, is not.
		if elem == nil {
			elem = l.streamElem(e)
		}
		if elem == nil {
			panic("lower: a stream bound to a Set of no known element type (finding #1232)")
		}
		_, pre := l.exprOverride[e]
		borrowed := false
		switch e.(type) {
		case *parse.IdentExpr, *parse.MemberExpr, *parse.IndexExpr:
			borrowed = true
		}
		stream := coerce(l.b, l.lowerExprV(e), "ptr")
		seq = l.seqToSet(stream, elem)
		if !pre && !borrowed {
			l.dropSeq(value{reg: stream, ty: "ptr"})
		}
	default:
		// The object is only read: the List takes nothing from it, so a
		// binding's read takes no reference (FX9: an owned temporary
		// object is dropped once walked).
		switch e.(type) {
		case *parse.IdentExpr, *parse.MemberExpr, *parse.IndexExpr:
		}
		var owned value
		ti := l.cr.TypeOf[e]
		if _, isCall := e.(*parse.CallExpr); isCall && l.isHolder(ti) {
			owned = l.lowerExprV(e) // a new object: walked, then dropped
			if l.exprOverride == nil {
				l.exprOverride = make(map[parse.Expr]value)
			}
			l.exprOverride[e] = owned
		}
		s, ok := l.materialiseIterableClass(e)
		if owned.reg != "" {
			delete(l.exprOverride, e)
			l.walkHeld("release", owned, ti)
		}
		if !ok {
			return value{}, false
		}
		seq = s
		if dst.Kind == check.TkSet {
			if elem == nil {
				elem = l.userIteratorElem(e)
			}
			if elem == nil {
				panic("lower: an Iterable object bound to a Set of no known element type (finding #1232)")
			}
			set := l.seqToSet(seq, elem)
			l.dropSeq(value{reg: seq, ty: "ptr"})
			seq = set
		}
	}
	if check.IsBounded(dst) {
		l.emitBoundedCheck(value{reg: seq, ty: "ptr"}, dst)
	}
	return value{reg: seq, ty: "ptr"}, true
}

// materialiseIterable emits a new seq holding the elements of the
// Iterable e that is not sequence-backed. A source of no materialisation
// is a lowering gap, reported loudly (the checker accepted it as
// Iterable).
func (l *lowerer) materialiseIterable(e parse.Expr) string {
	if l.isRangeValueExpr(e) && !l.isTypeRangeAttr(e) {
		return l.materialiseRangeInto(e, nil) // finding #1075
	}
	ti := l.cr.TypeOf[e]
	if attr, ok := e.(*parse.AttrExpr); ok && attr.Attr.Name == "range" {
		if seq, ok := l.materialiseTypeRange(attr); ok {
			return seq
		}
	}
	if ti != nil {
		switch ti.Kind {
		case check.TkClass:
			if seq, ok := l.materialiseIterableClass(e); ok {
				return seq
			}
		case check.TkCollection:
			// A Map: the List of its KeyValue(K, V) entries, ascending by
			// key (R-17-MAP-9, finding #1026); the checker recorded the
			// entry type where the Map met the slot.
			if kv := l.cr.MapEntries[e]; kv != nil {
				return l.materialiseMapEntries(e, libView(ti), kv)
			}
		}
	}
	panic("lower: an Iterable source with no materialisation reached an Iterable(T) slot (finding #1010): " + check.DisplayName(l.cr, ti))
}

// materialiseTypeRange is the seq of `T'range` for a discrete type T: its
// members in order (an enumeration's ordinals, a subset's members).
func (l *lowerer) materialiseTypeRange(attr *parse.AttrExpr) (string, bool) {
	return l.materialiseTypeRangeSlot(attr, false)
}

// materialiseTypeRangeSlot is materialiseTypeRange for a seq bound to a Set
// when words is true: word slots (finding #2020).
func (l *lowerer) materialiseTypeRangeSlot(attr *parse.AttrExpr, words bool) (string, bool) {
	sym := l.attrOperandSym(attr.X) // `T'range`, `Pkg.T'range`
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return "", false
	}
	ti := sym.Type
	if runs, ok := memberRuns(ti); ok && len(runs) > 0 {
		seq := l.b.FreshReg()
		tag := slotTagOf(ti)
		if words {
			tag = check.SlotTagWord
		}
		l.emitSeqNewRawTag(seq, tag)
		for _, r := range runs {
			l.appendRange(seq, strconv.FormatInt(r.lo, 10), strconv.FormatInt(r.hi, 10))
		}
		return seq, true
	}
	switch ti.Kind {
	case check.TkRange:
		return l.materialiseRangeSeq(strconv.FormatInt(ti.Low, 10), strconv.FormatInt(ti.High, 10)), true
	case check.TkEnum:
		lo, hi := int64(0), int64(len(ti.EnumNames)-1)
		if ti.EnumSubset {
			lo, hi = ti.Low, ti.High
		}
		if hi < lo {
			seq := l.b.FreshReg()
			tag := slotTagOf(ti)
			if words {
				tag = check.SlotTagWord
			}
			l.emitSeqNewRawTag(seq, tag)
			return seq, true
		}
		return l.materialiseRangeSeq(strconv.FormatInt(lo, 10), strconv.FormatInt(hi, 10)), true
	}
	return "", false
}

// appendRange appends the integers lo..hi to seq (materialiseRangeSeq's
// loop on an existing seq).
func (l *lowerer) appendRange(seq, lo, hi string) {
	part := l.materialiseRangeSeq(lo, hi)
	n := l.seqCount(part)
	i := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", i)
	l.b.Emit("store i64 0, ptr %s", i)
	head, body, done := l.b.FreshLabel("rngcat_head"), l.b.FreshLabel("rngcat_body"), l.b.FreshLabel("rngcat_done")
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(head)
	cur := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: cur, Ty: "i64", Addr: i})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, cur, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, body, done)
	l.b.StartBlock(body)
	v := l.seqAt(part, cur)
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", seq, v)
	nx := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nx, cur)
	l.b.Emit("store i64 %s, ptr %s", nx, i)
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(done)
	l.dropSeq(value{reg: part, ty: "ptr"})
}

// materialiseCodePoints is the seq of the code points of the String e
// (R-03-ITER_CHARS-3: the scalars `for c in s` binds).
func (l *lowerer) materialiseCodePoints(e parse.Expr) string {
	return l.stringCodePointSeq(coerce(l.b, l.lowerExprV(e), "ptr"))
}

// stringCodePointSeq is the new seq of the code points of the String src.
func (l *lowerer) stringCodePointSeq(src string) string {
	// a String is the List(CodePoint) of its code points (R-03-STRING-4):
	// the value itself, with a reference of its own
	l.dupString(src)
	return src
}

// materialiseIterableClass is the seq of the elements of an object of a
// class implementing Iterable: its `iterator` yield function's stream (a
// new List, as `for v in c` takes it, finding #706).
func (l *lowerer) materialiseIterableClass(e parse.Expr) (string, bool) {
	it, ok := l.userIterator(e)
	if !ok {
		return "", false
	}
	src := coerce(l.b, l.lowerExprV(e), "ptr")
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s)", r, it.mangled, src)
	if fd := l.userIteratorDecl(e); fd != nil {
		// a lazy `iterator`'s stream collected (lazy.go; the test is the
		// run time's: another unit's iterator may be lazy)
		r = l.lazyListed(r, l.userIteratorElem(e))
	}
	return r, true
}

// setFromStream reports a source a Set slot orders: a yield function's
// stream, a Query step's result or an Iterable(T) value (each a List in
// its own order at run time), not a Set or a Set literal.
func (l *lowerer) setFromStream(e parse.Expr) bool {
	if isYieldCall(l.cr, e) {
		return true
	}
	ti := l.cr.TypeOf[e]
	if ti == nil {
		return false
	}
	if l.isIterableSlot(ti) {
		return true
	}
	c, ok := e.(*parse.CallExpr)
	if !ok || ti.Kind == check.TkSet {
		return false
	}
	if id, isID := c.Func.(*parse.IdentExpr); isID && (id.Name.Name == "List" || id.Name.Name == "Set") {
		return false // a literal
	}
	return l.builtCollection(c, 0)
}

// streamElem is the element type of the stream or Iterable value e (a
// generic slot's own element is a placeholder): a yield function's yield
// type, else the element of e's List or Iterable type.
func (l *lowerer) streamElem(e parse.Expr) *check.TypeInfo {
	if isYieldCall(l.cr, e) {
		return l.yieldStreamElem(e)
	}
	el := setElemType(l.cr.TypeOf[e])
	if el == nil || el.Kind == check.TkTypeParam || el.Kind == check.TkBad {
		el = l.queryLoopElemType(e) // a Query step the checker left untyped
	}
	if el == nil || el.Kind == check.TkTypeParam || el.Kind == check.TkBad {
		return nil
	}
	return el
}

// userIteratorElem is the yield type of the `iterator` function of the
// Iterable object e's class, or nil.
func (l *lowerer) userIteratorElem(e parse.Expr) *check.TypeInfo {
	ti := l.cr.TypeOf[e]
	if ti == nil || ti.Kind != check.TkClass {
		return nil
	}
	name := l.baseTypeName(ti)
	for fd, entry := range l.funcByDecl {
		if fd == nil || fd.Name.Name != "iterator" || len(fd.Params) != 1 || !fd.Yields || typeExprBaseName(fd.Params[0].Typ) != name {
			continue
		}
		if sym := l.symOf(fd); sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
			r := sym.Type.Returns[0]
			if deepOpen(r, 0) {
				// a generic class's iterator (`Tree(T)`): its element over
				// the value's type arguments, as userIterator's instance
				if _, subst, ok := l.instantiateTypes(fd, entry.mangled, []*check.TypeInfo{ti}, nil); ok {
					if rs := l.substSig(r, subst); rs != nil && !deepOpen(rs, 0) {
						return rs
					}
				}
			}
			return r
		}
	}
	return nil
}
