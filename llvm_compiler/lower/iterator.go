package lower

// This file lowers the compiler-provided iterators of §6.4.1 when the
// program names one: `it: ListIterator(T) = xs.iterator()` (or
// `iterator(xs)`) over a List, Set or Map, or over an Iterable(T) such
// as a yield-function result, and `next(mutable it)` on it
// (R-06-ITER-1/-2/-4/-5, R-17-LIST-10, R-17-SET-7, R-17-MAP-9).
//
// Every such source is sequence-backed at run time (a yield function
// accumulates its sequence, a Map is a flat key/value sequence), so an
// iterator is an immutable heap cell {ptr seq, i64 pos, i64 stride}.
// `next(mutable it)` reads the cell, and on a hit stores a fresh cell at
// pos + stride into `it`'s slot: copies of an iterator never share a
// position (R-06-ITER-5), and once exhausted every further `next`
// returns NONE (R-06-ITER-4).
//
// The cell is a counted Store value (D-RC-1, finding #890's interim
// ended): acquired with its descriptor, shared by its holders, it holds
// one reference to its source, which the last holder's drop gives back
// (iterCellWalk) before the cell is freed. A rebinding `next` builds the
// new cell with a reference of its own and drops the old one.

import (
	"fmt"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// iteratorCellSize is the byte size of an iterator cell.
const iteratorCellSize = 24

// lowerIteratorCall lowers iterator creation and `next(mutable it)`, or
// returns ok = false.
func (l *lowerer) lowerIteratorCall(x *parse.CallExpr) (value, bool) {
	if elem, ok := l.cr.IteratorNext[x]; ok {
		return l.lowerIteratorNext(x, elem), true
	}
	src, ok := l.iteratorSource(x)
	if !ok {
		return value{}, false
	}
	stride := "1"
	if ti := l.cr.TypeOf[src]; ti != nil && ti.Kind == check.TkCollection && len(ti.Params) == 2 {
		stride = "2" // a Map's entries are key, value cell pairs
	}
	seq := coerce(l.b, l.lowerExprV(src), "ptr")
	return value{reg: l.iteratorOver(seq, l.cr.TypeOf[src], stride), ty: "ptr"}, true
}

// iteratorOver is a new iterator cell over the sequence seq at its first
// position: the cell takes a reference of its own to seq (finding #890:
// the sequence outlives the binding that owned it; a bounded inline block
// is immortal, the Store's dup leaves it unchanged), given back when the
// cell's last holder drops it (iterCellWalk).
func (l *lowerer) iteratorOver(seq string, srcTI *check.TypeInfo, stride string) string {
	if l.orderedMap(srcTI) {
		// a Map iterates ascending: the cell's own reference to it, or to
		// a settled copy when it is shared with a pending run (finding
		// #2091)
		return l.newIteratorCell(l.emitCollOrderedOwned(seq), "0", stride)
	}
	if srcTI != nil && l.holdsEnds(srcTI, 0) {
		l.walkHeld("retain", value{reg: seq, ty: "ptr"}, srcTI)
	} else {
		// (an Iterable(T) or a generator's result: its List)
		l.ensureStoreHelpers()
		l.b.Emit("call void @brava_store_dup(ptr %s)", seq)
	}
	return l.newIteratorCell(seq, "0", stride)
}

// isIteratorCell reports whether ti is the type of a compiler-provided
// iterator (ListIterator(T), SetIterator(T), CollectionIterator(K, V), an
// Iterator(T) of an Iterable): an instance of the Iterator contract.
func (l *lowerer) isIteratorCell(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkContract || len(ti.Params) == 0 || resultInst(ti) {
		return false
	}
	base := ti.InstanceOf
	if base == nil {
		base = l.cr.GenericBase(ti)
	}
	if base == nil {
		return false
	}
	if base == l.cr.IteratorContract {
		return true
	}
	for _, ext := range l.externs {
		if ext.CR != nil && base == ext.CR.IteratorContract {
			return true
		}
	}
	return false
}

// iterCellDesc is the descriptor of an iterator cell: an object whose
// children are its source's reference (iterCellChildren).
func (l *lowerer) iterCellDesc() string {
	if !l.iterCellType {
		l.iterCellType = true
		l.b.Mod.AddTypeDecl("%brava.itercell = type { ptr, i64, i64 }")
	}
	return l.storeDescriptor("brava.itercell", storeKindObject, "Iterator", false, l.iterCellChildren)
}

// iterCellChildren is the function `void (ptr cell)` that gives back the
// reference the cell holds to its source sequence: its last holder's drop
// frees it (seq_free releases its slots by its own descriptor).
func (l *lowerer) iterCellChildren() string {
	name := "@brava_itercell_children"
	if !l.partFns[name] {
		l.notePartFn(name)
		l.ensureStoreHelpers()
		// (the source is a List, or an Iterable's iteration, lazy.go:
		// released by its header)
		l.ensureExtern("@brava_rt_store_release")
		l.b.Mod.AddGlobal(`define internal void @brava_itercell_children(ptr %c) {
entry:
  %s = load ptr, ptr %c
  call void @brava_rt_store_release(ptr %s)
  ret void
}`)
	}
	return name
}

// iteratorSource returns the source of `iterator(src)` / `src.iterator()`
// when src is a compiler-provided iterable: a List, Set or Map, an
// Iterable(T) value, or a yield-function call. A user type's own
// `iterator` is an ordinary call.
func (l *lowerer) iteratorSource(x *parse.CallExpr) (parse.Expr, bool) {
	var src parse.Expr
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		if f.Name.Name != "iterator" || len(x.Args) != 1 {
			return nil, false
		}
		src = x.Args[0].Value
	case *parse.MemberExpr:
		if f.Member.Name != "iterator" || len(x.Args) != 0 {
			return nil, false
		}
		src = f.Object
	default:
		return nil, false
	}
	if isYieldCall(l.cr, src) {
		return src, true
	}
	ti := l.cr.TypeOf[src]
	if ti == nil {
		return nil, false
	}
	switch ti.Kind {
	case check.TkSequence, check.TkSet, check.TkCollection:
		return src, true
	case check.TkContract:
		// An Iterable(T) value (a yield-function result or a List
		// promoted to Iterable): its runtime value is the sequence.
		if len(ti.Params) == 1 && !l.isIteratorCell(ti) {
			return src, true
		}
	}
	return nil, false
}

// newIteratorCell acquires an iterator cell {seq, pos, stride}, count 1,
// holding the reference to seq its caller took.
func (l *lowerer) newIteratorCell(seq, pos, stride string) string {
	cell := l.b.FreshReg()
	l.emitAcquire(cell, l.iterCellDesc(), fmt.Sprintf("%d", iteratorCellSize))
	l.b.Emit("store ptr %s, ptr %s", seq, cell)
	pp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 1", pp, cell)
	l.b.Emit("store i64 %s, ptr %s", pos, pp)
	sp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 2", sp, cell)
	l.b.Emit("store i64 %s, ptr %s", stride, sp)
	return cell
}

// lowerIteratorNext lowers `next(mutable it)`: `@T`, the element at the
// cell's position, or NONE once the sequence is exhausted; on a hit `it`
// is rebound to the cell one step on. On a Map's CollectionIterator(K,
// V) the element is a fresh KeyValue(K, V) built from the key and value
// cells at pos and pos + 1 (R-17-MAP-9).
func (l *lowerer) lowerIteratorNext(x *parse.CallExpr, elem *check.TypeInfo) value {
	optTy := ir.LLVMType(check.OptionalOf(elem))
	if ti := l.cr.TypeOf[x]; concreteTI(ti) && ti.Kind == check.TkRef {
		optTy = ir.LLVMType(ti)
	}
	slot, ok := l.argSlotAddr(x.Args[0].Value)
	if !ok {
		// The checker admits only a `mutable` binding here
		// (R-00-MUTABLE-15); anything else is a lowerer gap.
		panic("lowerIteratorNext: next(mutable it) on a binding without a slot (§6.4.1)")
	}
	return l.iteratorNextAt(slot.reg, l.cr.TypeOf[x.Args[0].Value], elem, optTy, "")
}

// iteratorNextAt is `next(mutable it)` on the iterator held in the slot
// slotReg, of type itTI: the element (owned, D-RC-12) as optTy, or NONE —
// returned, or (into, the OIR emitter's) stored into the slot into on each
// path. On a hit the slot is rebound to a new cell one step on, which
// takes a reference of its own to the source; the old cell is dropped.
func (l *lowerer) iteratorNextAt(slotReg string, itTI, elem *check.TypeInfo, optTy, into string) value {
	elemTy := l.elemLLVM(elem, nil)
	cell := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: cell, Ty: "ptr", Addr: slotReg})
	seq := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: seq, Ty: "ptr", Addr: cell})
	pp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 1", pp, cell)
	pos := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: pos, Ty: "i64", Addr: pp})
	sp := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 2", sp, cell)
	stride := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: stride, Ty: "i64", Addr: sp})
	list := seq
	if itTI != nil && len(itTI.Params) == 1 && into != "" {
		// an Iterable's iteration: the elements produced so far (lazy.go)
		list = l.lazyCellList(seq, pos)
	}
	n := l.seqCount(list)
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, pos, n)
	takeL := l.b.FreshLabel("iter_next")
	endL := l.b.FreshLabel("iter_next_end")
	from := l.b.Block.Label
	absentL := endL
	if into != "" {
		absentL = l.b.FreshLabel("iter_next_none")
	}
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, takeL, absentL)
	l.b.StartBlock(takeL)
	var present string
	if itTI != nil && len(itTI.Params) == 2 {
		present = l.newKeyValueEntry(seq, pos, itTI.Params[0], itTI.Params[1], elem)
	} else {
		raw := l.seqAt(list, pos)
		v := slotDecode(l.b, raw, elemTy)
		if l.holdsEnds(elem, 0) {
			l.walkHeld("retain", v, elem) // the element is the caller's (D-RC-12)
		}
		present = coerce(l.b, v, optTy)
	}
	np := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, %s", np, pos, stride)
	l.ensureStoreHelpers()
	l.b.Emit("call void @brava_store_dup(ptr %s)", seq) // the new cell's own reference
	ncell := l.newIteratorCell(seq, np, stride)
	if itTI == nil || !l.isIteratorCell(itTI) {
		panic("iteratorNextAt: next(mutable it) on an iterator the lowerer does not type (§6.4.1)")
	}
	// the old cell is given back, then the slot holds the new one
	l.walkHeld("release", value{reg: cell, ty: "ptr"}, itTI)
	l.b.Emit("store ptr %s, ptr %s", ncell, slotReg)
	absent := "null"
	if len(optTy) > 0 && optTy[0] == '{' {
		absent = "zeroinitializer" // the inline box with its flag clear
	}
	if into != "" {
		// the result written into its slot on each path (the OIR's
		// variable): the element moves in, or NONE
		l.b.Emit("store %s %s, ptr %s", optTy, present, into)
		l.b.Emit("br label %%%s", endL)
		l.b.StartBlock(absentL)
		l.b.Emit("store %s %s, ptr %s", optTy, absent, into)
		l.b.Emit("br label %%%s", endL)
		l.b.StartBlock(endL)
		return value{}
	}
	takeEnd := l.b.Block.Label
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
	r := l.b.FreshReg()
	l.b.Emit("%s = phi %s [ %s, %%%s ], [ %s, %%%s ]", r, optTy, absent, from, present, takeEnd)
	return value{reg: r, ty: optTy}
}

// newKeyValueEntry allocates the KeyValue(K, V) group for the Map entry
// whose key cell is at pos and value cell at pos + 1 of seq (R-17-MAP-9),
// storing each field the way a `KeyValue(key = k, value = v)`
// construction does. Returns the group pointer.
func (l *lowerer) newKeyValueEntry(seq, pos string, kt, vt, kv *check.TypeInfo) string {
	gl, ok := l.layoutForTypeInfo(kv)
	if !ok {
		panic("newKeyValueEntry: no layout for Collections.KeyValue (R-17-MAP-9)")
	}
	ki, kok := gl.fieldIndex("key")
	vi, vok := gl.fieldIndex("value")
	if !kok || !vok || len(gl.fieldNames) != 2 {
		panic("newKeyValueEntry: KeyValue layout is not {key, value} (R-17-MAP-9)")
	}
	obj := l.allocObject(gl)
	store := func(cellPos string, idx int, ft *check.TypeInfo) {
		raw := l.seqAt(seq, cellPos)
		v := slotDecode(l.b, raw, l.elemLLVM(ft, nil))
		if l.holdsEnds(ft, 0) {
			l.walkHeld("retain", v, ft) // the entry holds a reference of its own
		}
		fty := gl.fieldTypes[idx]
		fv := coerce(l.b, v, fty)
		fp := l.fieldGEP(gl, obj, idx)
		l.storeField(gl, fp, idx, fv)
	}
	store(pos, ki, kt)
	vpos := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", vpos, pos)
	store(vpos, vi, vt)
	return obj
}
