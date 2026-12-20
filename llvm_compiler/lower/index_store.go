package lower

import (
	"bravac/check"
)

// Subscript stores (finding #562).
//
// `xs[i] = v` is `xs = "[]="(xs, i, v)` and `m[k] = v` is
// `m = put(m, k, v)` (§0.3.1 rule 1, §17.1): a persistent update of the
// base binding only. `g[i][j] = v` is `g[i] = "[]="(g[i], j, v)`, and so
// on down the chain. The update is done in place on the root's handle
// when the sharing analysis proved the root the sole holder of it
// (LivenessResult.StoreInPlace) or the root is a `mutable` binding
// (R-00-MUTABLE-18); otherwise the collection is cloned, the clone
// updated and the root rebound to it. An inner level of a chain is an
// element, which other elements, bindings or collections may hold, so it
// is always cloned and the clone stored into the level above.

// storeLevel is one subscript of a store chain: the collection value it
// indexes, that collection's type and the lowered index or key.
type storeLevel struct {
	coll value
	ti   *check.TypeInfo
	key  value
	// known: coll is the block of a frame local of type ti, whose slots
	// have its element type's width by construction (finding #1774)
	known bool
}

// storeAt stores v at lv's index of lv.coll, in place or into a copy, and
// returns the updated collection.
func (l *lowerer) storeAt(lv storeLevel, v value, inPlace, counted bool) value {
	if lv.ti != nil && lv.ti.Kind == check.TkCollection {
		v = l.toSlotForm(v, mapVal(lv.ti))
		var r value
		// An in-place put gives back the reference of the value it
		// overwrites (the runtime put, phase P3, finding #793 bullet 3).
		r = l.emitCollPut(lv.ti, lv.coll, lv.key, v, inPlace)
		if check.IsBounded(lv.ti) {
			// A put of a new key grows a BoundedMap (R-17-BOUNDED-3,
			// finding #530).
			l.emitBoundedCheck(r, lv.ti)
		}
		return r
	}
	arr := coerce(l.b, lv.coll, "ptr")
	if !inPlace {
		arr = coerce(l.b, l.emitCollCloneTI(value{reg: arr, ty: "ptr"}, lv.ti), "ptr")
	}
	idxReg := coerce(l.b, lv.key, "i64")
	if lv.ti != nil && lv.ti.Kind == check.TkSequence {
		v = l.toSlotForm(v, setElemType(lv.ti))
	}
	arg := slotEncode(l.b, v) // bit-preserve a real element (#284)
	// Finding #106: 1-based source subscript, 0-based runtime seq_set.
	idxMinus := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, 1", idxMinus, idxReg)
	var setElem *check.TypeInfo
	if lv.ti != nil && lv.ti.Kind == check.TkSequence {
		setElem = setElemType(lv.ti)
	}
	if ref, ok := l.emitInlineSeqSlotK(arr, idxMinus, setElem, lv.known && inPlace); ok {
		// a Word or Real slot: checked and stored in the frame, no call
		// (finding #1165), at the width its type gives it (finding #1540)
		ref.store(arg)
	} else {
		// any other slot: the same check and store, the runtime's seq_set
		// inline (rt_accessors.go)
		l.seqSet(arr, idxMinus, arg)
	}
	return value{reg: arr, ty: "ptr"}
}

// emitCollCloneTI is emitCollClone with the collection's type when the
// caller knows it: a List of a Word or Real element is copied by the
// typed operation.
func (l *lowerer) emitCollCloneTI(v value, ti *check.TypeInfo) value {
	if r, ok := l.emitTypedSeqPtr("seq_clone", listElem(ti), "ptr "+coerce(l.b, v, "ptr")); ok {
		return value{reg: r, ty: "ptr"}
	}
	if r, ok := l.emitTypedColl("coll_clone", "ptr", ti, "ptr "+coerce(l.b, v, "ptr")); ok {
		return value{reg: r, ty: "ptr"}
	}
	l.ensureExtern("@brava_rt_seq_clone")
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_rt_seq_clone(ptr %s)", r, coerce(l.b, v, "ptr"))
	return value{reg: r, ty: "ptr"}
}
