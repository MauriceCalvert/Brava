package lower

import (
	"bravac/lower/facts"
	"bravac/lower/ir"
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// emitBoundedCheck panics RangeOverflow when the bounded collection v,
// of bounded type bt, holds more than bt's capacity (R-17-BOUNDED-3,
// finding #530): the run-time form of the growth obligation `require
// count(s) < Capacity`, which the prover discharges statically. A
// bounded value shares its counterpart's representation, so its size is
// the counterpart's count.
func (l *lowerer) emitBoundedCheck(v value, bt *check.TypeInfo) {
	p := coerce(l.b, v, "ptr")
	bt = check.AsList(bt) // a BoundedString is a BoundedList(CodePoint, N)
	var n string
	switch bt.Kind {
	case check.TkClass:
		// A BoundedPriorityQueue: the queue's heap sequence is its
		// `items` field (collections_priority_queue.brava, finding #580).
		slot := 0
		typeName := "PriorityQueue"
		if gl, ok := l.layoutForTypeInfo(bt); ok {
			typeName = gl.typeName
			if i, ok := gl.fieldIndex("items"); ok {
				slot = gl.slot(i)
			}
		}
		fp := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 %d", fp, typeName, p, slot)
		heap := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: heap, Ty: "ptr", Addr: fp})
		n = l.seqCount(heap)
	case check.TkCollection:
		// A Map's sequence holds a key and a value per entry.
		raw := l.seqCount(p)
		n = l.b.FreshReg()
		l.b.Emit("%s = sdiv i64 %s, 2", n, raw)
	default:
		n = l.seqCount(p)
	}
	over := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt i64 %s, %d", over, n, bt.BoundedCap)
	failL := l.b.FreshLabel("bounded_full")
	okL := l.b.FreshLabel("bounded_ok")
	l.checkBranch(facts.CheckLimit, over, false, okL, failL, panicWith(fmt.Sprintf("RangeOverflow: the result exceeds the capacity %d of its bounded type", bt.BoundedCap)))
	l.b.StartBlock(okL)
}

// boundedConversion reports the counterpart conversion x of a bounded
// collection (lowerBoundedConversion) and returns its operand.
func (l *lowerer) boundedConversion(x *parse.CallExpr) (parse.Expr, bool) {
	// The method form `b.to_set()` is the free call (chain.md; FX8: it
	// had no lowering).
	var name string
	var recv parse.Expr
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		if len(x.Args) != 1 {
			return nil, false
		}
		name, recv = f.Name.Name, x.Args[0].Value
	case *parse.MemberExpr:
		if len(x.Args) != 0 {
			return nil, false
		}
		if obj, ok := f.Object.(*parse.IdentExpr); ok {
			if s := l.cr.Refs[obj]; s != nil && (s.Kind == check.SymPackage || s.Kind == check.SymType) {
				return nil, false
			}
		}
		name, recv = f.Member.Name, f.Object
	default:
		return nil, false
	}
	switch name {
	case "to_list", "to_set", "to_map", "to_string":
	default:
		return nil, false
	}
	src := l.exprTypeInfo(recv)
	if !check.IsBounded(src) {
		return nil, false
	}
	// Only the counterpart conversion shares the representation: a
	// BoundedList's to_set is Query's (sorted, without duplicates), not the
	// same value (FX7 sweep).
	// (a BoundedString is a BoundedList(CodePoint, N): its to_string and
	// to_list are the List it is, R-03-STRING-4)
	want := map[string]check.TypeKind{"to_list": check.TkSequence, "to_set": check.TkSet,
		"to_map": check.TkCollection, "to_string": check.TkSequence}[name]
	if check.AsList(src).Kind != want {
		return nil, false
	}
	if rt := l.exprTypeInfo(x); rt == nil || check.IsBounded(rt) {
		return nil, false
	}
	return recv, true
}

// lowerBoundedConversion lowers to_list / to_set / to_map / to_string of
// a bounded collection (R-17-BOUNDED-2): the unbounded counterpart. A
// bounded value shares its counterpart's representation and values are
// immutable, so the counterpart is the same value.
func (l *lowerer) lowerBoundedConversion(x *parse.CallExpr) (value, bool) {
	recv, ok := l.boundedConversion(x)
	if !ok {
		return value{}, false
	}
	v := l.lowerExprV(recv)
	p := coerce(l.b, v, "ptr")
	// The result is owned like every library result (D-RC-12): a
	// reference of its own to the same value, which its holder drops. An
	// inline block is immortal.
	l.ensureStoreHelpers()
	l.b.Emit("call void @brava_store_dup(ptr %s)", p)
	return value{reg: p, ty: "ptr"}, true
}
