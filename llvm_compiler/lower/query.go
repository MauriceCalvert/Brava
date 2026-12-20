package lower

// Query DSL combinator lowering (finding #47 M8+).
//
// Combinator method calls (`xs.where(p)`, `xs.select(f)`, ...) are
// recognised early in lowerCall and dispatched here so the implicit
// element-binding context is established before the predicate /
// projection argument is lowered. Without this dispatch, the bare
// identifiers in the argument (e.g. `score` in `where(score >= 90)`)
// lower via lowerIdent's unresolved-name fallback to vZero, producing
// IR that constant-folds the predicate against 0.
//
// M8a (this commit) implements the eager `where` combinator inline:
// allocate a fresh List, walk the source, evaluate the predicate
// against each element under a pushed DSL context, append matches.
// The result is a real List(T) pointer that downstream `.count()` /
// iteration consume via the existing runtime helpers.
//
// Subsequent milestones (M8b–M8e) extend this dispatch with `select`,
// `order_by`, alias-form binding, and short-circuit aggregates.

import (
	"bravac/lower/facts"
	"fmt"
	"math/big"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
)

// lowerQueryDSLCall handles Query DSL combinator method calls. Returns
// (val, true) when the call was handled and (zero, false) when the
// caller should fall through to the generic call-lowering path.
func (l *lowerer) lowerQueryDSLCall(x *parse.CallExpr) (value, bool) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return value{}, false
	}
	name := mem.Member.Name
	// Two families dispatch here: DSL combinators that take an
	// element-bound predicate / projection (isQueryDSLMethodLower)
	// and non-DSL terminal / passthrough operators that operate on
	// the seq value directly (to_list / to_sequence; M8e adds the
	// short-circuit aggregates).
	if !isQueryDSLMethodLower(name) && !isQueryPassthroughOp(name) &&
		!isQueryAggregateLower(name) {
		return value{}, false
	}
	elemName, elemType := l.receiverElemInfo(mem.Object)
	_, _, isMapSrc := l.receiverMapInfo(mem.Object)
	if elemName == "" && elemType == nil && !isMapSrc &&
		(isQueryDSLMethodLower(name) || isQueryAggregateLower(name)) {
		// DSL combinators need an element type to push onto the
		// stack; without one, the predicate / projection cannot
		// resolve and the dispatch is a no-op. Fall through to the
		// generic path so the error surface stays consistent. A Map
		// source carries its key/value types instead (finding #302).
		return value{}, false
	}
	switch name {
	case "where":
		if len(x.Args) != 1 {
			return value{}, false
		}
		// Finding #302 — query over a Map source: the coll seq stores
		// (key, value) pairs at even/odd slots, so the combinators need
		// the stride-2 pair-aware loops.
		if keyTI, valTI, isMap := l.receiverMapInfo(mem.Object); isMap {
			return l.lowerWhereMap(x, mem, keyTI, valTI), true
		}
		return l.lowerWhere(x, mem, elemName, elemType), true
	case "select":
		if len(x.Args) != 1 {
			return value{}, false
		}
		if keyTI, valTI, isMap := l.receiverMapInfo(mem.Object); isMap {
			return l.lowerSelectMap(x, mem, keyTI, valTI), true
		}
		return l.lowerSelect(x, mem, elemName, elemType), true
	case "flat_map":
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerFlatMap(x, mem, elemName, elemType), true
	case "order_by":
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerOrderBy(x, mem, elemName, elemType, false), true
	case "order_by_descending":
		// Finding #249 — descending order_by: same key extraction, the sort
		// kernel inverts the comparison (stable; never reverses the output).
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerOrderBy(x, mem, elemName, elemType, true), true
	case "then_by":
		// Finding #247 — secondary (and further) sort levels. The
		// order_by(.then_by)* chain is fused and lowered as one
		// least-significant-first sequence of stable keyed sorts
		// (LSD radix), so the result is ordered lexicographically by
		// (level0, level1, …) with source order the final tiebreak.
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerThenBy(x, mem, elemName, elemType)
	case "any":
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerAnyAll(x, mem, elemName, elemType, false), true
	case "all":
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerAnyAll(x, mem, elemName, elemType, true), true
	case "take":
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerTake(x, mem), true
	case "single":
		// Terminal aggregate, no element-bound argument. Finding #123 M3.
		if len(x.Args) != 0 {
			return value{}, false
		}
		return l.lowerSingle(mem), true
	case "sum":
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerSumAverage(x, mem, elemName, elemType, false), true
	case "average":
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerSumAverage(x, mem, elemName, elemType, true), true
	case "min":
		// Terminal aggregate over the element's own Comparable order;
		// no element-bound argument. Finding #287.
		if len(x.Args) != 0 {
			return value{}, false
		}
		return l.lowerMinMax(mem, elemType, false), true
	case "max":
		if len(x.Args) != 0 {
			return value{}, false
		}
		return l.lowerMinMax(mem, elemType, true), true
	case "min_by":
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerMinMaxBy(x, mem, elemName, elemType, false), true
	case "max_by":
		if len(x.Args) != 1 {
			return value{}, false
		}
		return l.lowerMinMaxBy(x, mem, elemName, elemType, true), true
	case "to_list", "to_sequence":
		if len(x.Args) != 0 {
			return value{}, false
		}
		// Identity on the eager List representation. M8a / M8b
		// combinators already produce a real List(T); the
		// `to_list()` terminator was authored against a lazy
		// Iterable surface (Query.to_list materialises). On the
		// eager substrate it is a no-op — return the receiver as
		// ptr.
		return value{reg: l.lowerQuerySource(mem.Object), ty: "ptr"}, true
	case "from":
		// §9.6.3 query element binder. `.from(name)` introduces the
		// element name for the rest of the chain but does not transform
		// the sequence — it lowers to identity on the source. The bound
		// name resolves downstream through the element-binding path
		// (receiverElemInfo treats `from` as element-preserving, and
		// lowerDSLIdent binds bare element references). Map two-binder
		// `.from(k, v)` element destructuring is a follow-on unit.
		return value{reg: l.lowerQuerySource(mem.Object), ty: "ptr"}, true
	}
	return value{}, false
}

// elementLLVMType returns the LLVM type used for the per-element slot
// inside the DSL combinator loop body. Group / class elements are
// passed as a ptr to the object; scalar elements (range subtypes,
// Byte, Boolean, real) use their native LLVM type. The seq backing
// store always holds an i64 per slot; the caller unpacks via inttoptr
// for ptr types and a direct cast for scalars.
//
// When ti is nil but elemName is non-empty (the AST-fallback path
// where the checker did not surface a usable TypeInfo for the element
// but the lowerer recovered the type's source-level name), the name
// is consulted against l.groupLayouts: a known group / class layout
// dictates ptr, everything else defaults to i64.
func (l *lowerer) elementLLVMType(elemName string, ti *check.TypeInfo) string {
	if ti != nil {
		switch ti.Kind {
		case check.TkGroup, check.TkClass:
			return "ptr"
		}
		if t := ir.LLVMType(ti); t != "" {
			return t
		}
	}
	if elemName != "" {
		if _, ok := l.groupLayouts[elemName]; ok {
			return "ptr"
		}
	}
	return "i64"
}

// unpackElem converts the raw i64 returned by brava_rt_seq_at into
// a value typed for the DSL element layout: ptr (via inttoptr) for
// group / class elements, the i64 as-is when the element type
// resolves to i64 or is unknown, and a truncated narrow integer for
// i1 / i8 / i16 / i32. Used by lowerWhere / lowerSelect /
// lowerOrderBy when building the per-iteration DSL element value.
func (l *lowerer) unpackElem(rawI64Reg, elemLLTy string) value {
	switch elemLLTy {
	case "ptr":
		r := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", r, rawI64Reg)
		return value{reg: r, ty: "ptr"}
	case "i64", "":
		return value{reg: rawI64Reg, ty: "i64"}
	case "i128":
		// A 128-bit element (a wide range, a delta): the slot holds a
		// pointer to its box (slotEncode, isBoxedElem).
		return unbox128(l.b, rawI64Reg)
	case "double":
		// a real element is stored as its bit pattern (slotEncode, #284;
		// finding #837: `trunc i64 to double` is invalid IR)
		return slotDecode(l.b, rawI64Reg, "double")
	default:
		if isInlineOpt(elemLLTy) {
			return slotDecode(l.b, rawI64Reg, elemLLTy) // the option's box (finding #1005)
		}
		r := l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to %s", r, rawI64Reg, elemLLTy)
		return value{reg: r, ty: elemLLTy}
	}
}

// widenToI64 widens an arbitrary lowered value to i64 storage as
// required by the i64-slot seq backing store. Ptr → ptrtoint, i1 →
// zext, i8/i16/i32 → sext (signed widening matches the bounded-
// range subtype storage convention), i64 → identity. Used by
// lowerSelect for the projection-result append, and by lowerOrderBy
// for the key-extract comparison + element-slot swap.
func (l *lowerer) widenToI64(v value) string {
	switch v.ty {
	case "i64":
		return v.reg
	case "ptr":
		r := l.b.FreshReg()
		l.b.Emit("%s = ptrtoint ptr %s to i64", r, v.reg)
		return r
	case "i1":
		r := l.b.FreshReg()
		l.b.Emit("%s = zext i1 %s to i64", r, v.reg)
		return r
	case "i8", "i16", "i32":
		r := l.b.FreshReg()
		l.b.Emit("%s = sext %s %s to i64", r, v.ty, v.reg)
		return r
	}
	if isInlineOpt(v.ty) {
		return slotEncode(l.b, v) // an option is boxed (finding #1005)
	}
	return coerce(l.b, v, "i64")
}

// extractDSLKey pushes a DSL context with elemVal, lowers the key /
// projection expression, pops the context, and returns the lowered
// value. The caller is responsible for widening / coercing to the
// target storage type. Used by lowerSelect and lowerOrderBy.
func (l *lowerer) extractDSLKey(elemName string, elemType *check.TypeInfo, elemVal value, keyArg parse.Expr) value {
	l.pushDSL(dslContext{
		elemTypeName: elemName,
		elemType:     elemType,
		elemValue:    elemVal,
	})
	v := l.lowerExprV(keyArg)
	l.popDSL()
	return v
}

// lowerQuerySource lowers the source object of a query combinator to a
// runtime sequence pointer (an i64-slot `@brava_rt_seq_*` object).
//
// A `Range` source has no sequence representation — a RangeExpr lowers to
// vNull and a `T'range` AttrExpr to vZero — so `coerce(..., "ptr")` on it
// yields a null/garbage pointer that the combinators' `brava_rt_seq_length`
// then dereferences, segfaulting (#293). When the source is a range whose
// bounds are recoverable (a literal `lo..hi`, a `T'range` attribute, or an
// identifier bound to a const-init Range), it is materialised here into a
// fresh seq by iterating its inclusive bounds. Every other source keeps the
// original behaviour: lower and coerce to ptr.
func (l *lowerer) lowerQuerySource(obj parse.Expr) string {
	if l.isRangeValueExpr(obj) {
		return l.materialiseRangeInto(obj, nil) // finding #1075
	}
	return coerce(l.b, l.lowerExprV(obj), "ptr")
}

// wideCourier stands for a 128-bit value whose own type does not say so
// (an `Integral` courier at 128 bits): a slot holding one holds its box.
var wideCourier = &check.TypeInfo{Kind: check.TkIntegral, HwBits: 128, HwSigned: true, WideLow: big.NewInt(-1), WideHigh: big.NewInt(1)}

// dropFreshSource gives back, after a query step that built its own result
// from it, the step's source reg when this lowering computed it: a call's
// or a concatenation's value, owned by its computation (D-RC-12: every
// result is owned; the step only read it). An operand the OIR gives
// (exprOverride) and a read of a binding, a field or an element are
// borrowed. The form decides, never the callee's name (W5).
func (l *lowerer) dropFreshSource(obj parse.Expr, reg string) {
	if _, given := l.exprOverride[obj]; given {
		return
	}
	switch obj.(type) {
	case *parse.CallExpr, *parse.ConcatExpr:
		l.dropSeq(value{reg: reg, ty: "ptr"})
	}
}

// materialiseRangeSeq emits a fresh `@brava_rt_seq_*` object holding the
// inclusive integers lo..hi (one i64 slot each), returning the seq ptr
// register. An empty range (lo > hi) yields an empty seq — no iterations,
// matching R-09-RANGE-5. lo/hi are LLVM i64 operands (register or
// immediate).
func (l *lowerer) materialiseRangeSeq(lo, hi string) string {
	// The walk stops at hi before stepping, so a bound at the word's
	// extreme never wraps (finding #1075).
	return l.materialiseRangeParts(rangeParts{lo: lo, hi: hi, bty: "i64"})
}

// lowerWhere emits the inline eager-filter loop for `xs.where(p)`.
// The result is a fresh List(T) ptr containing the elements for
// which the predicate evaluated true. Element-binding context is
// pushed before the predicate is lowered so bare identifiers in the
// predicate resolve to element field loads.
func (l *lowerer) lowerWhere(x *parse.CallExpr, mem *parse.MemberExpr, elemName string, elemType *check.TypeInfo) value {
	seqReg := l.lowerQuerySource(mem.Object)

	resReg := l.b.FreshReg()
	l.emitQuerySeqNew(resReg, x, check.TkSequence, elemType)

	lenReg := l.seqCount(seqReg)

	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)

	headL := l.b.FreshLabel("where_head")
	bodyL := l.b.FreshLabel("where_body")
	matchL := l.b.FreshLabel("where_match")
	contL := l.b.FreshLabel("where_cont")
	doneL := l.b.FreshLabel("where_done")

	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, doneL)

	l.b.StartBlock(bodyL)
	rawElem := l.seqAt(seqReg, iV)

	elemLLTy := l.elementLLVMType(elemName, elemType)
	elemVal := l.unpackElem(rawElem, elemLLTy)

	predV := l.extractDSLKey(elemName, elemType, elemVal, x.Args[0].Value)
	predI1 := asI1(l.b, predV)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", predI1, matchL, contL)

	l.b.StartBlock(matchL)
	l.emitAppendSlot(resReg, rawElem, elemType)
	l.b.Emit("br label %%%s", contL)

	l.b.StartBlock(contL)
	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)

	l.b.StartBlock(doneL)
	l.dropFreshSource(mem.Object, seqReg)
	return value{reg: resReg, ty: "ptr"}
}

// pushMapDSL pushes the two-binder Map element context (finding
// #302): the entry's key/value values and the `.from(k, v)` binder
// names recovered from the chain head. elemValue carries the VALUE
// (so the implicit `it` denotes the value); keyValue the key.
func (l *lowerer) pushMapDSL(mem *parse.MemberExpr, keyTI, valTI *check.TypeInfo, keyVal, valVal value) {
	keyName, valName := "", ""
	if binders := chainFromBinders(mem.Object); len(binders) == 2 {
		keyName, valName = binders[0], binders[1]
	}
	elemName := ""
	if valTI != nil {
		elemName = check.DisplayName(l.cr, valTI)
	}
	l.pushDSL(dslContext{
		elemTypeName: elemName,
		elemType:     valTI,
		elemValue:    valVal,
		keyName:      keyName,
		valName:      valName,
		keyValue:     keyVal,
		keyType:      keyTI,
		isMap:        true,
	})
}

// lowerWhereMap emits the stride-2 eager-filter loop for `m.where(p)`
// over a Map source (finding #302). The coll seq stores (key, value)
// pairs at even/odd slots; a matching entry's BOTH slots are appended,
// so the result is itself map-shaped and composes with a downstream
// `select` / `contains_key` / iteration.
func (l *lowerer) lowerWhereMap(x *parse.CallExpr, mem *parse.MemberExpr, keyTI, valTI *check.TypeInfo) value {
	source := l.lowerQuerySource(mem.Object)
	seqReg := l.emitCollOrdered(source) // a Map's pairs walk ascending (finding #2091)

	resReg := l.b.FreshReg()
	l.emitQuerySeqNew(resReg, x, check.TkCollection, keyTI, valTI)
	lenReg := l.seqCount(seqReg)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)

	headL := l.b.FreshLabel("mwhere_head")
	bodyL := l.b.FreshLabel("mwhere_body")
	matchL := l.b.FreshLabel("mwhere_match")
	contL := l.b.FreshLabel("mwhere_cont")
	doneL := l.b.FreshLabel("mwhere_done")

	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, doneL)

	l.b.StartBlock(bodyL)
	rawKey := l.seqAt(seqReg, iV)
	iv1 := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", iv1, iV)
	rawVal := l.seqAt(seqReg, iv1)
	keyV := l.unpackElem(rawKey, ir.LLVMType(keyTI))
	valV := l.unpackElem(rawVal, ir.LLVMType(valTI))

	l.pushMapDSL(mem, keyTI, valTI, keyV, valV)
	predV := l.lowerExprV(x.Args[0].Value)
	l.popDSL()
	predI1 := asI1(l.b, predV)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", predI1, matchL, contL)

	l.b.StartBlock(matchL)
	l.emitAppendSlot(resReg, rawKey, keyTI)
	l.emitAppendSlot(resReg, rawVal, valTI)
	l.b.Emit("br label %%%s", contL)

	l.b.StartBlock(contL)
	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 2", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)

	l.b.StartBlock(doneL)
	l.emitCollOrderedDone(source, seqReg)
	l.dropFreshSource(mem.Object, source)
	return value{reg: resReg, ty: "ptr"}
}

// lowerSelectMap emits the stride-2 eager-projection loop for
// `m.select(p)` over a Map source (finding #302). The projection
// reads the bound key/value and collapses each entry to a single
// slot, so the result is a plain List.
func (l *lowerer) lowerSelectMap(x *parse.CallExpr, mem *parse.MemberExpr, keyTI, valTI *check.TypeInfo) value {
	source := l.lowerQuerySource(mem.Object)
	seqReg := l.emitCollOrdered(source) // a Map's pairs walk ascending (finding #2091)

	resReg := l.b.FreshReg()
	l.emitProjectionSeqNew(resReg, x)
	lenReg := l.seqCount(seqReg)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)

	headL := l.b.FreshLabel("msel_head")
	bodyL := l.b.FreshLabel("msel_body")
	doneL := l.b.FreshLabel("msel_done")

	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, doneL)

	l.b.StartBlock(bodyL)
	rawKey := l.seqAt(seqReg, iV)
	iv1 := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", iv1, iV)
	rawVal := l.seqAt(seqReg, iv1)
	keyV := l.unpackElem(rawKey, ir.LLVMType(keyTI))
	valV := l.unpackElem(rawVal, ir.LLVMType(valTI))

	l.pushMapDSL(mem, keyTI, valTI, keyV, valV)
	projV := l.lowerExprV(x.Args[0].Value)
	l.popDSL()
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", resReg, l.projSlot(projV))

	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 2", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)

	l.b.StartBlock(doneL)
	l.emitCollOrderedDone(source, seqReg)
	l.dropFreshSource(mem.Object, source)
	return value{reg: resReg, ty: "ptr"}
}

// lowerSelect emits the inline eager-projection loop for
// `xs.select(projection)`. The result is a fresh List(R) ptr whose
// elements are the projection's value for each input element.
// Element-binding context is pushed before the projection is
// lowered so bare identifiers resolve to element field loads
// (M8a substrate).
//
// Projection result type is read from the lowered value's `ty`
// field, not from cr.TypeOf — the DSL fallback path leaves the
// projection AST node un-typed by the checker. seq stores i64 per
// slot; ptr / narrow-int projections are widened to i64 before
// seq_append.
func (l *lowerer) lowerSelect(x *parse.CallExpr, mem *parse.MemberExpr, elemName string, elemType *check.TypeInfo) value {
	seqReg := l.lowerQuerySource(mem.Object)

	resReg := l.b.FreshReg()
	l.emitProjectionSeqNew(resReg, x)
	newBlk, newAt := l.b.Block, len(l.b.Block.Lines)-1

	lenReg := l.seqCount(seqReg)

	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)

	headL := l.b.FreshLabel("sel_head")
	bodyL := l.b.FreshLabel("sel_body")
	contL := l.b.FreshLabel("sel_cont")
	doneL := l.b.FreshLabel("sel_done")

	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, doneL)

	l.b.StartBlock(bodyL)
	rawElem := l.seqAt(seqReg, iV)

	elemLLTy := l.elementLLVMType(elemName, elemType)
	elemVal := l.unpackElem(rawElem, elemLLTy)

	projV := l.extractDSLKey(elemName, elemType, elemVal, x.Args[0].Value)
	if want := l.cr.SelectNarrow[x]; want != nil {
		// The Integral courier projection takes the element type of the
		// collection its stream binds to: each value is range-checked
		// there (RangeOverflow, R-02-SUBTYPE_ASSIGN-4, finding #1217) and
		// brought to that type's storage.
		projV = l.toBindStorage(projV, x.Args[0].Value, want)
		l.emitNarrowCheckFrom(want, projV, x.Args[0].Value)
	}
	if projV.ty == "i128" {
		if l.boxedSelects == nil {
			l.boxedSelects = map[*parse.CallExpr]bool{}
		}
		l.boxedSelects[x] = true
		// The projection's value is 128 bits wide (an `Integral` courier
		// the checker typed by its kind, not its width): each slot holds
		// the box projSlot makes, the result's own, so the List is
		// described as one of boxes.
		if newAt >= 0 && strings.Contains(newBlk.Lines[newAt], resReg+" = call ptr @brava_rt_seq_new_") {
			l.ensureExtern("@brava_rt_seq_new_desc")
			newBlk.Lines[newAt] = fmt.Sprintf("  %s = call ptr @brava_rt_seq_new_desc(i64 ptrtoint (ptr %s to i64))",
				resReg, l.collDescriptorOf(check.TkSequence, wideCourier))
		}
	}
	projI64 := l.projSlot(projV)
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", resReg, projI64)
	l.b.Emit("br label %%%s", contL)

	l.b.StartBlock(contL)
	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)

	l.b.StartBlock(doneL)
	l.dropFreshSource(mem.Object, seqReg)
	return value{reg: resReg, ty: "ptr"}
}

// lowerOrderBy emits an inline copy-then-bubble-sort loop for
// `xs.order_by(key)`. The result is a fresh List(T) whose elements
// are the source elements reordered ascending by extracted key.
// Stable: bubble sort with strict-greater comparison preserves the
// source order of equal-key elements.
//
// Key extraction reuses the DSL element-binding substrate: the key
// expression is lowered against a pushed dslContext carrying the
// per-iteration element. Both the j-side and j+1-side compares
// extract independently — there is no key cache (a follow-on
// milestone may add one if the O(n^2) key-recompute becomes
// observable).
//
// Key comparison is integer-only. The key is widened to i64 via
// widenToI64 and compared with `icmp sgt`. String keys / Comparable
// keys with custom < fall through to the source order (no swap)
// because their widened ptr representation does not yield a
// meaningful integer compare; a String-aware order_by lands in a
// later milestone alongside the more general Comparable dispatch.
// lowerOrderBy lowers `xs.order_by(key)` to a single O(n) pre-pass that
// copies the payload and extracts each element's key ONCE into a parallel
// keys list (decorate), then one call to the runtime keyed stable merge
// kernel @brava_rt_seq_sort_keyed (sort), which sorts by key and permutes
// the payload in lockstep; the returned payload list is the result
// (undecorate). This replaces the former inline O(n²) bubble sort that
// re-extracted the key twice per inner-loop iteration (O(n²) key calls).
//
// Key representation by kind: a scalar key is widenToI64'd to its value, a
// String/List key to its pointer (ptrtoint); seqOrderComparator's element-
// kind dispatch becomes the kernel's key_kind discriminant. Finding #239:
// a Real64 key is stored as the double's bit pattern (bitcast, kind 5 —
// fcmp), not the old fptosi truncation that collapsed distinct reals to the
// same integer key; and a group / class key with its own `<` routes to the
// comparator kernel @brava_rt_seq_sort_keyed_cmp, ordering by the resolved
// `<` passed as a function pointer instead of an integer key_kind.
func (l *lowerer) lowerOrderBy(x *parse.CallExpr, mem *parse.MemberExpr, elemName string, elemType *check.TypeInfo, descending bool) value {
	seqReg := l.lowerQuerySource(mem.Object)
	resReg := l.copySeqToFresh(seqReg, elemType)
	l.sortLevel(resReg, x.Args[0].Value, elemName, elemType, descending)
	l.dropFreshSource(mem.Object, seqReg)
	return value{reg: resReg, ty: "ptr"}
}

// lowerOrderByCallForm lowers the call form `order_by(xs, key_of)` /
// `order_by_descending(xs, key_of)` (finding #883, R-17-LIST-9): the chain
// form `xs.order_by(key)` is `order_by(xs, key)` (§17.1.1), but the chain
// form's key is an element-bound expression, while the call form's key is
// a function. The call lowers as the chain with the key expression
// `key_of(it)`, a synthesized call of the function on the bound element,
// typed as the function's result.
func (l *lowerer) lowerOrderByCallForm(x *parse.CallExpr) (value, bool) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || len(x.Args) != 2 || (id.Name.Name != "order_by" && id.Name.Name != "order_by_descending") {
		return value{}, false
	}
	if _, user := l.knownFuncs[id.Name.Name]; user {
		return value{}, false
	}
	fnTI := l.cr.TypeOf[x.Args[1].Value]
	if fnTI == nil || fnTI.Kind != check.TkFunc || len(fnTI.Returns) != 1 {
		return value{}, false
	}
	elemName, elemType := l.receiverElemInfo(x.Args[0].Value)
	if elemName == "" && elemType == nil {
		return value{}, false
	}
	it := &parse.IdentExpr{Name: parse.Ident{Name: "it"}}
	key := &parse.CallExpr{Func: x.Args[1].Value, Args: []parse.Argument{{Value: it}}}
	l.cr.TypeOf[key] = fnTI.Returns[0]
	l.cr.TypeOf[it] = elemType
	seqReg := l.lowerQuerySource(x.Args[0].Value)
	resReg := l.copySeqToFresh(seqReg, elemType)
	l.sortLevel(resReg, key, elemName, elemType, id.Name.Name == "order_by_descending")
	l.dropFreshSource(x.Args[0].Value, seqReg)
	return value{reg: resReg, ty: "ptr"}, true
}

// lowerThenBy lowers the fused `seq.order_by(k0).then_by(k1)…` chain
// (finding #247). It walks the receiver chain back to the base sequence,
// collecting one sort level per `order_by` / `order_by_descending` /
// `then_by` call, then sorts a fresh copy of the base least-significant
// level first (LSD radix). Because @brava_rt_seq_sort_keyed is a STABLE
// keyed sort, applying the levels from the innermost then_by up to the
// order_by yields lexicographic order by (k0, k1, …) with the original
// source order as the final tiebreak — no new multi-key kernel needed.
// Each level re-extracts its key from the current (already-permuted)
// payload, so the keys stay aligned across passes. Returns (zero, false)
// to fall through when the chain is not a pure order_by(.then_by)* shape
// (e.g. a where/select between levels), leaving the generic path to handle
// it.
func (l *lowerer) lowerThenBy(x *parse.CallExpr, mem *parse.MemberExpr, elemName string, elemType *check.TypeInfo) (value, bool) {
	// A level pairs the key expression with its sort direction. Collected
	// outermost-first, which is least-significant-first — exactly the LSD
	// application order.
	type sortLvl struct {
		key  parse.Expr
		desc bool
	}
	levels := []sortLvl{{x.Args[0].Value, false}} // this then_by (ascending)
	cur := mem.Object
	base := parse.Expr(nil)
	for {
		cc, ok := cur.(*parse.CallExpr)
		if !ok {
			return value{}, false
		}
		cm, ok := cc.Func.(*parse.MemberExpr)
		if !ok || len(cc.Args) != 1 {
			return value{}, false
		}
		switch cm.Member.Name {
		case "then_by":
			levels = append(levels, sortLvl{cc.Args[0].Value, false})
			cur = cm.Object
		case "order_by":
			levels = append(levels, sortLvl{cc.Args[0].Value, false})
			base = cm.Object
		case "order_by_descending":
			levels = append(levels, sortLvl{cc.Args[0].Value, true})
			base = cm.Object
		default:
			// then_by must chain directly off order_by / then_by; any
			// other intervening combinator is not fused here.
			return value{}, false
		}
		if base != nil {
			break
		}
	}
	resReg := l.copySeqToFresh(coerce(l.b, l.lowerExprV(base), "ptr"), elemType)
	for _, lv := range levels {
		l.sortLevel(resReg, lv.key, elemName, elemType, lv.desc)
	}
	return value{reg: resReg, ty: "ptr"}, true
}

// copySeqToFresh returns a fresh seq holding the same i64 slot values as
// srcReg, in order. order_by / then_by decorate and sort the copy so the
// source list is left untouched.
func (l *lowerer) copySeqToFresh(srcReg string, elemTI *check.TypeInfo) string {
	resReg := l.b.FreshReg()
	l.emitRTCallAssign(resReg, "ptr @brava_rt_seq_new_like(ptr %s)", srcReg)
	lenReg := l.seqCount(srcReg)
	slot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", slot)
	l.b.Emit("store i64 0, ptr %s", slot)
	head := l.b.FreshLabel("ob_cpy_head")
	body := l.b.FreshLabel("ob_cpy_body")
	done := l.b.FreshLabel("ob_cpy_done")
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(head)
	iReg := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iReg, Ty: "i64", Addr: slot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iReg, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, body, done)
	l.b.StartBlock(body)
	e := l.seqAt(srcReg, iReg)
	l.emitAppendSlot(resReg, e, elemTI)
	nx := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nx, iReg)
	l.b.Emit("store i64 %s, ptr %s", nx, slot)
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(done)
	return resReg
}

// sortLevel extracts keyExpr from every element of resReg (once) into a
// parallel keys list, then sorts resReg in place by those keys via the
// stable keyed kernel. Key representation and comparator-kind dispatch
// match the single-level order_by template: scalar keys widen to i64
// (icmp), Real64 keys store the double bit pattern (kind 5, fcmp), and a
// group / class key routes to the comparator kernel by its own `<`.
func (l *lowerer) sortLevel(resReg string, keyExpr parse.Expr, elemName string, elemType *check.TypeInfo, descending bool) {
	l.sortLevelBy(resReg, keyExpr, elemName, elemType, descending, func(elemVal value) value {
		return l.extractDSLKey(elemName, elemType, elemVal, keyExpr)
	})
}

// sortLevelBy is sortLevel with the key of each element computed by keyOf
// (the old path's DSL key extraction; the OIR emitter's clause evaluator).
func (l *lowerer) sortLevelBy(resReg string, keyExpr parse.Expr, elemName string, elemType *check.TypeInfo, descending bool, keyOf func(value) value) {
	// Comparator discriminant from the key type. For the identity key `it`
	// the checker does not type the keyword (lowerer-only DSL binding), so
	// fall back to elemType — which IS the key type when ordering by the
	// element itself.
	keyTI := l.cr.TypeOf[keyExpr]
	if id, ok := keyExpr.(*parse.IdentExpr); ok {
		if id.Name.Name == "it" {
			keyTI = elemType
		} else if elemType != nil {
			// Bare field key (e.g. `order_by(gpa)` / `order_by(price)`): the DSL
			// key node is a lowerer-only binding, so cr.TypeOf is either unset
			// or — for an implicit element-field access — carries a type that is
			// not the field's own. Resolve against the element group's field
			// list so the key's declared type drives kind dispatch: the
			// comparator arm for a group/class field, the boxed i128 arm for a
			// delta field. Falls through to cr.TypeOf when the name is not a
			// field of the element (a non-field key expression).
			isField := false
			for _, f := range elemType.Fields {
				if f.Name == id.Name.Name && f.Type != nil {
					keyTI = f.Type
					isField = true
					break
				}
			}
			// The element alias of `.from(e)`, which the checker leaves
			// unbound, is the identity key (finding #1148: a Word64 key
			// compared signed).
			if _, bound := l.cr.Refs[id]; !isField && !bound && (keyTI == nil || keyTI.Kind == check.TkBad) {
				keyTI = elemType
			}
		}
	}
	kind := orderByKeyKind(l.seqOrderComparator(keyTI))
	cmpMangled := ""
	if keyTI != nil && (keyTI.Kind == check.TkGroup || keyTI.Kind == check.TkClass) {
		if m, ok := l.groupLtMangled(keyTI); ok {
			cmpMangled = m
		}
	} else if needsDeepLt(keyTI) {
		// a key that is a List of Lists of Lists, of groups (#1620)
		if m, ok := l.slotLtFn(keyTI); ok {
			cmpMangled = m
		}
	}
	elemLLTy := l.elementLLVMType(elemName, elemType)

	keysReg := l.b.FreshReg()
	l.emitSeqNewRaw(keysReg)
	lenReg := l.seqCount(resReg)
	// A delta key is a 128-bit scaled integer that does not fit the i64
	// keys-buffer slot (finding #248). Box each key (16 bytes) into one
	// contiguous block and store the box pointer in the slot; the keyed
	// kernel orders them under kind 6 (raw_delta_lt loads and signed-compares
	// the two boxed i128s). The block is freed after the sort — the kernel
	// only permutes the i64 box pointers, never the boxes, so a single free of
	// the whole block is safe once the sort returns. (A delta read from a
	// group / class field carries its full i128 width here; a delta read from
	// a bare List(delta) element is bounded by the i64 seq element slot, the
	// pre-existing storage limit noted in #261.)
	deltaKey := isBoxedElem(keyTI) // a delta or a wide range (finding #514)
	boxesReg := ""
	if deltaKey {
		szReg := l.b.FreshReg()
		l.b.Emit("%s = shl i64 %s, 4", szReg, lenReg)
		boxesReg = l.b.FreshReg()
		l.ensureExtern("@brava_rt_alloc")
		l.b.Emit("%s = call ptr @brava_rt_alloc(i64 %s)", boxesReg, szReg)
	}
	slot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", slot)
	l.b.Emit("store i64 0, ptr %s", slot)
	head := l.b.FreshLabel("ob_key_head")
	body := l.b.FreshLabel("ob_key_body")
	done := l.b.FreshLabel("ob_key_done")
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(head)
	iReg := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iReg, Ty: "i64", Addr: slot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iReg, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, body, done)
	l.b.StartBlock(body)
	elemReg := l.seqAt(resReg, iReg)
	elemVal := l.unpackElem(elemReg, elemLLTy)
	keyV := keyOf(elemVal)
	realKey := false
	var keyI64 string
	if deltaKey {
		// box[i] = key (i128); the slot holds &box[i].
		offReg := l.b.FreshReg()
		l.b.Emit("%s = shl i64 %s, 4", offReg, iReg)
		boxAddr := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 %s", boxAddr, boxesReg, offReg)
		boxVal := coerce(l.b, keyV, "i128")
		l.b.Emit("store i128 %s, ptr %s", boxVal, boxAddr)
		pi := l.b.FreshReg()
		l.b.Emit("%s = ptrtoint ptr %s to i64", pi, boxAddr)
		keyI64 = pi
	} else if keyV.ty == "double" {
		realKey = true
		rb := l.b.FreshReg()
		l.b.Emit("%s = bitcast double %s to i64", rb, keyV.reg)
		keyI64 = rb
	} else {
		keyI64 = l.widenToI64(keyV)
	}
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", keysReg, keyI64)
	nx := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nx, iReg)
	l.b.Emit("store i64 %s, ptr %s", nx, slot)
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(done)

	desc := 0
	if descending {
		desc = 1
	}
	if cmpMangled != "" {
		l.ensureExtern("@brava_rt_seq_sort_keyed_cmp")
		l.b.Emit("call void @brava_rt_seq_sort_keyed_cmp(ptr %s, ptr %s, ptr %s, i64 %d)", resReg, keysReg, l.cmpClosure(cmpMangled), desc)
		l.freeSortKeys(keysReg)
		return
	}
	if realKey {
		kind = 5
	}
	if deltaKey {
		kind = 6
	}
	if check.IsWord(keyTI) {
		kind = 7 // unsigned 64-bit word keys (finding #514)
	}
	l.ensureExtern("@brava_rt_seq_sort_keyed")
	l.b.Emit("call void @brava_rt_seq_sort_keyed(ptr %s, ptr %s, i64 %d, i64 %d)", resReg, keysReg, kind, desc)
	l.freeSortKeys(keysReg)
	if deltaKey {
		l.ensureExtern("@brava_rt_free")
		l.b.Emit("call void @brava_rt_free(ptr %s)", boxesReg)
	}
}

// orderByKeyKind maps the runtime `<` comparator chosen by
// seqOrderComparator to the seq_sort_keyed key_kind discriminant:
// "" (scalar i64 / integer / truncated real) → 0, seq_lt (a List of
// words, a String among them) → 2, seq_lt_nested → 4. Mirrors sortKeyKind.
func orderByKeyKind(cmpFn string) int {
	switch cmpFn {
	case "@brava_rt_seq_lt":
		return 2
	case "@brava_rt_seq_lt_nested":
		return 4
	case "@brava_rt_seq_lt_word":
		return 8
	case "@brava_rt_seq_lt_box":
		return 9
	}
	return 0
}

// seqOrderComparator returns the runtime `<` comparator for an
// order_by key of pointer-represented Comparable type, or "" when the
// key is an integer scalar (compared inline with `icmp sgt`) or has no
// runtime comparator. List keys (a String among them) use brava_rt_seq_lt
// with the element-kind suffix (`_nested` for a List of Lists, bare for
// scalar slots). Mirrors the element-kind dispatch in lowerBinary's
// TkSequence arm so order_by and the `<` operator agree. Finding #233.
func (l *lowerer) seqOrderComparator(keyTI *check.TypeInfo) string {
	keyTI = check.AsList(keyTI)
	if keyTI == nil {
		return ""
	}
	switch keyTI.Kind {
	case check.TkSequence:
		return "@brava_rt_seq_lt" + seqLtSuffix(setElemType(keyTI))
	}
	return ""
}

// seqLtSuffix names the runtime List `<` kernel for an element type:
// `_nested` a List (a String among them), `_word` an unsigned 64-bit word, `_box` a
// 128-bit value held boxed (finding #543), "" a signed i64 slot.
func seqLtSuffix(et *check.TypeInfo) string {
	switch {
	case et == nil:
		return ""
	case isBoxedElem(et):
		return "_box"
	case check.IsWord(et):
		return "_word"
	case check.IsList(et):
		return "_nested" // a List element, a String among them
	}
	return ""
}

// lowerTake emits the dispatch for `xs.take(n)` — a fresh List
// containing the first n elements of xs (or all of xs when n exceeds
// the length). The argument is a Count expression, not an element-
// bound predicate, so no DSL context push is needed; the n value is
// widened to i64 and handed to brava_rt_seq_take. Finding #47 M8e.
func (l *lowerer) lowerTake(x *parse.CallExpr, mem *parse.MemberExpr) value {
	seqReg := l.lowerQuerySource(mem.Object)
	nV := l.lowerExprV(x.Args[0].Value)
	nI64 := l.widenToI64(nV)
	if sti, ok := l.cr.TypeOf[mem.Object]; ok {
		if tr, ok := l.emitTypedSeqPtr("seq_take", listElem(sti), "ptr "+seqReg, "i64 "+nI64); ok {
			l.dropFreshSource(mem.Object, seqReg)
			return value{reg: tr, ty: "ptr"}
		}
	}
	resReg := l.b.FreshReg()
	l.emitRTCallAssign(resReg, "ptr @brava_rt_seq_take(ptr %s, i64 %s)", seqReg, nI64)
	l.dropFreshSource(mem.Object, seqReg)
	return value{reg: resReg, ty: "ptr"}
}

// emitEmptyGuard emits the run-time check of the stdlib precondition
// `require count(s) >= 1` (operator decision #694, finding #778): an empty
// sequence panics AssertError naming the violated require, the same panic a
// checked user `require` raises (R-11-ENSURE-5). Leaves the builder
// positioned in a fresh non-empty block. op names the query operation.
func (l *lowerer) emitEmptyGuard(lenReg, op string) {
	emptyL := l.b.FreshLabel(op + "_empty")
	okL := l.b.FreshLabel(op + "_nonempty")
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 0", cmp, lenReg)
	l.checkBranch(facts.CheckRequire, cmp, false, okL, emptyL, panicWith("AssertError: require precondition violated in "+op+" (count(s) >= 1)"))
	l.b.StartBlock(okL)
}

// lowerSingle emits `xs.single()` — returns the sole element; the
// stdlib `require count(s) == 1` is checked at run time (AssertError,
// R-17-QUERY-4). The element is the raw i64 seq slot;
// downstream coercion narrows it to the element subtype. Finding #123 M3.
func (l *lowerer) lowerSingle(mem *parse.MemberExpr) value {
	seqReg := l.lowerQuerySource(mem.Object)

	lenReg := l.seqCount(seqReg)
	l.emitEmptyGuard(lenReg, "single")

	// len > 1 violates the same require.
	multiL := l.b.FreshLabel("single_multi")
	oneL := l.b.FreshLabel("single_one")
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt i64 %s, 1", cmp, lenReg)
	l.checkBranch(facts.CheckRequire, cmp, false, oneL, multiL, panicWith("AssertError: require precondition violated in single (count(s) == 1)"))
	l.b.StartBlock(oneL)

	elem := l.seqAt(seqReg, "0")
	if st := l.cr.TypeOf[mem.Object]; st != nil && isBoxedElem(setElemType(st)) {
		return l.unboxWide(elem, setElemType(st)) // the slot holds the box (finding #514)
	}
	return value{reg: elem, ty: "i64"}
}

// lowerSumAverage emits the inline accumulate loop for `xs.sum(proj)` /
// `xs.average(proj)`. The projection is lowered against a pushed DSL
// element context (so `it` and bare field names resolve to the current
// element). `sum` returns the running total; `average` divides the
// total by the element count with signed integer division (the scalar
// Numeric element types are integer range subtypes). `average` checks
// its `require count(s) >= 1`; the empty sum is 0 (R-17-QUERY-33). Finding #123 M3.
func (l *lowerer) lowerSumAverage(x *parse.CallExpr, mem *parse.MemberExpr, elemName string, elemType *check.TypeInfo, isAverage bool) value {
	seqReg := l.lowerQuerySource(mem.Object)
	elemLLTy := l.elementLLVMType(elemName, elemType)
	return l.sumAverageV(seqReg, isAverage, x.Args[0].Value, func(rawElem string) value {
		elemVal := l.unpackElem(rawElem, elemLLTy)
		return l.extractDSLKey(elemName, elemType, elemVal, x.Args[0].Value)
	})
}

// sumAverageV is the sum or the mean of the projection proj computes for
// each element of the List seqReg (from its raw slot), keyExpr the
// projection's expression (lowerSumAverage's value core, shared by both
// paths).
func (l *lowerer) sumAverageV(seqReg string, isAverage bool, keyExpr parse.Expr, projOf func(rawElem string) value) value {
	lenReg := l.seqCount(seqReg)
	if isAverage { // the empty sum is 0 (R-17-QUERY-33)
		l.emitEmptyGuard(lenReg, "average")
	}

	// The total accumulates at 128 bits: a wide (128-bit) projection sums
	// exactly (finding #543), and a 64-bit one gives the same total as
	// before once truncated. A real projection (a `digits` type, finding
	// #837) accumulates in its own floating type instead: the sum is the
	// library body's `total = total + field(element)` in N, and the mean
	// divides by the element count in N.
	accSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i128", accSlot)
	l.b.Emit("store i128 0, ptr %s", accSlot)
	fAccSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca double", fAccSlot)
	l.b.Emit("store double 0.0, ptr %s", fAccSlot)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)

	headL := l.b.FreshLabel("agg_head")
	bodyL := l.b.FreshLabel("agg_body")
	doneL := l.b.FreshLabel("agg_done")

	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, doneL)

	l.b.StartBlock(bodyL)
	rawElem := l.seqAt(seqReg, iV)
	proj := projOf(rawElem)
	realTy := ""
	if proj.ty == "double" || proj.ty == "float" {
		realTy = proj.ty
	}
	wide := proj.ty == "i128"
	if realTy != "" {
		// the running total is a double; a binary32 projection widens to it and
		// the final total narrows back
		pv := proj.reg
		if realTy == "float" {
			pv = l.b.FreshReg()
			l.b.Emit("%s = fpext float %s to double", pv, proj.reg)
		}
		accV := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: accV, Ty: "double", Addr: fAccSlot})
		sumV := l.b.FreshReg()
		l.b.Emit("%s = fadd double %s, %s", sumV, accV, pv)
		if realTy == "float" {
			// binary32 rounding after every addition, as the library body does
			nar := l.b.FreshReg()
			l.b.Emit("%s = fptrunc double %s to float", nar, sumV)
			sumV = l.b.FreshReg()
			l.b.Emit("%s = fpext float %s to double", sumV, nar)
		}
		l.b.Emit("store double %s, ptr %s", sumV, fAccSlot)
	} else {
		projW := l.keyI128(proj, keyExpr)
		accV := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: accV, Ty: "i128", Addr: accSlot})
		var sumV string
		if wide {
			sumV = l.emitWideArith(scan.PLUS, accV, projW)
		} else {
			sumV = l.b.FreshReg()
			l.b.Emit("%s = add i128 %s, %s", sumV, accV, projW)
		}
		l.b.Emit("store i128 %s, ptr %s", sumV, accSlot)
	}
	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)

	l.b.StartBlock(doneL)
	if realTy != "" {
		total := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: total, Ty: "double", Addr: fAccSlot})
		if isAverage {
			n := l.b.FreshReg()
			l.b.Emit("%s = sitofp i64 %s to double", n, lenReg)
			q := l.b.FreshReg()
			l.b.Emit("%s = fdiv double %s, %s", q, total, n)
			total = q
		}
		if realTy == "float" {
			res := l.b.FreshReg()
			l.b.Emit("%s = fptrunc double %s to float", res, total)
			return value{reg: res, ty: "float"}
		}
		return value{reg: total, ty: "double"}
	}
	total := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: total, Ty: "i128", Addr: accSlot})
	if isAverage {
		n := l.b.FreshReg()
		l.b.Emit("%s = sext i64 %s to i128", n, lenReg)
		q := l.b.FreshReg()
		l.b.Emit("%s = sdiv i128 %s, %s", q, total, n)
		total = l.roundHalfEvenQuotient(total, n, q)
	}
	if wide {
		return value{reg: total, ty: "i128"}
	}
	res := l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to i64", res, total)
	return value{reg: res, ty: "i64"}
}

// roundHalfEvenQuotient turns the truncated quotient q = sdiv(total, n) of
// an integer-unit mean (a delta projection; n > 0) into the quotient
// rounded half to even, the mode of the library body's `total / N(count)`
// (finding #864, R-17-QUERY-5). The remainder is total - q*n; when twice
// its magnitude exceeds n, or equals n with q odd, the quotient moves one
// unit away from zero.
func (l *lowerer) roundHalfEvenQuotient(total, n, q string) string {
	prod := l.b.FreshReg()
	l.b.Emit("%s = mul i128 %s, %s", prod, q, n)
	rem := l.b.FreshReg()
	l.b.Emit("%s = sub i128 %s, %s", rem, total, prod)
	neg := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i128 %s, 0", neg, rem)
	negRem := l.b.FreshReg()
	l.b.Emit("%s = sub i128 0, %s", negRem, rem)
	absRem := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i128 %s, i128 %s", absRem, neg, negRem, rem)
	twice := l.b.FreshReg()
	l.b.Emit("%s = shl i128 %s, 1", twice, absRem)
	gt := l.b.FreshReg()
	l.b.Emit("%s = icmp ugt i128 %s, %s", gt, twice, n)
	eq := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i128 %s, %s", eq, twice, n)
	odd := l.b.FreshReg()
	l.b.Emit("%s = and i128 %s, 1", odd, q)
	isOdd := l.b.FreshReg()
	l.b.Emit("%s = icmp ne i128 %s, 0", isOdd, odd)
	tie := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", tie, eq, isOdd)
	adj := l.b.FreshReg()
	l.b.Emit("%s = or i1 %s, %s", adj, gt, tie)
	// The direction away from zero follows the sign of the total (n > 0).
	totNeg := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i128 %s, 0", totNeg, total)
	step := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i128 -1, i128 1", step, totNeg)
	delta := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i128 %s, i128 0", delta, adj, step)
	res := l.b.FreshReg()
	l.b.Emit("%s = add i128 %s, %s", res, q, delta)
	return res
}

// keyI128 brings a projected key or summand v, the value of e, to 128
// bits: a wide value stays, an unsigned 64-bit word zero-extends, any
// other integer sign-extends (finding #543).
func (l *lowerer) keyI128(v value, e parse.Expr) string {
	if v.ty == "i128" {
		return v.reg
	}
	return l.liftI128(value{reg: l.widenToI64(v), ty: "i64"}, l.isWordExpr(e))
}

// lowerMinMaxBy emits the inline scan for `xs.min_by(key)` /
// `xs.max_by(key)`: walk the sequence tracking the element whose
// extracted key is smallest (min) / largest (max), returning that
// element's raw i64 seq slot. Checks `require count(s) >= 1`. Key comparison is signed-integer (`icmp slt` / `sgt`),
// matching lowerOrderBy's integer-key restriction; String / Comparable
// keys fall to a later milestone. Finding #123 M3.
func (l *lowerer) lowerMinMaxBy(x *parse.CallExpr, mem *parse.MemberExpr, elemName string, elemType *check.TypeInfo, isMax bool) value {
	seqReg := l.lowerQuerySource(mem.Object)
	elemLLTy := l.elementLLVMType(elemName, elemType)
	return l.minMaxByV(seqReg, elemType, isMax, x.Args[0].Value, func(raw string) value {
		return l.extractDSLKey(elemName, elemType, l.unpackElem(raw, elemLLTy), x.Args[0].Value)
	})
}

// minMaxByV is the element of the List seqReg (of element type elemType)
// whose key keyOf computes from its raw slot is least (greatest when
// isMax), the first such; an empty List panics (lowerMinMaxBy's value
// core, shared by both paths). The element is read from its slot, not
// copied.
func (l *lowerer) minMaxByV(seqReg string, elemType *check.TypeInfo, isMax bool, keyExpr parse.Expr, keyOf func(raw string) value) value {
	lenReg := l.seqCount(seqReg)
	opName := "min_by"
	if isMax {
		opName = "max_by"
	}
	l.emitEmptyGuard(lenReg, opName)

	// Seed best = element 0, best_key = key(element 0).
	raw0 := l.seqAt(seqReg, "0")
	// Keys compare at 128 bits: a wide key exactly, a word key unsigned
	// (finding #543).
	key0 := l.keyI128(keyOf(raw0), keyExpr)
	bestSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", bestSlot)
	l.b.Emit("store i64 %s, ptr %s", raw0, bestSlot)
	bestKeySlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i128", bestKeySlot)
	l.b.Emit("store i128 %s, ptr %s", key0, bestKeySlot)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 1, ptr %s", iSlot)

	headL := l.b.FreshLabel("mmb_head")
	bodyL := l.b.FreshLabel("mmb_body")
	updL := l.b.FreshLabel("mmb_upd")
	contL := l.b.FreshLabel("mmb_cont")
	doneL := l.b.FreshLabel("mmb_done")

	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, doneL)

	l.b.StartBlock(bodyL)
	rawElem := l.seqAt(seqReg, iV)
	k := l.keyI128(keyOf(rawElem), keyExpr)
	bestKey := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: bestKey, Ty: "i128", Addr: bestKeySlot})
	kcmp := l.b.FreshReg()
	op := "slt"
	if isMax {
		op = "sgt"
	}
	if kt := l.cr.TypeOf[keyExpr]; check.IsWideUnsigned(kt) || (kt == nil || kt.Kind == check.TkBad) && check.IsWideUnsigned(elemType) {
		op = "u" + op[1:] // an unsigned wide key (finding #722)
	}
	l.b.Emit("%s = icmp %s i128 %s, %s", kcmp, op, k, bestKey)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", kcmp, updL, contL)

	l.b.StartBlock(updL)
	l.b.Emit("store i64 %s, ptr %s", rawElem, bestSlot)
	l.b.Emit("store i128 %s, ptr %s", k, bestKeySlot)
	l.b.Emit("br label %%%s", contL)

	l.b.StartBlock(contL)
	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)

	l.b.StartBlock(doneL)
	best := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: best, Ty: "i64", Addr: bestSlot})
	if isBoxedElem(elemType) {
		return l.unboxWide(best, elemType) // the slot holds the box (finding #514)
	}
	return value{reg: best, ty: "i64"}
}

// projSlot is the i64 collection slot of a projected value: a 128-bit
// value is boxed (slotEncode, finding #514), anything else widened.
func (l *lowerer) projSlot(v value) string {
	if v.ty == "i128" {
		return slotEncode(l.b, v)
	}
	return l.widenToI64(v)
}

// emitElemLess emits `a < b` for two raw i64 List element slots, dispatched
// on the element's Comparable kind, and returns the i1 register:
//   - Real64: `fcmp olt` on the bit-preserved doubles (the slot holds the
//     double's bit pattern — #284 / #239), never an integer cast;
//   - String / List: the element-kind `_lt` runtime comparator on the slot
//     pointers (`seqOrderComparator`);
//   - group / class with a `<` operator: its mangled function;
//   - integer / enum / byte / boolean scalar: signed `icmp slt` on the slots.
//
// Used by lowerMinMax so bare `min`/`max` honour the full §17.2 Comparable
// contract (min_by/max_by are integer-key only). Finding #287.
func (l *lowerer) emitElemLess(aRaw, bRaw string, elemType *check.TypeInfo) string {
	// Each branch allocates its operand temporaries before the result
	// register, so the unnamed SSA values stay in definition order (LLVM
	// rejects a result numbered below an operand it uses).
	if elemType != nil && elemType.Kind == check.TkReal {
		da := l.b.FreshReg()
		l.b.Emit("%s = bitcast i64 %s to double", da, aRaw)
		db := l.b.FreshReg()
		l.b.Emit("%s = bitcast i64 %s to double", db, bRaw)
		r := l.b.FreshReg()
		l.b.Emit("%s = fcmp olt double %s, %s", r, da, db)
		return r
	}
	if needsDeepLt(elemType) {
		// a List of Lists of Lists, of groups: the nested `<` (#1620)
		if m, ok := l.slotLtFn(elemType); ok {
			pa := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %s to ptr", pa, aRaw)
			pb := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %s to ptr", pb, bRaw)
			r := l.b.FreshReg()
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, m, pa, pb)
			return r
		}
	}
	if fn := l.seqOrderComparator(elemType); fn != "" {
		l.ensureExtern(fn)
		pa := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", pa, aRaw)
		pb := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", pb, bRaw)
		r := l.b.FreshReg()
		l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, fn, pa, pb)
		return r
	}
	if byContent(elemType) {
		if m, ok := l.groupLtMangled(elemType); ok {
			pa := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %s to ptr", pa, aRaw)
			pb := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %s to ptr", pb, bRaw)
			r := l.b.FreshReg()
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, m, pa, pb)
			return r
		}
	}
	r := l.b.FreshReg()
	pred := "slt"
	if check.IsWord(elemType) {
		pred = "ult" // an unsigned 64-bit word orders unsigned (finding #514)
	}
	l.b.Emit("%s = icmp %s i64 %s, %s", r, pred, aRaw, bRaw)
	return r
}

// lowerMinMax emits the inline scan for `xs.min()` / `xs.max()` — the
// smallest / largest element by the element type's own Comparable order
// (§17.2 / R-17-QUERY-6). Unlike min_by/max_by (integer keys only), it
// honours every Comparable element kind via emitElemLess. Checks
// `require count(s) >= 1`. Returns the winning element's raw i64
// seq slot; the call site coerces it to the element subtype. Finding #287.
func (l *lowerer) lowerMinMax(mem *parse.MemberExpr, elemType *check.TypeInfo, isMax bool) value {
	return l.minMaxV(l.lowerQuerySource(mem.Object), elemType, isMax)
}

// minMaxV is lowerMinMax's value core over the List seqReg (borrowed):
// the winning element's raw slot (a 128-bit element unboxed).
func (l *lowerer) minMaxV(seqReg string, elemType *check.TypeInfo, isMax bool) value {

	lenReg := l.seqCount(seqReg)
	op := "min"
	if isMax {
		op = "max"
	}
	l.emitEmptyGuard(lenReg, op)

	raw0 := l.seqAt(seqReg, "0")
	bestSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", bestSlot)
	l.b.Emit("store i64 %s, ptr %s", raw0, bestSlot)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 1, ptr %s", iSlot)

	headL := l.b.FreshLabel("mm_head")
	bodyL := l.b.FreshLabel("mm_body")
	updL := l.b.FreshLabel("mm_upd")
	contL := l.b.FreshLabel("mm_cont")
	doneL := l.b.FreshLabel("mm_done")

	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, doneL)

	l.b.StartBlock(bodyL)
	rawElem := l.seqAt(seqReg, iV)
	best := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: best, Ty: "i64", Addr: bestSlot})
	// max keeps elem when best < elem; min keeps elem when elem < best.
	var less string
	if isMax {
		less = l.emitElemLess(best, rawElem, elemType)
	} else {
		less = l.emitElemLess(rawElem, best, elemType)
	}
	l.b.Emit("br i1 %s, label %%%s, label %%%s", less, updL, contL)

	l.b.StartBlock(updL)
	l.b.Emit("store i64 %s, ptr %s", rawElem, bestSlot)
	l.b.Emit("br label %%%s", contL)

	l.b.StartBlock(contL)
	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)

	l.b.StartBlock(doneL)
	resultBest := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: resultBest, Ty: "i64", Addr: bestSlot})
	if isBoxedElem(elemType) {
		return l.unboxWide(resultBest, elemType) // the slot holds the box (finding #514)
	}
	return value{reg: resultBest, ty: "i64"}
}

// lowerAnyAll emits the inline short-circuit scan for `xs.any(p)` /
// `xs.all(p)`. The predicate is lowered against a pushed DSL element
// context (M8a substrate). `any` returns TRUE on the first match (or
// FALSE after walking the whole sequence); `all` returns FALSE on
// the first miss (or TRUE if every element matches — including the
// vacuous truth on an empty sequence). The result is a phi over two
// constants entering the join block, so the surface looks like a
// proper i1 to downstream consumers.
//
// `isAll` flips the early-exit direction and the constant values:
// `any` exits with 1 on a match; `all` exits with 0 on a non-match.
// Finding #47 M8e.
func (l *lowerer) lowerAnyAll(x *parse.CallExpr, mem *parse.MemberExpr, elemName string, elemType *check.TypeInfo, isAll bool) value {
	seqReg := l.lowerQuerySource(mem.Object)

	lenReg := l.seqCount(seqReg)

	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)

	prefix := "any"
	if isAll {
		prefix = "all"
	}
	headL := l.b.FreshLabel(prefix + "_head")
	bodyL := l.b.FreshLabel(prefix + "_body")
	contL := l.b.FreshLabel(prefix + "_cont")
	hitL := l.b.FreshLabel(prefix + "_hit")
	doneL := l.b.FreshLabel(prefix + "_done")
	joinL := l.b.FreshLabel(prefix + "_join")

	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	iV := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: iV, Ty: "i64", Addr: iSlot})
	cmp := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", cmp, iV, lenReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, bodyL, doneL)

	l.b.StartBlock(bodyL)
	rawElem := l.seqAt(seqReg, iV)

	elemLLTy := l.elementLLVMType(elemName, elemType)
	elemVal := l.unpackElem(rawElem, elemLLTy)

	predV := l.extractDSLKey(elemName, elemType, elemVal, x.Args[0].Value)
	predI1 := asI1(l.b, predV)
	// any: predI1 true  → short-circuit to hit (TRUE)
	//      predI1 false → cont (next iteration)
	// all: predI1 true  → cont (next iteration)
	//      predI1 false → short-circuit to hit (FALSE)
	if isAll {
		l.b.Emit("br i1 %s, label %%%s, label %%%s", predI1, contL, hitL)
	} else {
		l.b.Emit("br i1 %s, label %%%s, label %%%s", predI1, hitL, contL)
	}

	l.b.StartBlock(contL)
	nextI := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", nextI, iV)
	l.b.Emit("store i64 %s, ptr %s", nextI, iSlot)
	l.b.Emit("br label %%%s", headL)

	// hit: short-circuit. any returns TRUE; all returns FALSE.
	l.b.StartBlock(hitL)
	l.b.Emit("br label %%%s", joinL)

	// done: walked the whole sequence with no short-circuit. any
	// returns FALSE; all returns TRUE (vacuous on empty).
	l.b.StartBlock(doneL)
	l.b.Emit("br label %%%s", joinL)

	l.b.StartBlock(joinL)
	r := l.b.FreshReg()
	hitVal, doneVal := "true", "false"
	if isAll {
		hitVal, doneVal = "false", "true"
	}
	l.b.Emit("%s = phi i1 [ %s, %%%s ], [ %s, %%%s ]", r, hitVal, hitL, doneVal, doneL)
	l.dropFreshSource(mem.Object, seqReg)
	return value{reg: r, ty: "i1"}
}

// emitQuerySeqNew assigns to reg the fresh result of the query step x: a
// List or Map described by x's own type when it is a concrete collection,
// else by the collection of kind kind of parts (the source's element, a
// projection's type) — a query step's own type is often the Iterable it
// stands for.
func (l *lowerer) emitQuerySeqNew(reg string, x parse.Expr, kind check.TypeKind, parts ...*check.TypeInfo) {
	d := l.collDescriptor(l.cr.TypeOf[x])
	if et := iterableElemType(l.cr, l.cr.TypeOf[x]); d == "" && kind != check.TkCollection && et != nil && !mentionsTypeParam(et) {
		d = l.collDescriptorOf(kind, et)
	}
	if d == "" {
		if l.instSubst == nil {
			for _, p := range parts {
				if mentionsTypeParam(p) {
					l.emitSeqNewRaw(reg) // an erased generic body's words
					return
				}
			}
		}
		d = l.collDescriptorOf(kind, parts...)
	}
	l.emitSeqNewDesc(reg, d)
}

// emitProjectionSeqNew is emitQuerySeqNew for a projecting step (select,
// flat_map) x: the result List is described by x's own type or its
// projection's; a projection the checker left untyped (an element-bound
// expression of the DSL fallback) gives raw slots, its values held as
// words: such a step neither takes nor gives back a reference.
func (l *lowerer) emitProjectionSeqNew(reg string, x *parse.CallExpr) {
	pt := l.exprTypeInfo(x.Args[0].Value)
	if name, _ := l.callNameAndPkg(x); name == "flat_map" {
		pt = setElemType(pt)
	}
	if l.collDescriptor(l.cr.TypeOf[x]) == "" && iterableElemType(l.cr, l.cr.TypeOf[x]) == nil && (pt == nil || pt.Kind == check.TkBad) {
		l.emitSeqNewRaw(reg)
		return
	}
	l.emitQuerySeqNew(reg, x, check.TkSequence, pt)
}

// freeSortKeys frees the key scratch of an order_by step (raw slots: the
// keys it read borrow from the elements), which used to stay live.
func (l *lowerer) freeSortKeys(keys string) {
	l.ensureExtern("@brava_rt_seq_free")
	l.emitRTCall("void @brava_rt_seq_free(ptr %s)", keys)
}
