package lower

import (
	"bravac/check"
	"bravac/lower/facts"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// Range values in the OIR emitter (FX2, finding #1075; R-09-RANGE-1/-2).
// A `Range(T)` value is the old path's representation, its two bounds
// `{i64, i64}` (ir.RangeRep64), each the 64-bit word of a T value (an
// integer, an enumeration's ordinal, a code point), or `{i128, i128}`
// (ir.RangeRepWide) for a signed 128-bit T. It owns nothing (a Raw value),
// so it travels through variables, parameters, results and fields like
// any scalar. Every producer builds it (`a..b`, `T'range`, `xs'range`)
// and every consumer reads its bounds: `'first`, `'last`, `'count`, `==`,
// `in`, the Core queries, `for`, its materialised List. The emitter
// carries every discrete element type: an unsigned word or 128-bit element
// read unsigned (rangeParts.unsigned), a type with holes counted and
// materialised by member position (memberRuns), an optional range value
// as the inline option of its representation, a collection of them boxed
// in its slots (isBoxedElem). A `for` over an unsigned or holed range
// value is not carried yet (its cursor is a signed word).

// rangeElemCarried reports whether the emitter carries a range value of
// element type elem.
func (e *oirEmitter) rangeElemCarried(elem *check.TypeInfo) bool {
	if elem == nil {
		return false
	}
	// (an unsigned word or 128-bit element is read unsigned by every
	// consumer through rangeParts.unsigned, and a type with holes counts
	// and walks by member position, the old path's shared helpers;
	// a `for` over either is not carried, oirIter's signed word cursor)
	switch elem.Kind {
	case check.TkIntegral, check.TkCountable, check.TkRange, check.TkEnum, check.TkByte, check.TkChar, check.TkBoolean:
	default:
		return false
	}
	ll := e.llOf(elem)
	if check.IsWide(elem) {
		return ll == "i128" // a signed 128-bit element (ir.RangeRepWide)
	}
	return ll == "i64" || ll == "i8" || ll == "i1" || ll == "i32" || ll == "i16"
}

// rangeLoopCarried is how a `for` walks a range value of element elem: a
// type with holes by member position (its runs), any other by value, the
// cursor's width and reading its representation's (iterRep).
func (e *oirEmitter) rangeLoopCarried(elem *check.TypeInfo) []memberRun {
	if runs, holed := memberRuns(elem); holed && len(runs) > 1 {
		return runs // walked by member position (oirIter.runs)
	}
	return nil
}

// isRangeVal reports whether ti is a range value the emitter carries.
func (e *oirEmitter) isRangeVal(ti *check.TypeInfo) bool {
	return check.IsRangeValue(ti) && e.rangeElemCarried(ti.Elem)
}

// rangeOf builds the range value of the bounds lo and hi (element values),
// each brought to its word.
func (e *oirEmitter) rangeOf(lo, hi value, elem *check.TypeInfo) value {
	if ir.RangeRep(elem) == ir.RangeRepWide {
		// a 128-bit element's bounds, each widened to the signed word
		w := func(v value) string {
			if !isIntType(v.ty) {
				e.refuse("range-value-bounds")
			}
			return coerce(e.l.b, v, "i128")
		}
		return e.l.makeRange(rangeParts{lo: w(lo), hi: w(hi), bty: "i128", elem: elem})
	}
	// a bound computed exactly at 128 bits (an `Integral` operand) is
	// checked to fit the representation's word (rangeBoundsOf's
	// boundWord64: RangeOverflow past it, read by the element's reading)
	u := rangeElemUnsigned(elem)
	if !isIntType(lo.ty) || !isIntType(hi.ty) {
		e.refuse("range-value-bounds")
	}
	p := rangeParts{lo: e.l.boundWord64(lo, u), hi: e.l.boundWord64(hi, u), bty: "i64", elem: elem, unsigned: u}
	return e.l.makeRange(p)
}

// rangePartsV takes the range value v of type ti apart.
func (e *oirEmitter) rangePartsV(v value, ti *check.TypeInfo) rangeParts {
	if !e.isRangeVal(ti) || v.ty != ir.RangeRep(ti.Elem) {
		e.refuse("range-value-parts")
	}
	return e.l.splitRange(v, ti.Elem)
}

func (e *oirEmitter) checkRangeEndpoint(p rangeParts) {
	if e.l.contractChecks {
		e.branchPanic(facts.CheckAssert, e.l.rangeNonEmpty(p), "AssertError: endpoint of an empty range")
	}
}

// rangeValTI is the type of the range value x (`a..b`, `T'range`,
// `xs'range`): the checker's, else Range(E) of the element the checker
// derives (check.RangeValueElem; `T'range` is left untyped).
func (e *oirEmitter) rangeValTI(x parse.Expr) *check.TypeInfo {
	if ti := e.exprTI(x); check.IsRangeValue(ti) {
		return ti
	}
	if el := check.RangeValueElem(e.l.cr, x); el != nil {
		return &check.TypeInfo{Kind: check.TkRange, Elem: el}
	}
	return nil
}

// genericResult is the result type of the call of a generic function the
// checker typed over its type parameters (`reverse(xs)` of Query: List(T)),
// bound by unifying the declared parameter types with the arguments'
// types; wait while an argument's type is unknown, nil when a parameter
// stays open.
func (e *oirEmitter) genericResult(call *parse.CallExpr, in *oir.Instr) (*check.TypeInfo, bool) {
	sym := e.l.calleeSymOf(call)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Returns) != 1 {
		return nil, false
	}
	return e.genericOver(sym, in, sym.Type.Returns[0])
}

// genericOver is t, a type of the generic callee sym's signature, over the
// type parameters the call's arguments bind (unifyTypeParams), as
// genericResult.
func (e *oirEmitter) genericOver(sym *check.Symbol, in *oir.Instr, t *check.TypeInfo) (*check.TypeInfo, bool) {
	if len(sym.Type.Params) != len(in.Pos) {
		return nil, false
	}
	subst := map[string]*check.TypeInfo{}
	for i, v := range in.Pos {
		if v < 0 {
			return nil, false
		}
		at := e.ti[v]
		if at == nil {
			return nil, true
		}
		pt := sym.Type.Params[i]
		if pt != nil && pt.Kind == check.TkContract && check.IsIterableContract(e.l.cr, pt) && len(pt.Params) == 1 &&
			(at.Kind == check.TkSequence || at.Kind == check.TkSet) && setElemType(at) != nil {
			// an `Iterable(T)` parameter given a List or Set: T is its element
			unifyTypeParams(pt.Params[0], setElemType(at), subst, 0, e.l.instOrigParam)
			continue
		}
		if pt != nil && pt.Kind == check.TkClass && e.l.facadeName(pt) == "List" && len(pt.Params) == 1 &&
			at.Kind == check.TkSequence && setElemType(at) != nil {
			// a library List(T) parameter (Query's `reverse(s: List(T))`)
			// given a List: T is its element
			unifyTypeParams(pt.Params[0], setElemType(at), subst, 0, e.l.instOrigParam)
			continue
		}
		unifyTypeParams(pt, at, subst, 0, e.l.instOrigParam)
	}
	rt := e.l.substSig(t, subst)
	if rt == nil || sigOpen(rt) {
		return nil, false
	}
	return rt, false
}

// iterRep sets the cursor of the range iterator it over src: a 128-bit
// range walks an i128 cursor, an unsigned word or 128-bit range compares
// and steps it unsigned (lowerForRangeValue's exact walk). A loop over
// bounds of two readings (an unsigned bound beside a signed one) is not
// carried.
func (e *oirEmitter) iterRep(it *oirIter, src int) {
	if bd, ok := e.rng[src]; ok {
		lt, ht := e.ti[bd[0]], e.ti[bd[1]]
		ul := check.IsWord(lt) || check.IsWideUnsigned(lt)
		uh := check.IsWord(ht) || check.IsWideUnsigned(ht)
		if ul != uh {
			e.refuse("for-mixed-readings")
		}
		it.u = ul
		if e.llOf(lt) == "i128" || e.llOf(ht) == "i128" {
			if lt != nil && lt.Kind == check.TkDecimal || ht != nil && ht.Kind == check.TkDecimal {
				e.refuse("for-over-delta")
			}
			if e.llOf(it.elem) == "i128" {
				it.w = "i128"
			}
		}
		return
	}
	if it.rv && e.ti[src] != nil {
		el := e.ti[src].Elem
		it.u = rangeElemUnsigned(el)
		if ir.RangeRep(el) == ir.RangeRepWide {
			it.w = "i128"
		}
	}
}

// iterW is the cursor's LLVM type.
func (e *oirEmitter) iterW(it *oirIter) string {
	if it.w != "" {
		return it.w
	}
	return "i64"
}
