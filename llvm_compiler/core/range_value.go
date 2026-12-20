package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// Range values in the run mode (#2036, rationale 27 section 8): a value of `Range(T)` (R-09-RANGE-1)
// carries its two bounds wherever it flows, so the core holds it as the record `Range(T)` of its
// bounds `lo` and `hi`, each an `Integral` (an empty range keeps bounds that are not values of T,
// R-09-RANGE-9). `a..b` builds the record, `'first` and `'last` read the fields, `count`, `in` and a
// binding to a range of another element type are generated functions. Equality compares both
// retained bounds (R-09-RANGE-2), and `for` over a range reads the bounds. The elements are integers, code points
// or bytes. Boolean and ordinary enumeration bounds are stored as ranks.

// rangeValueElemOK: the element type of a range value the core holds as integers.
func rangeValueElemOK(el *check.TypeInfo) bool {
	return el != nil && (isIntLike(el) || el.Kind == check.TkChar || ordinalRangeElem(el))
}

func (t *translator) wordRangeTy(word *check.TypeInfo) T {
	lo, hi := check.WordBounds(word)
	return tyRange(t.nameOf(word), new(big.Int).SetUint64(lo), new(big.Int).SetUint64(hi))
}

func ordinalRangeElem(el *check.TypeInfo) bool {
	return el != nil && (el.Kind == check.TkBoolean || (el.Kind == check.TkEnum && !el.EnumSubset && len(el.EnumNames) > 0))
}

func (t *translator) rangeValueRank(el *check.TypeInfo, value T, at parse.Node) T {
	if !ordinalRangeElem(el) {
		return value
	}
	rank, _ := t.ordinalLoopConversions(el, t.ty(el, at), ordinalRankTy(el))
	return eCall(rank, []T{value})
}

func (t *translator) rangeValueElement(el *check.TypeInfo, rank T, at parse.Node) T {
	if !ordinalRangeElem(el) {
		return rank
	}
	_, member := t.ordinalLoopConversions(el, t.ty(el, at), ordinalRankTy(el))
	return eCall(member, []T{rank})
}

func (t *translator) rangeValueName(ti *check.TypeInfo) string {
	return "Range(" + check.DisplayName(t.cr, ti.Elem) + ")"
}

// rangeValueTy: the core type of a range value type.
func (t *translator) rangeValueTy(ti *check.TypeInfo, at parse.Node) T {
	if !rangeValueElemOK(ti.Elem) {
		t.unsupported(at, "a Range of an enumeration or of a type with no integer image (no ordinal in the core)")
		return bad
	}
	var boundTy T = tyIntegral
	if ordinalRangeElem(ti.Elem) {
		boundTy = ordinalRankTy(ti.Elem)
	}
	return tyRecord(t.rangeValueName(ti), []string{"lo", "hi"}, []T{boundTy, boundTy})
}

func (t *translator) rangeRecord(ti *check.TypeInfo, lo, hi T) T {
	return eRecord(t.rangeValueName(ti), []string{"lo", "hi"}, []T{lo, hi})
}

func signedRangeValue(ti *check.TypeInfo) bool {
	if !check.IsRangeValue(ti) {
		return false
	}
	el := ti.Elem
	return (el.Kind == check.TkIntegral || el.Kind == check.TkRange && el.Named) &&
		el.HardwareName == "" && !check.IsWord(el) && !check.IsWide(el)
}

// rangeEqualityFn compares signed endpoints without converting either range.
// Each operand is evaluated once, and even empty ranges keep their own bounds.
func (t *translator) rangeEqualityFn(left, right *check.TypeInfo) string {
	name := "req'" + t.rangeValueName(left) + "'" + t.rangeValueName(right)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	a, b := eVar("a"), eVar("b")
	equal := ePrim("and",
		ePrim("eq", eField(a, "lo"), eField(b, "lo")),
		ePrim("eq", eField(a, "hi"), eField(b, "hi")))
	params := []T{param("a", t.rangeValueTy(left, nil), false), param("b", t.rangeValueTy(right, nil), false)}
	t.gen = append(t.gen, fn(name, params, tyBoolean, nil, nil, []T{sRet(equal)}))
	return name
}

// rangeLit: `a..b` as a value.
func (t *translator) rangeLit(x *parse.RangeExpr) T {
	rt := t.typeOf(x)
	if !check.IsRangeValue(rt) || !rangeValueElemOK(rt.Elem) {
		t.unsupported(x, "a Range of an enumeration or of a type with no integer image (no ordinal in the core)")
		return bad
	}
	return t.rangeRecord(rt, t.rangeValueRank(rt.Elem, t.expr(x.Low), x.Low),
		t.rangeValueRank(rt.Elem, t.expr(x.High), x.High))
}

// literalSignedRangeBinding builds the destination record when the binding
// check is guaranteed to pass. An empty range retains both literal bounds.
func (t *translator) literalSignedRangeBinding(e parse.Expr, src, dst *check.TypeInfo) (T, bool) {
	x, ok := e.(*parse.RangeExpr)
	if !ok || !signedRangeValue(src) || !signedRangeValue(dst) || dst.Elem.Kind != check.TkRange || !t.plainRange(dst.Elem) {
		return nil, false
	}
	lo, hasLo := intLit(x.Low)
	hi, hasHi := intLit(x.High)
	if !hasLo || !hasHi || !lo.IsInt64() || !hi.IsInt64() {
		return nil, false
	}
	if lo.Cmp(hi) <= 0 && (lo.Int64() < dst.Elem.Low || hi.Int64() > dst.Elem.High) {
		return nil, false
	}
	return t.rangeRecord(dst, eVal(valInt(lo)), eVal(valInt(hi))), true
}

// rangeCount reads the stored upper bound directly for a List position
// range. Its immutable snapshot always keeps 1..count(xs), including 1..0.
func (t *translator) rangeCount(e parse.Expr, rt *check.TypeInfo) T {
	value := t.expr(e)
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymVariable && !sym.Mutable {
			if binding, ok := sym.Decl.(*parse.TypedVarDecl); ok {
				if attr, ok := binding.Init.(*parse.AttrExpr); ok && t.isListPositionRange(attr) {
					return eField(value, "hi")
				}
			}
		}
	}
	return eCall(t.rangeCountFn(rt), []T{value})
}

// rangeCountFn builds the retained member count of a stored range.
// A count past 2^63 - 1 raises the resource panic AllocationFailure
// (R-09-RANGE-2, finding #2380 ruling 2).
func (t *translator) rangeCountFn(rt *check.TypeInfo) string {
	name := "rcount'" + t.rangeValueName(rt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	if runs, ok := check.DiscreteMemberRuns(rt.Elem); ok {
		t.gen = append(t.gen, fn(name, []T{param("r", t.rangeValueTy(rt, nil), false)}, tyIntegral, nil, nil, countMemberRuns(runs)))
		return name
	}
	one := eVal(valInt(big.NewInt(1)))
	maxCount := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 63), big.NewInt(1))
	body := []T{
		sCond(ePrim("lt", eField(eVar("r"), "hi"), eField(eVar("r"), "lo")), []T{sRet(eVal(valInt(big.NewInt(0))))}, nil),
		sDecl("n", tyIntegral, ePrim("add", ePrim("sub", eField(eVar("r"), "hi"), eField(eVar("r"), "lo")), one)),
		sCond(ePrim("lt", eVal(valInt(maxCount)), eVar("n")), []T{sRaise("allocationFailure")}, nil),
		sRet(eVar("n")),
	}
	t.gen = append(t.gen, fn(name, []T{param("r", t.rangeValueTy(rt, nil), false)}, tyIntegral, nil, nil, body))
	return name
}

// countMemberRuns counts the intersection with each disjoint retained run.
// The stored range still carries its original endpoints, including when empty.
func countMemberRuns(runs []check.DiscreteMemberRun) []T {
	lo, hi := eField(eVar("r"), "lo"), eField(eVar("r"), "hi")
	start, end, count := eVar("start"), eVar("end"), eVar("count")
	zero, one := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1)))
	body := []T{
		sDecl("start", tyIntegral, lo),
		sDecl("end", tyIntegral, hi),
		sDecl("count", tyIntegral, zero),
	}
	for _, run := range runs {
		first, last := eVal(valInt(big.NewInt(run.Low))), eVal(valInt(big.NewInt(run.High)))
		body = append(body,
			sAssign("start", lo),
			sAssign("end", hi),
			sCond(ePrim("lt", start, first), []T{sAssign("start", first)}, nil),
			sCond(ePrim("lt", last, end), []T{sAssign("end", last)}, nil),
			sCond(ePrim("le", start, end), []T{
				sAssign("count", ePrim("add", count, ePrim("add", ePrim("sub", end, start), one))),
			}, nil),
		)
	}
	return append(body, sRet(count))
}

// rangeInFn: `rin'R(x, r) return Boolean`: lo <= x <= hi.
func (t *translator) rangeInFn(rt *check.TypeInfo) string {
	name := "rin'" + t.rangeValueName(rt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	body := []T{sRet(ePrim("and", ePrim("le", eField(eVar("r"), "lo"), eVar("x")), ePrim("le", eVar("x"), eField(eVar("r"), "hi"))))}
	t.gen = append(t.gen, fn(name, []T{param("x", tyIntegral, false), param("r", t.rangeValueTy(rt, nil), false)}, tyBoolean, nil, nil, body))
	return name
}

// rangeConvFn: `rconv'S'D(r: Range(S)) return Range(D)`: a non-empty range's bounds are bound to D (a
// bound that is no D value panics RangeOverflow, R-09-RANGE-1); an empty range binds whatever its bounds.
func (t *translator) rangeConvFn(src, dst *check.TypeInfo, at parse.Node) string {
	name := "rconv'" + t.rangeValueName(src) + "'" + t.rangeValueName(dst)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	el := t.ty(dst.Elem, at)
	body := []T{
		sCond(ePrim("le", eField(eVar("r"), "lo"), eField(eVar("r"), "hi")), []T{
			sDecl("a", el, eField(eVar("r"), "lo")),
			sDecl("b", el, eField(eVar("r"), "hi")),
		}, nil),
		sRet(t.rangeRecord(dst, eField(eVar("r"), "lo"), eField(eVar("r"), "hi"))),
	}
	t.gen = append(t.gen, fn(name, []T{param("r", t.rangeValueTy(src, at), false)}, t.rangeValueTy(dst, at), nil, nil, body))
	return name
}

// rangeValueAttr translates range bounds, member counts and range attributes as values.
func (t *translator) rangeValueAttr(x *parse.AttrExpr) (T, bool) {
	if t.proof {
		return nil, false
	}
	a := x.Attr.Name
	if a == "count" {
		if rt := t.typeOf(x.X); check.IsRangeValue(rt) {
			if !rangeValueElemOK(rt.Elem) {
				t.unsupported(x, "a Range of an enumeration or of a type with no integer image (no ordinal in the core)")
				return bad, true
			}
			return t.rangeCount(x.X, rt), true
		}
	}
	if a == "first" || a == "last" {
		if id, ok := x.X.(*parse.IdentExpr); ok {
			if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType {
				return nil, false
			}
		}
		if rt := t.typeOf(x.X); check.IsRangeValue(rt) {
			if !rangeValueElemOK(rt.Elem) {
				t.unsupported(x, "a Range of an enumeration or of a type with no integer image (no ordinal in the core)")
				return bad, true
			}
			f := "lo"
			if a == "last" {
				f = "hi"
			}
			return t.rangeValueElement(rt.Elem, eField(t.expr(x.X), f), x), true
		}
		return nil, false
	}
	if a != "range" {
		return nil, false
	}
	rt := t.typeOf(x)
	if sym := t.typeSymOf(x.X); sym != nil && sym.Type != nil {
		elem := sym.Type
		lo, hi, ok := check.ExactBounds(elem)
		switch {
		case elem.Kind == check.TkRange && !elem.BoundsUnresolved():
			lo, hi, ok = big.NewInt(elem.Low), big.NewInt(elem.High), true
		case elem.Kind == check.TkChar:
			runs, _ := check.DiscreteMemberRuns(elem)
			if len(runs) != 0 {
				lo, hi, ok = big.NewInt(runs[0].Low), big.NewInt(runs[len(runs)-1].High), true
			}
		}
		if ok {
			if !check.IsRangeValue(rt) {
				rt = &check.TypeInfo{Kind: check.TkRange, Elem: elem}
			}
			return t.rangeRecord(rt, eVal(valInt(lo)), eVal(valInt(hi))), true
		}
	}
	if !check.IsRangeValue(rt) {
		el := check.RangeValueElem(t.cr, x)
		if !ordinalRangeElem(el) {
			return nil, false
		}
		rt = &check.TypeInfo{Kind: check.TkRange, Elem: el}
	}
	if ordinalRangeElem(rt.Elem) {
		return t.rangeRecord(rt, eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(ordinalLast(rt.Elem))))), true
	}
	if !rangeValueElemOK(rt.Elem) {
		t.unsupported(x, "a Range of an enumeration or of a type with no integer image (no ordinal in the core)")
		return bad, true
	}
	return t.listPositionRange(x, rt)
}

// listPositionRange evaluates the List expression once and retains 1..count(xs), including 1..0.
func (t *translator) listPositionRange(x *parse.AttrExpr, dst *check.TypeInfo) (T, bool) {
	if !t.isListPositionRange(x) {
		return nil, false
	}
	return t.rangeRecord(dst, eVal(valInt(big.NewInt(1))), ePrim("count", t.expr(x.X))), true
}

func (t *translator) isListPositionRange(x *parse.AttrExpr) bool {
	src := t.typeOf(x.X)
	return x.Attr.Name == "range" && check.IsList(src) && !check.IsBounded(src)
}

// rangeTextFn: `rtext'R(r) return String`, `lo..hi`, each bound as a value of the element type
// (R-09-RANGE-2).
func (t *translator) rangeTextFn(rt *check.TypeInfo, at parse.Node) string {
	name := "rtext'" + t.rangeValueName(rt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	bound := func(f string) T {
		if ordinalRangeElem(rt.Elem) {
			kind := "enum"
			if rt.Elem.Kind == check.TkBoolean {
				kind = "bool"
			}
			return eCall(t.textFn(kind, rt.Elem, at), []T{t.rangeValueElement(rt.Elem, eField(eVar("r"), f), at)})
		}
		if rt.Elem.Kind == check.TkChar {
			return ePrim("textCp", eField(eVar("r"), f))
		}
		return eCall(t.textFn("int", nil, at), []T{eField(eVar("r"), f)})
	}
	body := []T{sRet(ePrim("concat", ePrim("concat", bound("lo"), t.textLit("..")), bound("hi")))}
	t.gen = append(t.gen, fn(name, []T{param("r", t.rangeValueTy(rt, at), false)}, tyString, nil, nil, body))
	return name
}

// rangeCollectPreflight raises AllocationFailure before committing to a
// collection whose range is too long. The raw difference is exact even when
// the length would overflow the signed word used by count(r).
func rangeCollectPreflight() T {
	lo, hi := eField(eVar("r"), "lo"), eField(eVar("r"), "hi")
	tooLong := ePrim("le", eVal(valInt(maxLength)), ePrim("sub", hi, lo))
	return sCond(tooLong, []T{sRaise("allocationFailure")}, nil)
}

// rangeListFn: `rlist'R(r) return List(T)`: the elements lo..hi in order, each checked against T.
func (t *translator) rangeListFn(rt *check.TypeInfo, list *check.TypeInfo, at parse.Node) string {
	lt := t.ty(list, at)
	enc, _ := Encode(lt)
	name := fmt.Sprintf("rlist'%s'%x", t.rangeValueName(rt), hashOf(string(enc)))
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	body := t.rangeCollectionBody(rt, lt, eVal(valList(nil)), "append", at)
	t.gen = append(t.gen, fn(name, []T{param("r", t.rangeValueTy(rt, at), false)}, lt, nil, nil, body))
	return name
}

// rangeSetFn: `rset'R(r) return Set(T)`: the elements lo..hi as a Set (a Range is Iterable).
func (t *translator) rangeSetFn(rt *check.TypeInfo, set *check.TypeInfo, at parse.Node) string {
	st := t.ty(set, at)
	enc, _ := Encode(st)
	name := fmt.Sprintf("rset'%s'%x", t.rangeValueName(rt), hashOf(string(enc)))
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	body := t.rangeCollectionBody(rt, st, eVal(valSet(nil)), "insert", at)
	t.gen = append(t.gen, fn(name, []T{param("r", t.rangeValueTy(rt, at), false)}, st, nil, nil, body))
	return name
}

// rangeCollectionBody collects each retained value once, in order.
func (t *translator) rangeCollectionBody(rt *check.TypeInfo, resultTy, empty T, add string, at parse.Node) []T {
	out, i := eVar("out"), eVar("i")
	one := eVal(valInt(big.NewInt(1)))
	low, high := eField(eVar("r"), "lo"), eField(eVar("r"), "hi")
	runs, holed := check.DiscreteMemberRuns(rt.Elem)
	if rt.Elem.Kind == check.TkChar && holed && len(runs) != 0 {
		// Visit the retained ranks in [prefix(low), prefix(high+1)).
		// Converting each rank back to its glyph keeps the element type.
		_, prefix, glyph := t.glyphLoopConversions(rt.Elem, t.ty(rt.Elem, at), runs)
		end := eVar("end")
		zero := eVal(valInt(big.NewInt(0)))
		return []T{
			sDecl("out", resultTy, empty),
			sDecl("i", tyIntegral, eCall(prefix, []T{low})),
			sDecl("end", tyIntegral, eCall(prefix, []T{ePrim("add", high, one)})),
			sWhile(ePrim("lt", i, end), []T{ePrim("le", zero, i)}, []T{
				sAssign("out", ePrim(add, out, eCall(glyph, []T{i}))),
				sAssign("i", ePrim("add", i, one)),
			}),
			sRet(out),
		}
	}
	member := t.rangeValueElement(rt.Elem, i, at)
	var step []T
	if rt.Elem.Kind == check.TkChar {
		step = append(step, sDecl("member", t.ty(rt.Elem, at), member))
		member = eVar("member")
	}
	step = append(step,
		sAssign("out", ePrim(add, out, member)),
		sAssign("i", ePrim("add", i, one)),
	)
	body := []T{sDecl("out", resultTy, empty), sDecl("i", tyIntegral, low)}
	if holed {
		end := eVar("end")
		body = append(body, sDecl("end", tyIntegral, high))
		for _, run := range runs {
			first, last := eVal(valInt(big.NewInt(run.Low))), eVal(valInt(big.NewInt(run.High)))
			body = append(body,
				sAssign("i", low),
				sAssign("end", high),
				sCond(ePrim("lt", i, first), []T{sAssign("i", first)}, nil),
				sCond(ePrim("lt", last, end), []T{sAssign("end", last)}, nil),
				sWhile(ePrim("and", ePrim("le", i, last), ePrim("le", i, end)), []T{ePrim("le", first, i)}, step),
			)
		}
	} else {
		body = append([]T{rangeCollectPreflight()}, body...)
		body = append(body, sWhile(ePrim("le", i, high), nil, step))
	}
	return append(body, sRet(out))
}

// countableMax is the upper bound of `Countable`, the legacy `Count`: the
// signed 64-bit word (finding #2380 ruling 3).
var countableMax = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 63), big.NewInt(1))

// countableBounded: proof mode reads `Countable` as 0 .. 2**63 - 1 (finding
// #2380 ruling 3). A runtime unit is the exception: there the legacy `Count`
// is the bare signed word (the inRuntimeUnit carve-out of the checker), whose
// functions return -1 as a sentinel.
func (t *translator) countableBounded() bool {
	return t.proof && !t.cr.RuntimeUnit
}

// rangeElemBounds: the bounds of an integer element type, `Countable`'s
// among them; ok is false for `Integral` and any type with no integer bounds.
func rangeElemBounds(ti *check.TypeInfo) (lo, hi *big.Int, ok bool) {
	if ti == nil || check.IsRangeValue(ti) {
		return nil, nil, false
	}
	if ti.Kind == check.TkCountable && !check.IsWord(ti) && !check.IsWide(ti) {
		return big.NewInt(0), countableMax, true
	}
	if ti.Kind == check.TkIntegral && !check.IsWord(ti) && !check.IsWide(ti) {
		return nil, nil, false
	}
	return intTypeBounds(ti)
}

// rangeBindTarget: the element type T a value bound to ti takes from a range
// value: `Range(T)` (and `@Range(T)`), and the elements of a List(T) or
// Set(T) a range fills (R-09-RANGE-1).
func rangeBindTarget(ti *check.TypeInfo) *check.TypeInfo {
	if ti != nil && ti.Kind == check.TkRef && ti.Elem != nil {
		ti = ti.Elem
	}
	if ti == nil {
		return nil
	}
	if check.IsRangeValue(ti) {
		return ti.Elem
	}
	if ti.Kind == check.TkSequence || ti.Kind == check.TkSet {
		return ti.Elem
	}
	return nil
}

// rangeBindObligation (proof mode): a range value e bound to a slot of type
// ti whose elements are T values, e's elements of a wider type. The binding
// is an obligation of R-00-VERIFY-4 item 1 (R-09-RANGE-1, finding #2380
// ruling 1): when the range is non-empty its bounds are T values. It is the
// `require` of the generated `rbind'T(r, lo, hi) return r`, so the caller
// proves it from what it knows of the bounds: the ends of a literal `a..b`,
// 1 and count(xs) of `xs'range`, and the bounds of a type's `S'range`. Of any
// other range value the analysis knows only the element type, so the binding
// is proven only when that type's values are T values (the bounded analysis
// rests there; a range rebuilt from proven ends, `T(r'first)..T(r'last)`, is
// the remedy).
func (t *translator) rangeBindObligation(e parse.Expr, ti *check.TypeInfo) (T, bool) {
	dst := rangeBindTarget(ti)
	if dst == nil {
		return nil, false
	}
	dst = check.SubstituteInstance(t.cr, dst, t.subst)
	if dst == nil || dst.Kind == check.TkTypeParam || dst.Kind == check.TkContract || dst.Kind == check.TkBad {
		return nil, false
	}
	srcTy := t.typeOf(e)
	if srcTy == nil {
		return nil, false
	}
	if srcTy = check.SubstituteInstance(t.cr, srcTy, t.subst); !check.IsRangeValue(srcTy) {
		return nil, false
	}
	src := srcTy.Elem
	if el := check.RangeValueElem(t.cr, e); el != nil {
		src = check.SubstituteInstance(t.cr, el, t.subst)
	}
	if src == nil || src == dst {
		return nil, false
	}
	recorded := t.cr.RangeBindChecks[e] != nil || t.cr.RangeElemChecks[e] != nil
	tlo, thi, tok := rangeElemBounds(dst)
	if !tok || !isIntLike(dst) || !isIntLike(src) {
		if !recorded {
			return nil, false
		}
		// an element type the core holds as no integer (a glyph, an
		// enumeration): the analysis does not follow its bounds
		return eOpaque(t.rangeProofTy(src, e), []T{t.expr(e)}, describe(e),
			"RangeOverflow: the bounds of a range bound to "+check.DisplayName(t.cr, dst)+" are not proven "+check.DisplayName(t.cr, dst)+" values (the analysis does not follow them for this element type)", true), true
	}
	runs, holed := check.DiscreteMemberRuns(dst)
	if slo, shi, ok := rangeElemBounds(src); ok && !holed && slo.Cmp(tlo) >= 0 && shi.Cmp(thi) <= 0 {
		return nil, false // every value of the source's element type is a T
	}
	var r, lo, hi T
	switch x := e.(type) {
	case *parse.RangeExpr:
		r = eOpaque(t.rangeProofTy(src, e), nil, "a range value", "", true)
		lo, hi = t.expr(x.Low), t.expr(x.High)
	case *parse.AttrExpr:
		if id, ok := x.X.(*parse.IdentExpr); ok && x.Attr.Name == "range" {
			if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType {
				if a, b, ok := rangeElemBounds(sym.Type); ok {
					r, lo, hi = t.expr(e), eVal(valInt(a)), eVal(valInt(b))
				}
			} else if t.isListPositionRange(x) {
				r = t.expr(e)
				lo, hi = eVal(valInt(big.NewInt(1))), ePrim("count", t.expr(x.X))
			}
		}
	}
	if r == nil {
		r = t.expr(e)
		top := eOpaque(t.ty(src, e), nil, "a bound of a range value", "", true)
		lo, hi = top, top
	}
	return eCall(t.rangeBindFn(dst, src, tlo, thi, runs, holed, e), []T{r, lo, hi}), true
}

// rangeBindFn: `rbind'T(r, lo, hi) return r`, whose `require` is the
// binding's obligation: hi < lo (an empty range binds whatever its bounds),
// or both bounds are T values.
func (t *translator) rangeBindFn(dst, src *check.TypeInfo, tlo, thi *big.Int, runs []check.DiscreteMemberRun, holed bool, at parse.Node) string {
	rty := t.rangeProofTy(src, at)
	name := "rbind'" + check.DisplayName(t.cr, dst) + "'" + check.DisplayName(t.cr, src)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	lo, hi := eVar("lo"), eVar("hi")
	member := func(x T) T {
		if !holed {
			return nil
		}
		var in T
		for _, run := range runs {
			c := ePrim("and", ePrim("le", eVal(valInt(big.NewInt(run.Low))), x), ePrim("le", x, eVal(valInt(big.NewInt(run.High)))))
			if in == nil {
				in = c
			} else {
				in = ePrim("or", in, c)
			}
		}
		return in
	}
	var fits T
	if holed && len(runs) > 0 {
		fits = ePrim("and", member(lo), member(hi))
	} else {
		fits = ePrim("and", ePrim("le", eVal(valInt(tlo)), lo), ePrim("le", hi, eVal(valInt(thi))))
	}
	require := []T{ePrim("or", ePrim("lt", hi, lo), fits)}
	t.gen = append(t.gen, fn(name, []T{param("r", rty, false), param("lo", tyIntegral, false), param("hi", tyIntegral, false)},
		rty, require, nil, []T{sRet(eVar("r"))}))
	return name
}
