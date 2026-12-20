package check

import (
	"math/big"

	"bravac/parse"
	"bravac/scan"
)

// Range values (§9.5, R-09-RANGE-1/-2; finding #1075). A range is a
// value with a type: `a..b`, `T'range`, `xs'range`, a call returning
// `Range(T)`, and every variable, parameter, field or element declared
// `Range(T)` carry the two bounds of one. The lowerer gives the value a
// run-time representation (its two bounds); the checker types the value
// and judges what may bind to a `Range(T)` slot:
//
//   - the element type of a range value binds to T as a value of it
//     would: `Range(Day)` never takes a `Range(Small)` (R-02-CONV-1);
//   - a range whose element is a wider integer type than T (an
//     `Integral` range such as `1..n`, a `Range(Position(xs))`) binds to
//     a bounded T when its bounds are T values: a non-empty range whose
//     static bounds lie outside T is rejected, any other is range-checked
//     where it is bound and panics RangeOverflow (R-02-ARITH-4, as
//     bindIterable checks a range bound to an `Iterable(T)`).

// rangeExprType types the range expression x: `Range(E)`, E the type of
// its bounds — the named discrete type one of them has, else Integral.
// Bounds of no discrete type (a Set or Map slice over String keys,
// R-09-IDX-12) keep the unnamed range type of old, with no element.
func (c *checker) rangeExprType(x *parse.RangeExpr) *TypeInfo {
	for _, b := range []parse.Expr{x.Low, x.High} {
		if t := c.cr.TypeOf[b]; t != nil && IsText(t) && GlyphLiteralCode(b) < 0 {
			return &TypeInfo{Kind: TkRange} // a String-keyed slice bound
		}
	}
	lt, ht := c.rangeBoundType(x.Low), c.rangeBoundType(x.High)
	elem := rangeBoundsElem(lt, ht)
	if elem == nil {
		return &TypeInfo{Kind: TkRange}
	}
	return &TypeInfo{Kind: TkRange, Elem: elem, Params: []*TypeInfo{elem}}
}

// rangeBoundsElem picks the element type of a range from the types of
// its bounds: a named one wins over an untyped one (a literal, Integral).
func rangeBoundsElem(lt, ht *TypeInfo) *TypeInfo {
	for _, t := range []*TypeInfo{lt, ht} {
		if discreteBound(t) && !isUntypedNumeric(t) && !t.Courier {
			return t
		}
	}
	if discreteBound(lt) && discreteBound(ht) {
		return typeIntegral
	}
	return nil
}

// discreteBound reports whether t is a discrete type a range bound may
// have (R-09-RANGE-4).
func discreteBound(t *TypeInfo) bool {
	if t == nil {
		return false
	}
	switch t.Kind {
	case TkRange, TkIntegral, TkCountable, TkByte, TkChar, TkEnum, TkBoolean:
		return true
	}
	return false
}

// DecimalLiteralMembershipUnits gives the first and last stored delta units
// inside a closed interval of exact literal bounds.
func DecimalLiteralMembershipUnits(rng *parse.RangeExpr, ti *TypeInfo) (lo, hi *big.Int, ok bool) {
	if !IsExact(ti) {
		return nil, nil, false
	}
	lower, lowerOK := evalExactBound(rng.Low)
	upper, upperOK := evalExactBound(rng.High)
	if !lowerOK || !upperOK {
		return nil, nil, false
	}
	scale := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(ti.DecScale)), nil)
	lo = ceilDiv(new(big.Int).Mul(lower.Num(), scale), lower.Denom())
	hi = floorDiv(new(big.Int).Mul(upper.Num(), scale), upper.Denom())
	limit := new(big.Int).Lsh(big.NewInt(1), 127)
	minUnits := new(big.Int).Neg(limit)
	maxUnits := new(big.Int).Sub(limit, big.NewInt(1))
	if lo.Cmp(maxUnits) > 0 || hi.Cmp(minUnits) < 0 {
		return big.NewInt(1), big.NewInt(0), true
	}
	if lo.Cmp(minUnits) < 0 {
		lo = minUnits
	}
	if hi.Cmp(maxUnits) > 0 {
		hi = maxUnits
	}
	return lo, hi, true
}

// RangeValueElem returns the element type of the range value e denotes,
// or nil when e is not a range value: a range expression, a `T'range`,
// a `xs'range` (whose positions widen to Integral), or an expression
// whose type is `Range(T)`.
func RangeValueElem(cr *CheckResult, e parse.Expr) *TypeInfo {
	if ax, ok := e.(*parse.AttrExpr); ok && ax.Attr.Name == "range" {
		if id, ok := ax.X.(*parse.IdentExpr); ok {
			if sym := cr.Refs[id]; sym != nil && sym.Kind == SymType && sym.Type != nil {
				return sym.Type
			}
		}
		if me, ok := ax.X.(*parse.MemberExpr); ok {
			// A package-qualified type (`Bits.Word64'range`, finding
			// #1232): its members, not plain integers.
			if obj, ok := me.Object.(*parse.IdentExpr); ok {
				if pkg := cr.Refs[obj]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
					for _, m := range pkg.Members.Symbols[me.Member.Name] {
						if m.Kind == SymType && m.Type != nil {
							return m.Type
						}
					}
				}
			}
		}
		return typeIntegral
	}
	if t := cr.TypeOf[e]; IsRangeValue(t) {
		return t.Elem
	}
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym := cr.Refs[id]; sym != nil && IsRangeValue(sym.Type) {
			return sym.Type.Elem
		}
	}
	return nil
}

// rangeElemBinds reports whether a range of element type from binds to a
// `Range(to)` slot: the same type, a type that widens to it, an untyped
// (Integral) element — its bounds then checked against to — or an
// element bound to a placeholder.
func (c *checker) rangeElemBinds(from, to *TypeInfo) bool {
	if from == nil || to == nil || from.Kind == TkBad || to.Kind == TkBad ||
		from.Kind == TkTypeParam || to.Kind == TkTypeParam || to.Kind == TkContract {
		return true
	}
	if from == to {
		return true
	}
	if rangeFamily(from) != rangeFamily(to) {
		return false // an integer range is no range of Day (R-02-CONV-1)
	}
	if isUntypedNumeric(from) || isUntypedNumeric(to) || from.Courier || to.Courier {
		return true
	}
	// Two named types: one range's elements are the other's only when
	// they are the same type or a subtype of it (R-02-COUNT-8).
	return c.sameNominal(from, to) || c.nominalWidens(from, to) || c.nominalWidens(to, from)
}

// rangeFamily is bindFamily with Byte counted an integer type: an
// integer range binds to a `Range(Byte)` with its bounds checked.
func rangeFamily(t *TypeInfo) string {
	if t.Kind == TkByte {
		return "integer"
	}
	return bindFamily(t)
}

// rangeNeedsCheck reports whether a range of element type from, bound to
// a `Range(to)` slot, must have its bounds checked against to.
func (c *checker) rangeNeedsCheck(from, to *TypeInfo) bool {
	if from == nil || to == nil || from == to || to.Kind == TkTypeParam || to.Kind == TkContract || to.Kind == TkBad {
		return false
	}
	if to.Courier || isUntypedNumeric(to) && !IsWord(to) && !IsWide(to) {
		return false // Range(Integral): every integer range binds
	}
	if c.nominalWidens(from, to) {
		return false // a subtype's range is a range of its parent
	}
	switch to.Kind {
	case TkRange, TkByte, TkIntegral, TkCountable, TkChar, TkEnum:
		return true
	}
	return false
}

// recordRangeBind records in CheckResult.RangeBindChecks a range value e
// bound to a `Range(T)` (or `@Range(T)`) slot whose bounds must be
// checked against T where it is bound.
func (c *checker) recordRangeBind(e parse.Expr, to *TypeInfo) {
	if e == nil || to == nil {
		return
	}
	if to.Kind == TkRef && to.Elem != nil {
		to = to.Elem
	}
	if !IsRangeValue(to) {
		return
	}
	from := RangeValueElem(c.cr, e)
	if from == nil || !c.rangeNeedsCheck(from, to.Elem) {
		return
	}
	if c.cr.RangeBindChecks == nil {
		c.cr.RangeBindChecks = make(map[parse.Expr]*TypeInfo)
	}
	c.cr.RangeBindChecks[e] = to
}

// checkStaticRangeValue reports E_UNPROVEN when a range expression of
// static bounds bound to a `Range(T)` slot is non-empty and a bound lies
// outside T: it would panic RangeOverflow on every execution
// (R-02-ARITH-4, R-00-VERIFY-4).
func (c *checker) checkStaticRangeValue(e parse.Expr, to *TypeInfo, what string) {
	x, ok := e.(*parse.RangeExpr)
	if !ok || !IsRangeValue(to) {
		return
	}
	lo, lok := c.staticIntValue(x.Low, 0)
	hi, hok := c.staticIntValue(x.High, 0)
	if !lok || !hok || lo.Cmp(hi) > 0 {
		return // not static, or empty: no element binds
	}
	tlo, thi, ok := staticBounds(to.Elem)
	if !ok {
		return
	}
	for _, b := range []struct {
		v *big.Int
		e parse.Expr
	}{{lo, x.Low}, {hi, x.High}} {
		if b.v.Cmp(tlo) < 0 || b.v.Cmp(thi) > 0 {
			c.reportStaticRange(b.e, b.v, tlo, thi, to.Elem, "a bound of the range bound to "+what)
			return
		}
	}
}

// rangeSlot returns the `Range(T)` type of a slot typed `Range(T)` or
// `@Range(T)`, else nil.
func rangeSlot(to *TypeInfo) *TypeInfo {
	if to != nil && to.Kind == TkRef && to.Elem != nil {
		to = to.Elem
	}
	if IsRangeValue(to) {
		return to
	}
	return nil
}

// ruleRangeValueOperand judges a range value as an operand of a binary
// operator (R-09-RANGE-2, R-06-BUILTIN-1; finding #1075). A range value is
// Equatable — `==` and `/=` between two range values compare their bounds
// — and the right operand of `in`. No order of range values is defined,
// so an ordering is E_CONTRACT_MISSING (finding #1085); any other operator
// is E_TYPE.
func (c *checker) ruleRangeValueOperand(bin *parse.BinaryExpr) {
	l, r := RangeValueElem(c.cr, bin.Left) != nil, RangeValueElem(c.cr, bin.Right) != nil
	if !l && !r {
		return
	}
	opnd := bin.Left
	if !l {
		opnd = bin.Right
	}
	switch bin.Op {
	case scan.KW_IN:
		if l {
			c.errorf(parse.NodeSpan(bin.Left), "E_TYPE",
				"a range value is not an element to test with `in`; `in` tests a value of its element type (R-09-RANGE-2)")
		}
	case scan.EQEQ, scan.SLASHEQ:
		if !(l && r) {
			c.errorf(parse.NodeSpan(opnd), "E_TYPE",
				"a range value compares only with a range value (R-02-CONV-1)")
		}
	case scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		c.errorf(parse.NodeSpan(opnd), "E_CONTRACT_MISSING",
			"no order of range values is defined (R-09-RANGE-2, finding #1085); compare their bounds, r'first and r'last")
	default:
		c.errorf(parse.NodeSpan(opnd), "E_TYPE",
			"a range value is not an operand of %s: a range is iterated, compared with ==, tested with `in` and read through 'first, 'last and count (R-09-RANGE-2)",
			bin.Op)
	}
}

// rangeBoundType is boundElemType extended to the spellings a bound of a
// named type has whose own expression the checker leaves untyped: a
// qualified conversion `Pkg.T(v)` and a type attribute `T'first`,
// `Pkg.T'last`.
func (c *checker) rangeBoundType(e parse.Expr) *TypeInfo {
	if t := c.cr.TypeOf[e]; t != nil && IsText(t) && GlyphLiteralCode(e) >= 0 {
		// A one-glyph literal with no context is a CodePoint (R-09-RANGE-4).
		return typeChar
	}
	if t := c.boundElemType(e); t != nil && t.Kind != TkBad {
		return t
	}
	typeOf := func(f parse.Expr) *TypeInfo {
		var sym *Symbol
		switch n := f.(type) {
		case *parse.IdentExpr:
			sym = c.cr.Refs[n]
		case *parse.MemberExpr:
			if obj, ok := n.Object.(*parse.IdentExpr); ok {
				if pkg := c.cr.Refs[obj]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
					if ms := pkg.Members.Symbols[n.Member.Name]; len(ms) > 0 {
						sym = ms[0]
					}
				}
			}
		}
		if sym != nil && sym.Kind == SymType {
			return sym.Type
		}
		return nil
	}
	switch x := e.(type) {
	case *parse.CallExpr:
		if len(x.Args) == 1 {
			if t := typeOf(x.Func); t != nil {
				return t
			}
		}
	case *parse.AttrExpr:
		if x.Attr.Name == "first" || x.Attr.Name == "last" {
			if t := typeOf(x.X); t != nil {
				return t
			}
		}
	}
	return c.cr.TypeOf[e]
}

// bindGlyphRange binds a range of one-glyph literals (`"a".."f"`) to a
// `Range(T)` slot of a glyph type T — CodePoint, a glyph subset of it or
// a glyph enumeration: each bound is that member (R-02-GLYPH-4), and the
// range is a Range(T). ok is false when x is no glyph range.
func (c *checker) bindGlyphRange(x *parse.RangeExpr, rt *TypeInfo) (bool, bool) {
	isGlyph := func(e parse.Expr) bool {
		t := c.cr.TypeOf[e]
		return t != nil && IsText(t) && GlyphLiteralCode(e) >= 0
	}
	if !isGlyph(x.Low) && !isGlyph(x.High) {
		return false, false
	}
	el := rt.Elem
	if el == nil || !(el.Kind == TkChar || el.Kind == TkEnum && el.EnumGlyphs != nil) {
		return false, true
	}
	for _, b := range []parse.Expr{x.Low, x.High} {
		if isGlyph(b) {
			c.markGlyphLiteral(b, el)
		}
	}
	if t := c.cr.TypeOf[x]; t != nil && IsRangeValue(t) {
		c.cr.TypeOf[x] = &TypeInfo{Kind: TkRange, Elem: el, Params: []*TypeInfo{el}}
	}
	return true, true
}
