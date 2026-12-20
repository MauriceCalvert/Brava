package check

import "bravac/parse"

// `T'try(x)` (R-02-ATTR-12) and `Position(xs)'try(n)` (R-02-POS-3,
// finding #466): the total narrowing. It returns `@T` â€” x when it lies
// in T, NONE otherwise â€” and for a position type `@Position(xs)`, n when
// it lies in 1..count(xs).
//
// Targets: integer range, digits and delta types (a raw Hardware float
// included, R-16-EXT-3), glyph enumerations and glyph subsets from a
// CodePoint (R-02-GLYPH-6), enumeration subsets from a parent member
// (R-02-SUBSET-2), and Position(xs) (findings #466, #470).

// PositionTypeCall returns e as the `Position(xs)` type form used as an
// attribute operand â€” a call of the bare name `Position` with one
// positional argument â€” or nil.
func PositionTypeCall(e parse.Expr) *parse.CallExpr {
	call, ok := e.(*parse.CallExpr)
	if !ok || len(call.Args) != 1 || call.Args[0].Name.Name != "" {
		return nil
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "Position" {
		return nil
	}
	return call
}

// TryAttrCall returns the AttrExpr of a `X'try(arg)` call, or nil.
func TryAttrCall(x *parse.CallExpr) *parse.AttrExpr {
	a, ok := x.Func.(*parse.AttrExpr)
	if !ok || a.Attr.Name != "try" {
		return nil
	}
	return a
}

// checkTryCall types a `X'try(arg)` call (its operand and argument are
// already checked) and reports a misuse.
func (c *checker) checkTryCall(x *parse.CallExpr, a *parse.AttrExpr) *TypeInfo {
	if len(x.Args) != 1 || x.Args[0].Name.Name != "" {
		c.errorf(x.Span, "E_ATTR", "'try takes exactly one positional argument, the value to narrow (R-02-ATTR-12)")
		return BadType
	}
	if pc := PositionTypeCall(a.X); pc != nil {
		if id, ok := pc.Args[0].Value.(*parse.IdentExpr); ok {
			if sym := c.cr.Refs[id]; sym != nil && sym.Type != nil &&
				(sym.Kind == SymVariable || sym.Kind == SymParameter) &&
				(sym.Type.Kind == TkSequence || IsText(sym.Type)) {
				return &TypeInfo{Kind: TkRef, Elem: typeIntegral}
			}
		}
		c.errorf(pc.Span, "E_TYPE",
			"the argument of Position(...) must be the name of a List or String parameter or local; bind it to a local first (R-02-POS-1)")
		return BadType
	}
	id, ok := a.X.(*parse.IdentExpr)
	var sym *Symbol
	if ok {
		sym = c.cr.Refs[id]
	}
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		c.errorf(a.Span, "E_ATTR", "'try narrows to a type: write T'try(x) with T a type name (R-02-ATTR-12)")
		return BadType
	}
	if !c.tryConvertible(x, a, id.Name.Name, sym.Type) {
		return BadType
	}
	return OptionalOf(sym.Type)
}

// isRealLiteral reports whether e is a real literal, possibly negated.
func isRealLiteral(e parse.Expr) bool {
	if u, ok := e.(*parse.UnaryExpr); ok {
		e = u.X
	}
	_, ok := e.(*parse.RealLiteral)
	return ok
}

// IsGlyphEnum reports whether t is a glyph enumeration (R-02-GLYPH-6):
// a code enumeration (member n has the glyph U+n, R-02-CODE-1) or an
// enumeration every variant of which carries a glyph. A subset of one
// shares its parent's glyphs.
func IsGlyphEnum(t *TypeInfo) bool {
	if t == nil || t.Kind != TkEnum {
		return false
	}
	if t.EnumCodes != nil {
		return true
	}
	if len(t.EnumGlyphs) == 0 {
		return false
	}
	for _, g := range t.EnumGlyphs {
		if g == "" {
			return false
		}
	}
	return true
}

// tryConvertible checks that T'try(x) names a target 'try narrows to and
// a source x for which T(x) is a legal exact conversion (R-02-ATTR-12):
//
//   - an integer range type, from an integer (a real source is a
//     rounding, E_CONVERSION_INEXACT);
//   - a digits or delta type, from an integer or a real of the same
//     family under the exactness rules of R-02-CONV-7 /
//     R-02-FLOAT-CONV-2 / R-02-FLOAT-DELTA-CONV-2 (a raw
//     Hardware.Float32 / Float64 is a digits source, R-16-EXT-3);
//   - a glyph enumeration (or a glyph subset of CodePoint, or CodePoint
//     itself), from a CodePoint (R-02-GLYPH-6);
//   - an enumeration subset, from a member of its parent (R-02-SUBSET-2).
//
// Any other target is E_ATTR; any other source E_CONVERSION, the
// diagnostic of the conversion T(x) itself (R-02-CONV-4).
func (c *checker) tryConvertible(x *parse.CallExpr, a *parse.AttrExpr, name string, t *TypeInfo) bool {
	arg := x.Args[0].Value
	src := c.cr.TypeOf[arg]
	if GlyphLiteralCode(arg) >= 0 && (t.Kind == TkChar || t.Kind == TkEnum) {
		c.markGlyphLiteral(arg, typeChar) // "A" is a CodePoint here
		src = c.cr.TypeOf[arg]
	}
	if src == nil || src.Kind == TkBad || src.Kind == TkTypeParam {
		return true // already reported, or judged at instantiation
	}
	if src.Kind == TkRef {
		c.errorf(parse.NodeSpan(arg), "E_TYPE",
			"%s'try narrows a value, not an optional: test it with `?` first (R-02-ATTR-12)", name)
		return false
	}
	noConv := func() bool {
		c.errorf(x.Span, "E_CONVERSION",
			"%s'try(x): there is no conversion %s(x) from %s, so there is nothing to narrow (R-02-ATTR-12, R-02-CONV-4)",
			name, name, c.typeName(src))
		return false
	}
	isInt := isIntegerTarget(src)
	isReal := src.Kind == TkReal || src.Kind == TkDecimal
	switch {
	case t.Kind == TkRange || t.Kind == TkByte || IsWord(t) || IsWide(t):
		// Every integer range type: Byte, a word range (Bits.Word64) and a
		// 128-bit one are ranges like any other (R-02-BYTE-2, R-02-ATTR-12).
		if isReal {
			c.errorf(x.Span, "E_CONVERSION_INEXACT",
				"%s'try(x) from a real value would round; write %s'try(round(x, m)) with a named mode (R-02-CONV-7, R-02-ATTR-12)",
				name, name)
			return false
		}
		if !isInt && src.Kind != TkBoolean { // Boolean converts as 0..1 (#1242)
			return noConv()
		}
	case t.Kind == TkReal || t.Kind == TkDecimal:
		if !isInt && !isReal {
			return noConv()
		}
		if t.Kind == TkDecimal && src.Kind == TkReal && !IsApproximate(src) && !isRealLiteral(arg) {
			// An untyped real that is no literal (a foreign float's
			// result): a digits value, so the delta <-> digits rule.
			c.errorf(x.Span, "E_CONVERSION",
				"no direct conversion between a delta and a digits type: go through a named integer type that states the unit (R-02-FLOAT-DELTA-CONV-2)")
			return false
		}
		return !c.conversionInexact(x.Span, name, t, arg, src)
	case t.Kind == TkChar:
		if src.Kind != TkChar {
			return noConv()
		}
	case t.Kind == TkEnum:
		if t.EnumSubset && src.Kind == TkEnum && (src == t || sameEnumFamily(src, t)) {
			return true
		}
		if IsGlyphEnum(t) && src.Kind == TkChar {
			return true
		}
		if !t.EnumSubset && !IsGlyphEnum(t) {
			c.errorf(a.Span, "E_CONVERSION",
				"%s'try: %s is neither a glyph enumeration nor an enumeration subset, so no conversion reaches it (R-02-ATTR-12, R-02-CONV-4)",
				name, name)
			return false
		}
		return noConv()
	default:
		c.errorf(a.Span, "E_ATTR",
			"'try narrows to a range, digits or delta type, a glyph enumeration, an enumeration subset or a Position(xs); %s is none (R-02-ATTR-12)", name)
		return false
	}
	return true
}

// declaredCallee is the FunctionDecl a bare call resolves to, with or
// without a body (userCallee requires one): the stdlib position
// producers are bodyless declarations.
func (c *checker) declaredCallee(call *parse.CallExpr) *parse.FunctionDecl {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.cr.Refs[id]
	}
	if sym == nil || sym.Kind != SymFunction {
		return nil
	}
	fd, _ := sym.Decl.(*parse.FunctionDecl)
	return fd
}
