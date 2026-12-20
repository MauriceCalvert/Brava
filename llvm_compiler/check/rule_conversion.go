package check

import "bravac/parse"

// ruleEnumConversion enforces R-02-CONV-4 / §2.10: the type-name-
// as-function conversion does not apply to enumeration types — neither
// cross-enum (`OtherDay(Monday)`) nor integer-to-enum (`Day(2)`).
// Use Discrete.val(T, n) for an ordinal-to-variant mapping.
//
// The predicate fires when the call target is an IdentExpr that
// resolves to an enum type symbol AND the single argument is either
// a different enum or any integer-typed expression.
func (c *checker) ruleEnumConversion(call *parse.CallExpr) {
	if call == nil || len(call.Args) != 1 {
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil || sym.Kind != SymType {
		return
	}
	if sym.Type == nil || sym.Type.Kind != TkEnum {
		return
	}
	argType, ok := c.cr.TypeOf[call.Args[0].Value]
	if !ok || argType == nil {
		return
	}
	if argType.Kind == TkEnum && (argType == sym.Type || sameEnumFamily(argType, sym.Type)) {
		return
	}
	if GlyphLiteralCode(call.Args[0].Value) >= 0 {
		return // the static literal conversion Base("A") (R-02-CONV-9, R-02-GLYPH-5)
	}
	if argType.Kind == TkBad || argType.Kind == TkTypeParam {
		return
	}
	// Every other source has no conversion to an enumeration: an integer
	// of any representation (Byte, a word or 128-bit range included), a
	// Boolean, a real, a CodePoint value (`Base'try(c)` narrows one,
	// R-02-GLYPH-6), another enumeration (R-02-CONV-4).
	c.errorf(call.Span, "E_CONVERSION",
		"constructor-as-function does not apply to enumeration %q; use Discrete.val(T, n) for ordinal-to-variant conversion",
		id.Name.Name)
}

// ruleConversionFamily enforces R-02-CONV-3 / R-02-CONV-9 on a
// conversion to a numeric type, Boolean or CodePoint: `T(x)` converts
// within the family the spec names and nowhere else. A numeric T (an
// integer range of any representation, Byte, Integral, a delta or digits
// type) takes a numeric x; Boolean and an integer type convert both ways
// (Boolean as 0..1, finding #427); CodePoint takes a
// CodePoint (a subset widening), a glyph enumeration's member
// (R-02-GLYPH-6) or a one-glyph literal. Anything else — `Boolean(n)`,
// `CodePoint(n)` (written `CodePoint'code(n)`, R-02-CODE-3), `Small(b)`
// of a Boolean, an enumeration or a CodePoint, `Small(r)` of a range
// value — has no meaning and is E_CONVERSION (R-02-CONV-4). Enumeration
// targets are ruleEnumConversion's.
func (c *checker) ruleConversionFamily(call *parse.CallExpr) {
	target := c.conversionTarget(call)
	if target == nil {
		return
	}
	arg := call.Args[0].Value
	src := c.cr.TypeOf[arg]
	if src != nil && src.Kind == TkRef && src.Elem != nil {
		src = src.Elem // a guarded optional is its value (R-08-CHECK-2 judges the guard)
	}
	if src == nil || src.Kind == TkBad || src.Kind == TkTypeParam {
		return
	}
	numeric := func(t *TypeInfo) bool {
		if IsRangeValue(t) {
			return false
		}
		return isIntegerTarget(t) || t.Kind == TkDecimal || t.Kind == TkReal
	}
	ok := true
	switch {
	case IsRangeValue(target):
		return
	case numeric(target):
		// Boolean is the integer range 0..1 to a conversion: Byte(flag),
		// Boolean(n) range-checked (R-02-CONV-3 lists it; finding #427).
		ok = numeric(src) || (src.Kind == TkBoolean && isIntegerTarget(target))
	case target.Kind == TkBoolean:
		ok = src.Kind == TkBoolean || (isIntegerTarget(src) && !IsRangeValue(src))
	case target.Kind == TkChar:
		ok = src.Kind == TkChar || IsGlyphEnum(src) || GlyphLiteralCode(arg) >= 0
	default:
		return
	}
	if ok {
		return
	}
	name := c.typeName(target)
	c.errorf(call.Span, "E_CONVERSION",
		"there is no conversion %s(x) from %s: a conversion stays within the numeric types, Boolean, or a glyph enumeration to CodePoint (R-02-CONV-3, R-02-CONV-4, R-02-CONV-9)",
		name, c.typeName(src))
}

// ruleUnionConversion enforces R-02-CONV-9 / R-02-CONV-4 for a union of
// existing types (§5.1): a call `U(x)` whose callee names such a union
// has no meaning. A value enters the union by binding, through the
// single member its type is assignable to (R-05-INJECT-1), so the
// conversion spelling is rejected rather than read as a second
// injection (finding #518: `Inner(Tally(4))` wrapped the value twice).
func (c *checker) ruleUnionConversion(call *parse.CallExpr) {
	if call == nil {
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil || sym.Kind != SymType || !sym.Type.IsMemberUnion() {
		return
	}
	c.errorf(call.Span, "E_CONVERSION",
		"%s is a union of existing types, so `%s(...)` has no meaning: a value enters it by binding through its one member, e.g. `u: %s = x` (R-02-CONV-9, R-02-CONV-4, R-05-INJECT-1)",
		id.Name.Name, id.Name.Name, id.Name.Name)
}

// ruleStringConversion enforces R-02-CONV-6: the type-name-as-
// function form does not apply to the `String` class. Callers must
// use `to_string` from the Format package or an f-string.
//
// Finding #2295: a named collection type, a BoundedString or BoundedList
// among them, is a collection literal too (R-02-CONV-9, R-03-STRING-4):
// `Name(LineFeed, Tab)` lists its elements, each bound to the element
// type (R-07-LIT-10), and `Name(text)` of a String is no conversion, as
// `String(text)` is not (`named: Name = "h2"` binds the text). The
// elements went unchecked and the lowerer took the String for a code point.
func (c *checker) ruleStringConversion(call *parse.CallExpr) {
	if call == nil {
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil || sym.Kind != SymType || sym.Type == nil {
		return
	}
	if id.Name.Name != "String" {
		c.ruleNamedCollectionLiteral(call, id, sym.Type)
		return
	}
	if len(call.Args) != 1 || !IsText(sym.Type) {
		return
	}
	// `String(LineFeed)`: a one-element literal of a code point is the
	// list literal R-02-CONV-6 names, not a conversion
	if at := c.cr.TypeOf[call.Args[0].Value]; at != nil && at.Kind == TkChar && call.Args[0].Name.Name == "" {
		return
	}
	c.errorf(call.Span, "E_CONVERSION",
		"`String(x)` is not a conversion; use to_string(x) or f\"{x}\"")
}

// ruleNamedCollectionLiteral checks `X(...)` for a named List or Set type
// X other than the generic `List` / `Set` (a BoundedList, BoundedSet or
// BoundedString declaration among them): a collection literal whose
// elements bind to X's element type (R-02-CONV-9, R-07-LIT-10); for a text
// type, one String argument is the conversion R-02-CONV-6 rules out.
func (c *checker) ruleNamedCollectionLiteral(call *parse.CallExpr, id *parse.IdentExpr, ti *TypeInfo) {
	if id.Name.Name == "List" || id.Name.Name == "Set" || (ti.Kind != TkSequence && ti.Kind != TkSet) {
		return
	}
	if IsText(ti) && len(call.Args) == 1 && call.Args[0].Name.Name == "" {
		a := call.Args[0].Value
		if at := c.cr.TypeOf[a]; at != nil && at.Kind != TkChar && at.Kind != TkBad && GlyphLiteralCode(a) < 0 {
			c.errorf(call.Span, "E_CONVERSION",
				"`%s(x)` is not a conversion: %s is a list of code points, so `%s(...)` lists them (R-02-CONV-6, R-02-CONV-9, R-03-STRING-4); bind the text instead, e.g. `named: %s = x`",
				id.Name.Name, id.Name.Name, id.Name.Name, id.Name.Name)
			return
		}
	}
	c.checkSeqLiteralParts(call, ti)
}

// sameEnumFamily reports whether a and b are one enumeration and its
// subsets (R-02-SUBSET-2, finding #417): `Weekday(d)` narrows a `Day`
// to `type Weekday is Monday..Friday` and `Day(w)` widens it back. A
// subset shares its parent's EnumNames slice, so identity of the
// backing array identifies the family (two distinct enumerations that
// happen to spell the same names stay unrelated).
func sameEnumFamily(a, b *TypeInfo) bool {
	if a == nil || b == nil || a.Kind != TkEnum || b.Kind != TkEnum {
		return false
	}
	if !a.EnumSubset && !b.EnumSubset {
		return false
	}
	if len(a.EnumNames) == 0 || len(a.EnumNames) != len(b.EnumNames) {
		return false
	}
	return &a.EnumNames[0] == &b.EnumNames[0]
}
