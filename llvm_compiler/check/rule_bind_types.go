package check

import (
	"fmt"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// Binding-type compatibility (finding #458; R-02-CONV-1, no implicit
// conversions). A value bound to a typed slot — here, a call argument
// bound to its parameter — must have the slot's type, up to the implicit
// forms the specification names:
//
//   - T → @T, the optional promotion (§8);
//   - an untyped numeric literal, a named number or an arithmetic
//     expression (an exact intermediate, R-02-INT_RANGE-3) binds to any
//     numeric type; the range check at the binding is a proof obligation
//     (R-02-ARITH-4), and a bare integer literal in a real position keeps
//     its own diagnostic (R-01-NUMLIT_TYPE-6);
//   - Integral is the courier between integer types (R-02-COUNT-16,
//     R-02-SUBTYPE_ASSIGN-4).
//
// The predicate only judges value families it types reliably (Boolean,
// String, the integer types, Byte, digits, delta, enumerations); any
// other kind — groups, classes, unions, collections, contracts, type
// parameters, unresolved types — is accepted here and left to the rules
// that model it.

// bindFamily names the value family of ti, or "" when the checker's
// typing of that kind is not precise enough to reject a binding.
func bindFamily(ti *TypeInfo) string {
	if ti == nil {
		return ""
	}
	switch ti.Kind {
	case TkBoolean:
		return "Boolean"
	case TkSequence:
		// List(CodePoint), which Core names String (R-03-STRING-1): its
		// family is the text one the literal forms bind by.
		if IsText(ti) {
			return "String"
		}
	case TkIntegral, TkCountable:
		return "integer"
	case TkRange:
		// A subtype with bounds of a real base resolves to a TkRange
		// carrying its Parent; it belongs to the parent's family.
		if ti.Parent != nil {
			if f := bindFamily(ti.Parent); f != "" {
				return f
			}
		}
		return "integer"
	case TkByte:
		return "Byte"
	case TkReal:
		return "digits"
	case TkDecimal:
		return "delta"
	case TkEnum:
		return "enumeration"
	case TkChar:
		return "CodePoint"
	case TkUnion:
		// A variant list is its own type (R-05-INLINE-1); a union of
		// existing types is entered through injection (R-05-INJECT-1),
		// which checkUnionInjection judges.
		if !ti.IsMemberUnion() && len(ti.Cases) > 0 {
			return "union"
		}
	}
	return ""
}

// distinctUnions reports whether two variant-list unions are provably
// different declarations: their variants differ in number, in name, or
// in the names or kinds of their fields, or the two carry different
// declared names (Html.Node and Xml.Node, finding #569). A value of one
// never binds to the other (R-02-CONV-1).
func (c *checker) distinctUnions(a, b *TypeInfo) bool {
	if a == b {
		return false
	}
	if len(a.Cases) != len(b.Cases) {
		return true
	}
	for i := range a.Cases {
		ca, cb := a.Cases[i], b.Cases[i]
		if ca.Name != cb.Name || len(ca.Fields) != len(cb.Fields) {
			return true
		}
		for j := range ca.Fields {
			fa, fb := ca.Fields[j], cb.Fields[j]
			if fa.Name != fb.Name {
				return true
			}
			ta, tb := fa.Type, fb.Type
			if ta == nil || tb == nil || ta == tb || ta.Kind == TkTypeParam || tb.Kind == TkTypeParam ||
				ta.Kind == TkBad || tb.Kind == TkBad {
				continue
			}
			if ta.Kind != tb.Kind {
				return true
			}
		}
	}
	na, nb := c.typeName(a), c.typeName(b)
	return na != kindDisplayName(a) && nb != kindDisplayName(b) && na != nb
}

// distinctClasses reports whether two class types are provably different
// declarations: their private fields differ in name, in kind or in bounds
// (Clock's Duration, SignedDuration and Timestamp, finding #521). A value
// of one class never binds to another (R-02-CONV-1). Classes whose fields
// cannot be compared (no fields recorded, a type parameter) are left to
// the other checks.
func (c *checker) distinctClasses(a, b *TypeInfo) bool {
	if a == b {
		return false
	}
	// A class is its own type (R-02-CONV-1, R-07-STRUCT-1): two classes
	// declared apart never bind to each other, whatever their fields. A
	// library class whose data is private shows no fields here (Task,
	// TaskScope, Sender), so the field comparison below cannot tell them
	// apart (finding 2155: a TaskScope passed to Task.join).
	if da, db := c.classDeclVia(nominalClass(a)), c.classDeclVia(nominalClass(b)); da != nil && db != nil && da != db {
		return true
	}
	if len(a.Fields) == 0 || len(b.Fields) == 0 {
		return false
	}
	if len(a.Fields) != len(b.Fields) {
		return true
	}
	for i := range a.Fields {
		fa, fb := a.Fields[i], b.Fields[i]
		if fa.Name != fb.Name {
			return true
		}
		ta, tb := fa.Type, fb.Type
		if ta == tb || ta == nil || tb == nil || ta.Kind == TkTypeParam || tb.Kind == TkTypeParam {
			continue
		}
		// A field the generic class declares over its type parameter
		// (`key: K`) is compared through the instances' type arguments,
		// which a literal argument infers loosely (`make_indexed(42)`
		// binds K to Integral), so it does not distinguish the classes.
		if declaredOverTypeParam(a, i) || declaredOverTypeParam(b, i) {
			continue
		}
		if ta.Kind != tb.Kind {
			return true
		}
		if ta.Kind == TkRange && (ta.Low != tb.Low || ta.High != tb.High) {
			return true
		}
		if la, ha, ok := ExactBounds(ta); ok {
			lb, hb, ok := ExactBounds(tb)
			if !ok || la.Cmp(lb) != 0 || ha.Cmp(hb) != 0 {
				return true
			}
		} else if _, _, ok := ExactBounds(tb); ok {
			return true
		}
	}
	return false
}

// nominalClass is the generic class an instance was made from, or ti.
func nominalClass(ti *TypeInfo) *TypeInfo {
	if ti != nil && ti.InstanceOf != nil {
		return ti.InstanceOf
	}
	return ti
}

// declaredOverTypeParam reports whether field i of the generic instance
// ti is declared, in its generic base, with a type that names a type
// parameter (finding #594).
func declaredOverTypeParam(ti *TypeInfo, i int) bool {
	base := ti.InstanceOf
	if base == nil || i >= len(base.Fields) {
		return false
	}
	return mentionsTypeParam(base.Fields[i].Type)
}

// isNumericFamily reports whether f is one of the numeric families.
func isNumericFamily(f string) bool {
	switch f {
	case "integer", "Byte", "digits", "delta":
		return true
	}
	return false
}

// isArithOp reports whether op is an arithmetic operator whose result is
// an exact intermediate rather than a value of an operand's type.
func isArithOp(op scan.TokenKind) bool {
	switch op {
	case scan.PLUS, scan.MINUS, scan.STAR, scan.SLASH, scan.STARSTAR, scan.KW_MOD:
		return true
	}
	return false
}

// isUniversalNumeric reports whether e denotes an untyped numeric value:
// a numeric literal, a named number, or an arithmetic expression. Such a
// value adopts the numeric type of the slot it is bound to.
func (c *checker) isUniversalNumeric(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		return true
	case *parse.UnaryExpr:
		return x.Op == scan.MINUS || x.Op == scan.PLUS
	case *parse.BinaryExpr:
		return isArithOp(x.Op)
	case *parse.IdentExpr:
		return isNamedNumberSym(c.cr.Refs[x])
	case *parse.CallExpr:
		// `round` is the named rounding (R-02-CONV-8): its result is an
		// exact value committed to the slot it is bound to, whose type
		// the checker's choice among the three overloads does not carry.
		switch f := x.Func.(type) {
		case *parse.IdentExpr:
			if n := c.modularCallName(x); n == "ahead" || n == "nearest" {
				return true // an intermediate in the unit of the scale (R-02-MOD-4)
			}
			return f.Name.Name == "round"
		case *parse.MemberExpr:
			return f.Member.Name == "round"
		}
	case *parse.MemberExpr:
		if obj, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := c.cr.Refs[obj]; pkg != nil && pkg.Members != nil {
				if syms := pkg.Members.Symbols[x.Member.Name]; len(syms) > 0 {
					return isNamedNumberSym(syms[0])
				}
			}
		}
	}
	return false
}

// isNamedNumberSym reports whether sym is a named number: a constant
// declared without a type (R-02-NAMEDNUM-1).
func isNamedNumberSym(sym *Symbol) bool {
	if sym == nil || sym.Kind != SymConstant {
		return false
	}
	cd, ok := sym.Decl.(*parse.ConstDecl)
	return ok && cd.Typ == nil
}

// bindCompatible reports whether the value of e, typed from, may be bound
// to a slot of type to without an explicit conversion.
func (c *checker) bindCompatible(e parse.Expr, from, to *TypeInfo) bool {
	if ok, handled := c.typeRangeIterableBinds(e, to); handled {
		return ok // `T'range` into an Iterable(U) (finding #1010)
	}
	if ok, handled := c.pipelineBinds(e, to); handled {
		return ok // a Query step in method form (finding #1217)
	}
	if ok, handled := c.genericCtorBinds(e, from, to); handled {
		return ok // a generic group's construction (finding #1217)
	}
	if from == nil || to == nil || from.Kind == TkBad || to.Kind == TkBad {
		return true
	}
	if rt := rangeSlot(to); rt != nil {
		// A range value bound to a Range(T) slot: its elements must be T
		// values (R-09-RANGE-1, finding #1075).
		if x, ok := e.(*parse.RangeExpr); ok {
			if ok, handled := c.bindGlyphRange(x, rt); handled {
				return ok
			}
		}
		if el := RangeValueElem(c.cr, e); el != nil {
			return c.rangeElemBinds(el, rt.Elem)
		}
	}
	if _, ok := e.(*parse.RangeExpr); ok {
		// A range bound to a List or Set fills it with its elements:
		// they bind to its element type as to a Range(T) slot's
		// (R-09-RANGE-1), their bounds checked where they are not
		// already T values (finding #1217's survey).
		if tt := unwrapRef(to); tt != nil && (tt.Kind == TkSequence || tt.Kind == TkSet) {
			if el, want := RangeValueElem(c.cr, e), seqElementType(tt); el != nil && want != nil {
				if !c.rangeElemBinds(el, want) {
					return false
				}
				if c.rangeNeedsCheck(el, want) {
					if c.cr.RangeElemChecks == nil {
						c.cr.RangeElemChecks = map[parse.Expr]*TypeInfo{}
					}
					c.cr.RangeElemChecks[e] = want
				}
			}
		}
		return true // a Range value, not an integer
	}
	if ok, handled := c.collectBinds(e, from, to); handled {
		return ok // finding #1232
	}
	if ok, handled := c.iterableBinds(e, from, to); handled {
		return ok // finding #1010
	}
	// A call to a yield function produces the sequence of its yield
	// type (R-11-YIELD-1); the checker types the call by the yield type.
	if call, ok := e.(*parse.CallExpr); ok {
		if fd := c.calleeDecl(call); fd != nil && fd.Yields {
			from = &TypeInfo{Kind: TkSequence, Elem: from}
		}
	}
	// runtime unit's raw-memory carve-out (inRuntimeUnit): there `@Byte` is the raw
	// address of a heap value, so a List (a String among them: a
	// List(CodePoint), R-03-STRING-4), Set, Map or Channel binds to an
	// `@Byte` parameter (seq_at(coll, i) in collections.brava). User code
	// never reaches this (finding #631 tightened the rest).
	if to.Kind == TkRef && to.Elem != nil && to.Elem.Kind == TkByte && c.inRuntimeUnit() {
		if m, ok := e.(*parse.MemberExpr); ok && c.recordFieldIsWord(m) {
			// a runtime record's word field given where an address is
			// taken: the field's place (R-16-INTR-17), which
			// recordFieldAddresses records
			return true
		}
		switch AsList(from).Kind {
		case TkSequence, TkSet, TkCollection, TkChannel:
			return true
		}
	}
	// T → @T: the implicit optional promotion.
	if to.Kind == TkRef && from.Kind != TkRef {
		to = to.Elem
		if to == nil || to.Kind == TkBad {
			return true
		}
	}
	if from == to {
		return true
	}
	// A quoted literal where a List of a glyph enumeration or of a subset of
	// CodePoint is expected is that list (R-02-GLYPH-4), at a call argument
	// as at a declaration: decided before the collection-invariance rule,
	// which sees a String (List(CodePoint)) against a List(Base) (#1350).
	if IsText(from) && to.Kind == TkSequence {
		if el := seqElementType(to); el != nil && (el.Kind == TkEnum && el.EnumGlyphs != nil || el.Kind == TkChar && el.CharSubset) {
			if _, ok := parse.GlyphText(e); ok {
				return true
			}
		}
	}
	// @U → @T: a reference binds when its element would (§8: the
	// element of an `@T` is a T; R-02-CONV-1, no implicit conversion).
	if to.Kind == TkRef && from.Kind == TkRef {
		if isNoneRef(e) {
			return true
		}
		return c.bindCompatible(&parse.IdentExpr{}, from.Elem, to.Elem)
	}
	// @U → T: the element must bind; whether a `?` guard narrows the
	// value is the rule walk's to judge (R-08-CHECK-2, ruleRefBind).
	if from.Kind == TkRef && expectsPlain(to) && from.Elem != nil {
		return c.bindCompatible(&parse.IdentExpr{}, from.Elem, to)
	}
	// A Result is its own type (§17.7: a variant list, R-05-INLINE-1):
	// a Result value binds only to a Result slot, and a Result slot takes
	// only a Result (R-02-VAR-1, R-02-CONV-1; finding #1252 — the
	// universe's Result is modelled as a contract, which the structured
	// rule below admits anywhere). Two instances are judged by their type
	// arguments (instancesMatch, below). A placeholder stays open.
	if fr, tr := isResultShape(from), isResultShape(to); fr != tr {
		other := to
		if tr {
			other = from
		}
		if other.Kind != TkTypeParam && other.Kind != TkBad && other.Kind != TkContract {
			return false
		}
	}
	// A Range(T) value is not an element of T, nor an element a range
	// (R-09-RANGE-1): only range values bind to Range(T).
	if IsRangeValue(from) && to.Kind != TkTypeParam && to.Kind != TkContract && !(to.Kind == TkRange && !to.Named) {
		return false
	}
	if IsRangeValue(to) && from.Kind != TkTypeParam && !(from.Kind == TkRange && !from.Named) {
		return false
	}
	// Two instances of one generic type bind only when their type
	// arguments are the same types (R-04-PARAM-1, R-07-PARAM-1: each
	// combination of type arguments is its own type).
	if from.Kind == to.Kind && (isNominalAggregate(from.Kind) || from.Kind == TkContract) && !c.instancesMatch(from, to) {
		return false
	}
	// A function value binds to a function type only with the same
	// parameter and result types (R-02-VAR-1: a `function(Minute)` is
	// not a `function(Second)`).
	if from.Kind == TkFunc && to.Kind == TkFunc && !c.funcSignatureMatch(to, from) {
		return false
	}
	// The built-in collections are invariant too (R-02-VAR-1): a
	// List(PageIndex) is not a List(Index), a List(Dog) not a List(Cat).
	if from.Kind == to.Kind && isCollectionKind(from.Kind) && !c.collectionInstancesMatch(from, to) {
		return false
	}
	// A List of a narrow element is not a List of an element with another
	// slot width, whatever the element types' numeric families (R-02-VAR-1,
	// finding #2401): `List(0..10)` is not a `List(Count)`. A `List(Count)`
	// slot is read and written at the word, so a narrow seq bound to it
	// would take 8-byte stores into 1-byte slots. A `List` literal is typed
	// by its target, and a list of a wide element bound to a narrow one is
	// read through the seq's own width tag.
	if from.Kind == TkSequence && to.Kind == TkSequence && !isListLiteral(e) && !IsText(from) && !IsText(to) {
		if fe, te := seqElementType(from), seqElementType(to); fe != nil && te != nil &&
			fe.Kind != TkBad && te.Kind != TkBad && fe.Kind != TkTypeParam && te.Kind != TkTypeParam {
			if ft := SlotTag(fe); ft != SlotTagWord && ft != SlotTag(te) && !isEnumSubsetOf(fe, te) {
				return false
			}
		}
	}
	if from.Kind == TkClass && to.Kind == TkClass && (LibraryCollectionView(from) != from && len(to.Fields) > 0 ||
		LibraryCollectionView(to) != to && len(from.Fields) > 0) {
		// the library's `class List(T)` / Set / Map (a List operation's
		// parameter) is the built-in collection: no other class binds to
		// it, nor it to one (Parse's repeat(p: Parser(Match), n) beside
		// List's repeat(s: List(T), n))
		return false
	}
	if from.Kind == TkClass && to.Kind == TkClass {
		// A Parser where a BuiltParser is expected is ruleParserBuildArg's
		// to judge (R-17-PARSE-24: a compile-time-evaluable parser is
		// prebuilt; any other is E_TYPE there).
		if IsParserClass(from) && IsBuiltParserClass(to) {
			return true
		}
		return !c.distinctClasses(from, to)
	}
	ff, tf := bindFamily(from), bindFamily(to)
	// A group or class is its own type: no value of another family binds
	// to it, nor it to one (a String is not a Box, finding #567). A
	// generic instance (the library's own `class List(T)`, Parser(Match))
	// and a `&` the checker types as String by default are left to the
	// rules that model them.
	if isPlainRecord(from) && tf != "" || isPlainRecord(to) && ff != "" {
		if _, concat := e.(*parse.ConcatExpr); !concat || IsText(from) {
			return false
		}
	}
	// A quoted literal where a List of a glyph enumeration or of a subset of
	// CodePoint is expected is the list of the members with those glyphs
	// (R-02-GLYPH-4): at every binding site, not only a declaration
	// (markGlyphLiteral reports a non-member).
	if IsText(from) && to.Kind == TkSequence {
		if el := seqElementType(to); el != nil && (el.Kind == TkEnum && el.EnumGlyphs != nil || el.Kind == TkChar && el.CharSubset) {
			if _, ok := parse.GlyphText(e); ok {
				return true
			}
		}
	}
	if ff == "" || tf == "" {
		return c.structuredBinds(e, from, to, ff, tf)
	}
	if isNumericFamily(ff) && c.isUniversalNumeric(e) {
		return isNumericFamily(tf)
	}
	// R-02-GLYPH-4: a one-glyph literal where a CodePoint is expected is
	// that member.
	if ff == "String" && tf == "CodePoint" && GlyphLiteralCode(e) >= 0 {
		return true
	}
	// ... and where a glyph enumeration is expected, the member with that
	// glyph (markGlyphLiteral reports a non-member, #431).
	if IsText(from) && to.Kind == TkEnum && to.EnumGlyphs != nil {
		if _, ok := parse.GlyphText(e); ok {
			return true
		}
	}
	// ... and where a List of a glyph enumeration is expected, the list of
	// the members with those glyphs (R-02-GLYPH-4).
	if IsText(from) && to.Kind == TkSequence {
		if el := seqElementType(to); el != nil && (el.Kind == TkEnum && el.EnumGlyphs != nil || el.Kind == TkChar && el.CharSubset) {
			if _, ok := parse.GlyphText(e); ok {
				return true
			}
		}
	}
	switch {
	case ff == "integer" && tf == "integer":
		// Integral is the courier (R-02-COUNT-16, R-02-SUBTYPE_ASSIGN-4);
		// two named range types bind only narrower → wider within one
		// subtype chain (R-02-COUNT-8, R-02-SUBTYPE_ASSIGN-1..3).
		if !isNamedRange(from) || !isNamedRange(to) {
			return true
		}
		return c.nominalWidens(from, to)
	case ff == "digits" && tf == "digits":
		// Real / Real32 / Real64, the library's stand-in for
		// `T: Approximate`, take any approximate value; between declared
		// digits types (Hardware.Float32 / Float64 among them) the
		// subtype chain decides (R-02-SUBTYPE_ASSIGN-5).
		if isGenericReal(from) || isGenericReal(to) {
			return true
		}
		return c.nominalWidens(from, to)
	case ff == "delta" && tf == "delta":
		return c.nominalWidens(from, to)
	case ff == "enumeration" && tf == "enumeration":
		// Two distinct enumerations are disjoint (R-02-CONV-4); an
		// enumeration and its subsets are one family (R-02-SUBSET-1,
		// whose narrowing R-02-SUBSET-2 judges).
		return c.sameEnumIdentity(from, to)
	case ff == "union" && tf == "union":
		return !c.distinctUnions(from, to)
	case ff == tf:
		return true
	case (ff == "Byte" && tf == "integer") || (ff == "integer" && tf == "Byte"):
		// Byte and the integer types meet through Integral.
		return !isNamedRange(from) && !isNamedRange(to)
	}
	return false
}

// sameEnumIdentity reports whether the enumerations a and b are one
// enumeration or members of one family (a parent and its subsets share
// the backing EnumNames array, sameEnumFamily), or one declaration
// resolved twice.
func (c *checker) sameEnumIdentity(a, b *TypeInfo) bool {
	if a == b || len(a.EnumNames) == 0 || len(b.EnumNames) == 0 {
		return true
	}
	if &a.EnumNames[0] == &b.EnumNames[0] {
		return true
	}
	if len(a.EnumNames) != len(b.EnumNames) {
		return false
	}
	na, nb := c.bindTypeName(a), c.bindTypeName(b)
	if na == "" || nb == "" || na == kindDisplayName(a) || nb == kindDisplayName(b) {
		// A name the checker cannot recover: the members decide.
		for i := range a.EnumNames {
			if a.EnumNames[i] != b.EnumNames[i] {
				return false
			}
		}
		return true
	}
	return na == nb
}

// isRecordKind reports whether k is a group or class kind.
func isRecordKind(k TypeKind) bool { return k == TkGroup || k == TkClass }

// isPlainRecord reports whether ti is a group or class that is not a
// generic instance.
func isPlainRecord(ti *TypeInfo) bool {
	return isRecordKind(ti.Kind) && len(ti.Params) == 0 && ti.GenericName == "" && ti.InstanceOf == nil
}

// isNominalAggregate reports whether k is a declared aggregate kind that
// a type parameter list can instantiate.
func isNominalAggregate(k TypeKind) bool {
	return k == TkGroup || k == TkClass || k == TkUnion
}

// isCollectionKind reports whether k is a built-in parameterised
// collection kind: List, Set or Map.
func isCollectionKind(k TypeKind) bool {
	return k == TkSequence || k == TkSet || k == TkCollection
}

// collectionInstancesMatch reports whether a value of the collection
// type from binds to the same kind of collection to as far as their type
// arguments go (R-02-VAR-1: invariant). The one widening is a List of an
// enumeration subset where a List of its parent is expected
// (R-02-SUBSET-3).
func (c *checker) collectionInstancesMatch(from, to *TypeInfo) bool {
	if from.Kind == TkSequence {
		fe, te := seqElementType(from), seqElementType(to)
		if isEnumSubsetOf(fe, te) {
			return true
		}
	}
	return c.typeArgMatch(from, to)
}

// isEnumSubsetOf reports whether every member of the enumeration s is a
// member of the enumeration t: s is t, or a subset of t's family whose
// ordinal (or code point) window lies inside t's (R-02-SUBSET-1).
func isEnumSubsetOf(s, t *TypeInfo) bool {
	if s == nil || t == nil {
		return false
	}
	if s == t {
		return true
	}
	switch {
	case s.Kind == TkEnum && t.Kind == TkEnum && s.EnumSubset && sameEnumFamily(s, t):
		return !t.EnumSubset || (t.Low <= s.Low && s.High <= t.High)
	case s.Kind == TkChar && t.Kind == TkChar && s.CharSubset:
		return !t.CharSubset || (t.Low <= s.Low && s.High <= t.High)
	}
	return false
}

// instancesMatch reports whether from and to, both groups, classes or
// unions, may be the same type as far as their type arguments go: false
// only when both are instances of one generic base and a pair of
// arguments are known to differ.
func (c *checker) instancesMatch(from, to *TypeInfo) bool {
	if from == to {
		return true
	}
	fb, tb := c.cr.GenericBase(from), c.cr.GenericBase(to)
	if fb == nil || fb != tb || len(from.Params) != len(to.Params) {
		return true
	}
	for i := range from.Params {
		if !c.typeArgMatch(from.Params[i], to.Params[i]) {
			return false
		}
	}
	return true
}

// typeArgMatch reports whether two type arguments may denote the same
// type. Unresolved types and type parameters match anything; the
// untyped numeric types (Integral, Real — what a literal argument
// infers) match any type of their family.
func (c *checker) typeArgMatch(a, b *TypeInfo) bool {
	if a == nil || b == nil || a == b {
		return true
	}
	for _, t := range []*TypeInfo{a, b} {
		switch t.Kind {
		case TkBad, TkTypeParam, TkContract:
			return true
		}
	}
	fa, fb := bindFamily(a), bindFamily(b)
	if (fa != "" || fb != "") && a.Kind != TkSequence && b.Kind != TkSequence {
		// (a String is the List(CodePoint) it is: compared element-wise
		// below, as every List, so List(T) takes it)
		if fa != fb {
			return false
		}
		if isUntypedNumeric(a) || isUntypedNumeric(b) {
			return true
		}
		switch fa {
		case "integer", "digits", "delta", "enumeration":
			return c.sameNominal(a, b)
		}
		return true
	}
	if a.Kind != b.Kind {
		return false
	}
	switch a.Kind {
	case TkGroup, TkClass, TkUnion:
		ba, bb := c.cr.GenericBase(a), c.cr.GenericBase(b)
		if ba != nil || bb != nil {
			return ba == bb && c.instancesMatch(a, b)
		}
		return c.typeName(a) == c.typeName(b)
	case TkRef, TkSequence, TkSet, TkChannel:
		ea, eb := a.Elem, b.Elem
		if ea == nil && len(a.Params) > 0 {
			ea = a.Params[0]
		}
		if eb == nil && len(b.Params) > 0 {
			eb = b.Params[0]
		}
		return c.typeArgMatch(ea, eb)
	case TkCollection:
		ak, av := mapKeyValue(a)
		bk, bv := mapKeyValue(b)
		return c.typeArgMatch(ak, bk) && c.typeArgMatch(av, bv)
	}
	return true
}

// mapKeyValue returns a Map type's key and value types, from its Key /
// Value fields or, on an instance that records only its type arguments,
// from Params.
func mapKeyValue(t *TypeInfo) (*TypeInfo, *TypeInfo) {
	k, v := t.Key, t.Value
	if k == nil && len(t.Params) > 0 {
		k = t.Params[0]
	}
	if v == nil && len(t.Params) > 1 {
		v = t.Params[1]
	}
	return k, v
}

// isUntypedNumeric reports whether ti is a numeric type with no declared
// identity: Integral, the type of a range value, or a bare Real.
func isUntypedNumeric(ti *TypeInfo) bool {
	switch ti.Kind {
	case TkIntegral, TkCountable:
		return !IsWord(ti) && !IsWide(ti) && ti.HwBits == 0
	case TkRange:
		return !ti.Named
	case TkReal:
		return isGenericReal(ti)
	}
	return false
}

// GlyphLiteralCode returns the code point of e when e is a plain quoted
// literal of exactly one code point (R-02-GLYPH-4), else -1.
func GlyphLiteralCode(e parse.Expr) int64 {
	lit, ok := e.(*parse.StringLiteral)
	if !ok || lit.IsFmt || lit.IsTriple {
		return -1
	}
	t := lit.Text
	if len(t) < 2 || t[0] != '"' || t[len(t)-1] != '"' {
		return -1
	}
	body := strings.ReplaceAll(t[1:len(t)-1], `""`, `"`)
	rs := []rune(body)
	if len(rs) != 1 {
		return -1
	}
	return int64(rs[0])
}

// markGlyphLiteral types a one-glyph literal bound to a CodePoint slot
// as that CodePoint, so the lowerer emits the scalar, not a String.
func (c *checker) markGlyphLiteral(e parse.Expr, to *TypeInfo) {
	if to != nil && to.Kind == TkRef {
		to = to.Elem
	}
	if to == nil {
		return
	}
	ti := c.cr.TypeOf[e]
	if ti == nil || !IsText(ti) {
		return
	}
	text, plain := parse.GlyphText(e)
	if !plain {
		return
	}
	switch {
	case to.Kind == TkChar:
		if GlyphLiteralCode(e) >= 0 {
			c.cr.TypeOf[e] = to
			return
		}
		// R-02-GLYPH-4 (#431): a literal of two or more glyphs, or "",
		// where one CodePoint is expected.
		c.errorf(parse.NodeSpan(e), "E_GLYPH_NOT_MEMBER",
			"%s where one CodePoint is expected: a literal of exactly one glyph is that member (R-02-GLYPH-4)", lit(text))
	case to.Kind == TkSequence:
		el := seqElementType(to)
		if el != nil && el.Kind == TkChar && el.CharSubset {
			// A subset of CodePoint (R-02-SUBSET-1, an `Ascii`'s AsciiChar):
			// the literal is the list of its code points, each of
			// which must be a member of the subset (R-02-GLYPH-4).
			for _, r := range text {
				if !charSubsetHas(el, int64(r)) {
					c.errorf(parse.NodeSpan(e), "E_GLYPH_NOT_MEMBER",
						"%s as a List(%s): U+%04X is not a member of %s (R-02-GLYPH-4)",
						lit(text), DisplayName(c.cr, el), r, DisplayName(c.cr, el))
					return
				}
			}
			c.cr.TypeOf[e] = to
			return
		}
		if el == nil || el.Kind != TkEnum || el.EnumGlyphs == nil {
			return
		}
		for _, r := range text {
			found := false
			for _, g := range el.EnumGlyphs {
				if g == string(r) {
					found = true
					break
				}
			}
			if !found {
				c.errorf(parse.NodeSpan(e), "E_GLYPH_NOT_MEMBER",
					"%s as a List(%s): %q is not the glyph of a member of %s (R-02-GLYPH-4)",
					lit(text), DisplayName(c.cr, el), string(r), DisplayName(c.cr, el))
				return
			}
		}
		c.cr.TypeOf[e] = to
	case to.Kind == TkEnum && to.EnumGlyphs != nil:
		for _, g := range to.EnumGlyphs {
			if g == text && g != "" {
				c.cr.TypeOf[e] = to
				return
			}
		}
		c.errorf(parse.NodeSpan(e), "E_GLYPH_NOT_MEMBER",
			"%s is not the glyph of a member of %s (R-02-GLYPH-4)", lit(text), DisplayName(c.cr, to))
	}
}

// isGlyphElemList reports whether ti is a List whose element type is a
// glyph enumeration or a subset of CodePoint (never String itself).
func isGlyphElemList(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkSequence {
		return false
	}
	el := seqElementType(ti)
	return el != nil && (el.Kind == TkEnum && el.EnumGlyphs != nil || el.Kind == TkChar && el.CharSubset)
}

// charSubsetHas reports whether code point n is a member of the subset t
// of CodePoint (inside its bounds, outside its `except` holes).
func charSubsetHas(t *TypeInfo, n int64) bool {
	if n < t.Low || n > t.High {
		return false
	}
	for _, h := range t.CharHoles {
		if h == n {
			return false
		}
	}
	return true
}

// lit quotes a literal's text for a diagnostic.
func lit(s string) string { return `"` + s + `"` }

// markGlyphArgs applies markGlyphLiteral to each argument of call against
// the parameter of the chosen overload cand.
func (c *checker) markGlyphArgs(call *parse.CallExpr, cand *Symbol) {
	params := callParamTypes(call, cand)
	// A parameter typed by a type parameter (`sub: List(T)`, `e: T`) has
	// its expected type once T is bound from the other arguments
	// (R-02-GLYPH-4, finding #1350). A quoted literal never binds T
	// itself: it is typed by the slot, not the slot by it.
	var subst map[string]*TypeInfo
	for i, pt := range params {
		if !mentionsTypeParam(libraryCollectionViewDeep(pt, 0)) {
			continue
		}
		if subst == nil {
			subst = map[string]*TypeInfo{}
			for j, qt := range params {
				a := call.Args[j].Value
				if ti := c.cr.TypeOf[a]; ti != nil && IsText(ti) {
					if _, plain := parse.GlyphText(a); plain {
						continue
					}
				}
				unifyTypeParams(libraryCollectionViewDeep(qt, 0), c.callArgType(call, j, cand, qt), subst)
			}
		}
		pt = c.substituteInstance(libraryCollectionViewDeep(pt, 0), subst)
		params[i] = pt
	}
	for i, pt := range params {
		c.markGlyphLiteral(call.Args[i].Value, pt)
	}
}

// isNamedRange reports whether ti is a declared (nominal) integer range
// type rather than Integral or the type of a range value.
func isNamedRange(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkRange && ti.Named
}

// isGenericReal reports whether ti is the standard library's approximate
// value of any digits type: Real / Real32 / Real64 (R-02-FLOAT-REAL-1), or
// a real subtype whose chain bottoms out in it without declared bounds of
// its own. Hardware.Float32 / Float64 are declared digits types of their
// own (§17.30, R-16-EXT-3: a foreign float reaches a digits type through
// T'try), so they bind nominally (finding #596).
func isGenericReal(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkReal && !ti.HasRealBounds && ti.HardwareName == ""
}

// nominalWidens reports whether a value of the declared type from binds
// to the declared type to without conversion: the same type, or to is an
// ancestor of from in a subtype chain (narrower → wider,
// R-02-SUBTYPE_ASSIGN-1). Wider → narrower and siblings need an explicit
// conversion (R-02-SUBTYPE_ASSIGN-2, -3).
func (c *checker) nominalWidens(from, to *TypeInfo) bool {
	for t := from; t != nil; t = t.Parent {
		if c.sameNominal(t, to) {
			return true
		}
	}
	return false
}

// sameNominal reports whether a and b denote the same declared type. The
// pointer decides; a declaration resolved twice (reached through two
// import paths) yields structurally equal TypeInfos with one name.
func (c *checker) sameNominal(a, b *TypeInfo) bool {
	if a == b {
		return true
	}
	if a.Kind != b.Kind || a.Low != b.Low || a.High != b.High ||
		a.RealLow != b.RealLow || a.RealHigh != b.RealHigh ||
		a.DecScale != b.DecScale || a.HwBits != b.HwBits {
		return false
	}
	na := c.typeName(a)
	return na != "" && na == c.typeName(b) && na != kindDisplayName(a)
}

// checkBinding reports E_TYPE when the value of e cannot be bound to a
// slot of type to — a declaration's initialiser, an assignment, a return
// value (R-02-ARITH-4 lists the binding sites). what names the slot.
func (c *checker) checkBinding(e parse.Expr, to *TypeInfo, what string) {
	if e == nil || to == nil {
		return
	}
	c.recordFnBinding(e, to, what)
	if c.checkUnitBinding(e, to) { // R-02-UNIT-8: the binding's diagnostic
		return
	}
	c.markSingleLiterals(e, to)
	if isGlyphElemList(to) {
		c.markGlyphLiteral(e, to) // R-02-GLYPH-4 at every binding site
	}
	if c.checkUnionInjection(e, to, what) {
		c.checkStaticRange(e, to, what) // #785: through the union member
		return
	}
	c.checkStaticRange(e, to, what) // #785, R-02-ARITH-4
	from := c.cr.TypeOf[e]
	if c.genericNarrowing(e, from, to, what) || c.entersViaCall(e, to) { // R-02-CONV-7, #3496
		return
	}
	if c.checkBoundedBinding(e, from, to, what) { // R-17-BOUNDED-2/3 (#530)
		return
	}
	if c.bindCompatible(e, from, to) {
		c.noteCollectBind(e, to) // finding #1232
		c.markGlyphLiteral(e, to)
		c.recordLiteralColl(e, to)
		c.checkMapLiteralParts(e, to)
		return
	}
	if pd := c.pipelineDisplay(e); pd != "" {
		if strings.HasPrefix(what, "variable ") && !c.slotTakesStream(to) {
			return // R-09-IDX-8 (ruleLazyIndexAssign) reports a single-value slot
		}
		c.errorf(parse.NodeSpan(e), "E_TYPE",
			"%s expects %s, got %s; a collection's element type is invariant: convert the elements explicitly (R-02-VAR-1)",
			what, c.slotName(to), pd)
		return
	}
	if got, why := c.genericCtorMismatch(e, from, to); why != "" { // finding #1237
		c.errorf(parse.NodeSpan(e), "E_TYPE", "%s expects %s, got %s; %s",
			what, c.bindTypeName(to), got, why)
		return
	}
	tn, fn := c.bindTypeName(to), c.bindTypeName(from)
	if tn == fn {
		tn, fn = c.qualifiedTypeName(to, tn), c.qualifiedTypeName(from, fn)
	}
	c.errorf(parse.NodeSpan(e), "E_TYPE",
		"%s expects %s, got %s; there is no implicit conversion (R-02-CONV-1)",
		what, tn, fn)
}

// slotTakesStream reports whether a slot of type to can hold a stream: a
// collection, an Iterable(T) or a String (optionally wrapped in `@`).
func (c *checker) slotTakesStream(to *TypeInfo) bool {
	if to != nil && to.Kind == TkRef {
		to = to.Elem
	}
	if to == nil {
		return false
	}
	if lib := LibraryCollectionView(to); lib != nil {
		to = lib
	}
	return isCollectionKind(to.Kind) || IsText(to) || IsIterableContract(c.cr, to)
}

// qualifiedTypeName prefixes name with the package that declares ti, so
// two types of one name from different packages (Html.Node, Xml.Node)
// read apart in a diagnostic.
func (c *checker) qualifiedTypeName(ti *TypeInfo, name string) string {
	sym := c.cr.SymbolForType(ti)
	if sym == nil {
		sym = c.importedTypeSymbol(ti)
	}
	if sym != nil && sym.Scope != nil {
		pd, _ := sym.Scope.Owner.(*parse.PackageDecl)
		if f, ok := sym.Scope.Owner.(*parse.File); ok {
			for _, d := range f.Decls {
				if p, ok := d.(*parse.PackageDecl); ok {
					pd = p
					break
				}
			}
		}
		if pd == nil {
			// A loaded package's members sit in the scope its namespace
			// symbol carries.
			for cur := c.scope; cur != nil; cur = cur.Parent {
				for n, syms := range cur.Symbols {
					for _, ps := range syms {
						if ps != nil && ps.Kind == SymPackage && ps.Members == sym.Scope {
							return n + "." + name
						}
					}
				}
			}
		}
		if pd != nil && len(pd.Name) > 0 {
			parts := make([]string, len(pd.Name))
			for i, id := range pd.Name {
				parts[i] = id.Name
			}
			return strings.Join(parts, ".") + "." + name
		}
	}
	return name
}

// importedTypeSymbol finds the imported type symbol bound to ti.
func (c *checker) importedTypeSymbol(ti *TypeInfo) *Symbol {
	for cur := c.scope; cur != nil; cur = cur.Parent {
		for _, imp := range cur.Imports {
			for _, syms := range imp.Symbols {
				for _, s := range syms {
					if s != nil && s.Kind == SymType && s.Type == ti {
						return s
					}
				}
			}
		}
	}
	return nil
}

// checkReturnBindings binds each value of a return statement to the
// enclosing function's declared return type.
func (c *checker) checkReturnBindings(st *parse.ReturnStmt) {
	fd := c.currentFn
	if fd == nil || fd.Yields {
		return
	}
	sym := c.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != len(st.Values) {
		return
	}
	for i, v := range st.Values {
		c.checkBinding(v, sym.Type.Returns[i],
			fmt.Sprintf("return value of %q", fd.Name.Name))
	}
}

// bindTypeName renders ti for a binding diagnostic.
func (c *checker) bindTypeName(ti *TypeInfo) string {
	if ti != nil && ti.Kind == TkReal && ti.HardwareName != "" {
		return "Hardware." + ti.HardwareName
	}
	if ti != nil && ti.Kind == TkRef && ti.Elem != nil {
		return "@" + c.bindTypeName(ti.Elem)
	}
	if ti != nil && ti.Kind == TkFunc {
		params := make([]string, len(ti.Params))
		for i, p := range ti.Params {
			params[i] = c.bindTypeName(p)
		}
		out := "function(" + strings.Join(params, ", ") + ")"
		if len(ti.Returns) > 0 {
			rs := make([]string, len(ti.Returns))
			for i, r := range ti.Returns {
				rs[i] = c.bindTypeName(r)
			}
			out += " return " + strings.Join(rs, ", ")
		}
		return out
	}
	if base := c.cr.GenericBase(ti); base != nil && len(ti.Params) > 0 {
		args := make([]string, len(ti.Params))
		for i, a := range ti.Params {
			// a bounded argument is named as itself, not as its counterpart
			// (finding #1237)
			if IsBounded(a) {
				args[i] = c.boundedTypeName(a)
			} else {
				args[i] = c.bindTypeName(a)
			}
		}
		name := ti.GenericName
		if name == "" {
			name = c.typeName(base)
		}
		return name + "(" + strings.Join(args, ", ") + ")"
	}
	name := c.typeName(ti)
	if ti != nil && name == kindDisplayName(ti) {
		// An imported type has no symbol in this unit's CheckResult; its
		// name is the imported type symbol bound to the same node.
		for cur := c.scope; cur != nil; cur = cur.Parent {
			for _, imp := range cur.Imports {
				for n, syms := range imp.Symbols {
					for _, s := range syms {
						if s != nil && s.Kind == SymType && s.Type == ti {
							return n
						}
					}
				}
			}
		}
	}
	return name
}

// callParamTypes pairs each argument of call with the declared type of
// the parameter it binds to in cand (named arguments by name, positional
// by index). A nil entry means the parameter is unknown.
func callParamTypes(call *parse.CallExpr, cand *Symbol) []*TypeInfo {
	params, ok := declParams(cand.Decl)
	if !ok || cand.Type == nil || cand.Type.Kind != TkFunc {
		return nil
	}
	out := make([]*TypeInfo, len(call.Args))
	for i, a := range call.Args {
		j := i
		if a.Name.Name != "" {
			j = -1
			for k := range params {
				if params[k].Name.Name == a.Name.Name {
					j = k
					break
				}
			}
		}
		if j >= 0 && j < len(cand.Type.Params) {
			out[i] = cand.Type.Params[j]
		}
	}
	return out
}

// firstArgMismatch returns the index of the first argument of call whose
// type cannot bind to cand's parameter, or -1 when every argument fits.
func (c *checker) firstArgMismatch(call *parse.CallExpr, cand *Symbol) (int, *TypeInfo) {
	params := callParamTypes(call, cand)
	argTys := make([]*TypeInfo, len(params))
	for i, pt := range params {
		a := call.Args[i].Value
		argTys[i] = c.callArgType(call, i, cand, pt)
		if argTys[i] != c.cr.TypeOf[a] {
			// A Query source that is not a List binds as the List of its
			// elements (querySourceView).
			if !c.bindCompatible(&parse.IdentExpr{}, argTys[i], pt) {
				return i, pt
			}
			continue
		}
		if !c.bindCompatible(a, c.cr.TypeOf[a], pt) {
			return i, pt
		}
	}
	// A generic callee: every argument binds the placeholders the same
	// way. The arguments bind them in order (the first binding wins);
	// an instance or function-typed parameter must then accept its
	// argument with the bound types (`either(a: Parser(T), b:
	// Parser(T))`, `map(p: Parser(T), f: function(T) return R)`,
	// finding #527).
	subst := map[string]*TypeInfo{}
	for i, pt := range params {
		unifyTypeParams(pt, argTys[i], subst)
	}
	if len(subst) == 0 {
		return -1, nil
	}
	for i, pt := range params {
		if pt == nil || !mentionsTypeParam(pt) && pt.Kind != TkFunc {
			continue
		}
		at := argTys[i]
		if at == nil || at.Kind == TkBad {
			continue
		}
		want := c.substituteInstance(pt, subst)
		switch {
		case pt.Kind == TkTypeParam && want.Kind != TkTypeParam && want.Kind != TkBad:
			// A parameter typed by the placeholder itself takes a value of
			// the bound type (finding #1160: `first_or(xs, is_big)` bound
			// the predicate to `first_or(s: List(T), default: T)`).
			if !c.bindCompatible(call.Args[i].Value, at, want) {
				return i, want
			}
		case want.Kind == TkFunc && at.Kind == TkFunc:
			if fw := c.substFunc(want, subst); !c.funcSignatureMatch(fw, at) {
				return i, fw
			}
		case isNominalAggregate(want.Kind) && want.Kind == at.Kind:
			if !c.instancesMatch(at, want) {
				return i, want
			}
		}
	}
	return -1, nil
}

// substFunc is the function type ft with the placeholders of subst
// replaced in its parameter and result types.
func (c *checker) substFunc(ft *TypeInfo, subst map[string]*TypeInfo) *TypeInfo {
	cp := *ft
	cp.Params = make([]*TypeInfo, len(ft.Params))
	for i, p := range ft.Params {
		cp.Params[i] = c.substituteInstance(p, subst)
	}
	cp.Returns = make([]*TypeInfo, len(ft.Returns))
	for i, r := range ft.Returns {
		cp.Returns[i] = c.substituteInstance(r, subst)
	}
	return &cp
}

// funcSignatureMatch reports whether a function value of type got may
// stand for the function type want as far as parameter and result types
// go (effects are R-11-FNTYPE-2's).
func (c *checker) funcSignatureMatch(want, got *TypeInfo) bool {
	if len(want.Params) != len(got.Params) || len(want.Returns) != len(got.Returns) {
		return false
	}
	for i := range want.Params {
		if !c.typeArgMatch(want.Params[i], got.Params[i]) {
			return false
		}
	}
	for i := range want.Returns {
		if !c.typeArgMatch(want.Returns[i], got.Returns[i]) {
			return false
		}
	}
	return true
}

// filterArgCompatible narrows overload candidates to those every argument
// of call can bind to. When none fits, it reports E_TYPE — at the
// offending argument for a single candidate — and returns nil.
func (c *checker) filterArgCompatible(call *parse.CallExpr, name string, cands []*Symbol) []*Symbol {
	var ok []*Symbol
	for _, cand := range cands {
		if i, _ := c.firstArgMismatch(call, cand); i < 0 {
			ok = append(ok, cand)
		}
	}
	if len(ok) > 0 || len(cands) == 0 {
		return ok
	}
	if len(cands) == 1 {
		i, pt := c.firstArgMismatch(call, cands[0])
		a := call.Args[i]
		pname := fmt.Sprintf("%d", i+1)
		if params, ok := declParams(cands[0].Decl); ok {
			if a.Name.Name != "" {
				pname = a.Name.Name
			} else if i < len(params) {
				pname = params[i].Name.Name
			}
		}
		if pd := c.pipelineDisplay(a.Value); pd != "" {
			c.errorf(parse.NodeSpan(a.Value), "E_TYPE",
				"argument %s of %q expects %s, got %s; a collection's element type is invariant: convert the elements explicitly (R-02-VAR-1)",
				pname, name, c.bindTypeName(pt), pd)
			return nil
		}
		if c.checkUnitBinding(a.Value, pt) {
			return nil // R-02-UNIT-8: the units differ, which says more
		}
		c.errorf(parse.NodeSpan(a.Value), "E_TYPE",
			"argument %s of %q expects %s, got %s; there is no implicit conversion (R-02-CONV-1)",
			pname, name, c.bindTypeName(pt), c.bindTypeName(c.cr.TypeOf[a.Value]))
		return nil
	}
	c.errorf(parse.NodeSpan(call), "E_TYPE",
		"no overload of %q accepts these argument types; there is no implicit conversion (R-02-CONV-1)",
		name)
	return nil
}

// structuredBinds decides a binding bindFamily cannot name on one side
// (finding #631; R-02-CONV-1, R-02-VAR-1). A value binds only to its own
// type; the implicit forms are enumerated here and everything else is
// rejected:
//
//   - a type parameter, a contract or an unresolved type on either side
//     (the generic and contract rules judge those);
//   - a union of existing types on either side (injection R-05-INJECT-1
//     and narrowing are checkUnionInjection's and the `?` walk's);
//   - NONE, and a `&` the checker types as String by default;
//   - two values of one kind whose nominal identity the earlier checks
//     already compared (instances, collections, classes, functions),
//     except two groups with different declared names (Point is not Pair);
//   - a String and a List of code points (R-02-SUBSET-3);
//   - a callback (the built-in channel kind) where a channel end of its
//     element type is expected (callbackBindsAsEnd);
//   - the library's own `class List(T)` / Set / Map, which
//     declare the built-in collections' operations, meeting the
//     built-in collection (libraryCollectionView).
func (c *checker) structuredBinds(e parse.Expr, from, to *TypeInfo, ff, tf string) bool {
	for _, t := range []*TypeInfo{from, to} {
		switch t.Kind {
		case TkTypeParam, TkContract, TkBad, TkPackage, TkUnit, TkRef:
			return true
		case TkUnion:
			if t.IsMemberUnion() || len(t.Cases) == 0 {
				return true
			}
		}
	}
	if from.Kind == TkChannel && c.channelEnd(to) != "" {
		return c.callbackBindsAsEnd(from, to)
	}
	from, to = c.libraryCollectionView(from), c.libraryCollectionView(to)
	if isNoneRef(e) {
		return true
	}
	if _, concat := e.(*parse.ConcatExpr); concat {
		return true
	}
	// A String is the List of its code points: a List of CodePoint (or
	// of a CodePoint subset) is a String (R-02-SUBSET-3), and a String
	// binds where a List(CodePoint) or a generic List(T) is expected.
	if from.Kind == TkSequence && IsText(to) {
		el := seqElementType(from)
		return el == nil || el.Kind == TkChar || el.Kind == TkTypeParam || el.Kind == TkEnum && el.EnumGlyphs != nil
	}
	if IsText(from) && to.Kind == TkSequence {
		el := seqElementType(to)
		return el == nil || el.Kind == TkChar && !el.CharSubset || el.Kind == TkTypeParam
	}
	if from.Kind == to.Kind {
		if from.Kind == TkGroup {
			// Two groups bind only when they are one declaration (a
			// generic instance's is its base's): a KeyValue(K, V) entry
			// is not a user's group (FX11 survey, finding #1215).
			na, nb := c.recordDeclName(from), c.recordDeclName(to)
			if na != "" && nb != "" && na != nb {
				return false
			}
		}
		return true
	}
	return false
}

// recordDeclName is the name of the declaration of the group t — its
// generic base's for an instance — or "" when it has none. An imported
// declaration is named by the import that binds it (bindTypeName).
func (c *checker) recordDeclName(t *TypeInfo) string {
	d := t
	if !isPlainRecord(t) {
		d = c.cr.GenericBase(t)
		if d == nil {
			return ""
		}
	}
	if n := c.bindTypeName(d); n != "" && n != kindDisplayName(d) {
		return n
	}
	return ""
}

// callbackBindsAsEnd decides a callback value bound where a channel end
// is expected. A pull callback is the end brava sends to (R-16-CB-17), a
// `Sender(T)` of its declared result type; a push callback with one
// parameter is the end brava receives from (§16.4.1), a `Receiver(T)` of
// that parameter's type. A push callback with several parameters
// delivers them all by destructuring (R-16-CB-2) and a request-response
// callback is answered with `respond` (R-16-CB-6): each keeps its own
// callback type. A built-in channel that is not a callback binds as
// either end of its element type.
func (c *checker) callbackBindsAsEnd(from, to *TypeInfo) bool {
	end := c.channelEnd(to)
	if cb := from.Callback; cb != nil {
		switch cb.Kind {
		case parse.CallbackPull:
			if end != "Sender" {
				return false
			}
		case parse.CallbackPush:
			if end != "Receiver" || len(from.CallbackParams) != 1 {
				return false
			}
		default:
			return false
		}
	}
	if len(to.Params) != 1 || from.Elem == nil {
		return true
	}
	want := to.Params[0]
	if want == nil || from.Elem.Kind == TkBad || want.Kind == TkTypeParam || want.Kind == TkBad {
		return true
	}
	return DisplayName(c.cr, from.Elem) == DisplayName(c.cr, want)
}

// libraryCollectionView returns the built-in kind a library generic
// class stands for: inside the standard library, `class List(T)`,
// `class Set(T)` and `class Map(K, V)` declare the operations of the
// built-in List, Set and Map, so their
// parameters accept those values. Any other type is returned unchanged.
func (c *checker) libraryCollectionView(ti *TypeInfo) *TypeInfo {
	return LibraryCollectionView(ti)
}

// LibraryCollectionView is libraryCollectionView for the lowerer: a
// value typed by the standard library's own `class List(T)` (inside
// package Collections) is lowered as the built-in List (finding #822).
func LibraryCollectionView(ti *TypeInfo) *TypeInfo {
	if ti == nil || ti.Kind != TkClass || isPlainRecord(ti) {
		return ti
	}
	k := TkBad
	switch ti.GenericName {
	case "List":
		k = TkSequence
	case "Set":
		k = TkSet
	case "Map":
		k = TkCollection
	default:
		return ti
	}
	v := &TypeInfo{Kind: k}
	if len(ti.Params) > 0 {
		v.Elem = ti.Params[0]
	}
	return v
}

// unwrapRef is t without one `@`.
func unwrapRef(t *TypeInfo) *TypeInfo {
	if t != nil && t.Kind == TkRef && t.Elem != nil {
		return t.Elem
	}
	return t
}

// slotName names the slot type to in a diagnostic, a bounded collection
// by its bounded name.
func (c *checker) slotName(to *TypeInfo) string {
	if t := unwrapRef(to); IsBounded(t) {
		return c.boundedTypeName(t)
	}
	return c.bindTypeName(to)
}
