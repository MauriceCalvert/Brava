package check

import (
	"fmt"
	"unicode"

	"bravac/nfc"
	"bravac/parse"
	"bravac/scan"
)

// Finding #431: the §2.5 enumeration rules.
//
//   - R-02-ENUM-5: `<` `>` `<=` `>=` exist only on an enumeration
//     declared `Comparable` (E_CONTRACT_MISSING); a Set element or Map
//     key enumeration must be Comparable too (isBuiltinContractFor).
//   - R-02-GLYPH-1 / R-02-CODE-1: a glyph is one printable code point in
//     NFC, unique in its type; a code-enumeration number is a Unicode
//     scalar value (E_GLYPH).
//   - R-02-EXCEPT-1 / -3: `except` removes a non-empty set of members
//     from a run or a subset, inside the declared set, and never applies
//     to an integer range (E_EXCEPT).
//   - R-02-CODE-3: `m'code` on a code-enumeration member, `T'code(n)` on
//     a code enumeration or CodePoint; a static n that is no member is
//     E_GLYPH_NOT_MEMBER.

// resolveGlyphSubset resolves `type Digit is "0".."9" [except ...]`, a
// range whose bounds are one-glyph literals, to a glyph subset of
// CodePoint (R-02-SUBSET-1). Returns nil for any other range.
func resolveGlyphSubset(t *parse.RangeType) *TypeInfo {
	lo, ok1 := parse.SubsetBound(t.Low)
	hi, ok2 := parse.SubsetBound(t.High)
	if !ok1 || !ok2 {
		return nil
	}
	ti := &TypeInfo{Kind: TkChar, CharSubset: true, Low: lo, High: hi, Parent: typeChar}
	for n := range exceptNumbers(t.Except) {
		ti.CharHoles = append(ti.CharHoles, n)
	}
	sortInt64(ti.CharHoles)
	return ti
}

func sortInt64(xs []int64) {
	for i := 1; i < len(xs); i++ {
		for j := i; j > 0 && xs[j] < xs[j-1]; j-- {
			xs[j], xs[j-1] = xs[j-1], xs[j]
		}
	}
}

// exceptNumbers is the set of numbers (code points for glyph operands)
// an except list names.
func exceptNumbers(ops []parse.Expr) map[int64]bool {
	out := map[int64]bool{}
	for _, op := range ops {
		if r, ok := op.(*parse.RangeExpr); ok {
			lo, ok1 := glyphOrInt(r.Low)
			hi, ok2 := glyphOrInt(r.High)
			if ok1 && ok2 && hi-lo < 1<<21 {
				for n := lo; n <= hi; n++ {
					out[n] = true
				}
			}
			continue
		}
		if n, ok := glyphOrInt(op); ok {
			out[n] = true
		}
	}
	return out
}

func glyphOrInt(e parse.Expr) (int64, bool) {
	if r, ok := parse.SingleGlyph(e); ok {
		return int64(r), true
	}
	if n, ok := parse.CodeMemberBound(e); ok {
		return n, true
	}
	return parse.StaticInt(e)
}

// isGlyphCodePoint reports whether r may be a glyph: printable, neither
// whitespace (the space included) nor a format or control character.
func isGlyphCodePoint(r rune) bool {
	if unicode.IsSpace(r) || unicode.Is(unicode.Cf, r) || unicode.IsControl(r) {
		return false
	}
	return unicode.IsGraphic(r)
}

// ruleEnumDecl validates an enumeration's written entries.
func (c *checker) ruleEnumDecl(d *parse.TypeDecl) {
	et, ok := d.Body.(*parse.EnumType)
	if !ok {
		return
	}
	seen := map[string]bool{}
	glyph := func(e parse.Expr) {
		s, ok := parse.GlyphText(e)
		if !ok {
			c.errorf(parse.NodeSpan(e), "E_GLYPH", "a glyph is written as a one-glyph literal, \"A\" (R-02-GLYPH-1)")
			return
		}
		rs := []rune(s)
		switch {
		case len(rs) != 1:
			c.errorf(parse.NodeSpan(e), "E_GLYPH",
				"glyph %q is %d code points: a glyph is exactly one printable code point (R-02-GLYPH-1)", s, len(rs))
			return
		case !isGlyphCodePoint(rs[0]):
			c.errorf(parse.NodeSpan(e), "E_GLYPH",
				"U+%04X is not printable (whitespace, format or control): name it as a member of CodePoint (Tab, Space) or reach it by 'code (R-02-GLYPH-1)", rs[0])
			return
		case !nfc.IsNFC(s):
			c.errorf(parse.NodeSpan(e), "E_GLYPH", "glyph %q is not in NFC (R-02-GLYPH-1)", s)
			return
		}
		if seen[s] {
			c.errorf(parse.NodeSpan(e), "E_GLYPH", "glyph %q is used twice in %s: glyphs are unique within their type (R-02-GLYPH-1)", s, d.Name.Name)
		}
		seen[s] = true
	}
	scalar := func(e parse.Expr) (int64, bool) {
		n, ok := parse.StaticInt(e)
		if !ok {
			c.errorf(parse.NodeSpan(e), "E_GLYPH", "a code enumeration entry is a number, a run lo..hi or `Name as n` (R-02-CODE-1)")
			return 0, false
		}
		if n < 0 || n > 0x10_FFFF || (n >= 0xD800 && n <= 0xDFFF) {
			c.errorf(parse.NodeSpan(e), "E_GLYPH",
				"%#x is not a Unicode scalar value (0..0x10_FFFF, surrogates excluded) (R-02-CODE-1)", n)
			return n, false
		}
		return n, true
	}
	members := map[int64]bool{}
	for _, n := range et.Codes {
		members[n] = true
	}
	for _, e := range et.Entries {
		if len(e.Except) > 0 {
			if _, isRun := e.Value.(*parse.RangeExpr); !isRun || e.Name.Name != "" {
				c.errorf(e.Span, "E_EXCEPT", "`except` removes members from a run or a subset, not from a single entry (R-02-EXCEPT-1)")
			}
		}
		switch {
		case et.Code && e.Name.Name != "":
			if e.Value == nil {
				c.errorf(e.Span, "E_GLYPH", "a named member of a code enumeration is `Name as n` (R-02-CODE-1)")
				continue
			}
			if n, ok := scalar(e.Value); ok && !members[n] {
				c.errorf(parse.NodeSpan(e.Value), "E_GLYPH",
					"`%s as %#x`: %#x is not a member of the declared set (R-02-CODE-1)", e.Name.Name, n, n)
			}
		case et.Code:
			if r, ok := e.Value.(*parse.RangeExpr); ok {
				lo, ok1 := scalar(r.Low)
				hi, ok2 := scalar(r.High)
				if ok1 && ok2 {
					c.checkExcept(e.Except, lo, hi, e.Span)
				}
				continue
			}
			scalar(e.Value)
		case e.Value != nil:
			if r, ok := e.Value.(*parse.RangeExpr); ok {
				lo, ok1 := parse.SingleGlyph(r.Low)
				hi, ok2 := parse.SingleGlyph(r.High)
				if !ok1 || !ok2 || hi < lo {
					c.errorf(e.Span, "E_GLYPH", "a glyph run is \"a\"..\"z\": two one-glyph literals in code-point order (R-02-GLYPH-3)")
					continue
				}
				ex := exceptNumbers(e.Except)
				c.checkExcept(e.Except, int64(lo), int64(hi), e.Span)
				for cp := lo; cp <= hi; cp++ {
					if ex[int64(cp)] {
						continue
					}
					if !isGlyphCodePoint(cp) {
						c.errorf(e.Span, "E_GLYPH", "run includes U+%04X, which is not printable (R-02-GLYPH-3)", cp)
						break
					}
					s := string(cp)
					if seen[s] {
						c.errorf(e.Span, "E_GLYPH", "glyph %q is used twice in %s (R-02-GLYPH-1)", s, d.Name.Name)
					}
					seen[s] = true
				}
				continue
			}
			glyph(e.Value)
		}
	}
}

// checkExcept enforces R-02-EXCEPT-1 for an except list over lo..hi.
func (c *checker) checkExcept(ops []parse.Expr, lo, hi int64, span parse.Span) {
	if ops == nil {
		return
	}
	ex := exceptNumbers(ops)
	if len(ex) == 0 {
		c.errorf(span, "E_EXCEPT", "the excluded set of `except` is empty (R-02-EXCEPT-1)")
		return
	}
	for n := range ex {
		if n < lo || n > hi {
			c.errorf(span, "E_EXCEPT", "`except` names %#x, which is outside the declared set (R-02-EXCEPT-1)", n)
			return
		}
	}
	if len(ex) == int(hi-lo+1) {
		c.errorf(span, "E_EXCEPT", "`except` removes every member of the run (R-02-EXCEPT-1)")
	}
}

// ruleSubsetCodeBounds enforces R-02-SUBSET-4: a `CodePoint'code(n)` bound
// of a subset of CodePoint names a member, so n is a Unicode scalar value
// (E_GLYPH_NOT_MEMBER for a surrogate or a number past 0x10_FFFF).
func (c *checker) ruleSubsetCodeBounds(d *parse.TypeDecl) {
	rt, ok := d.Body.(*parse.RangeType)
	if !ok {
		return
	}
	for _, b := range []parse.Expr{rt.Low, rt.High} {
		if n, isCode := parse.CodeMemberBound(b); isCode && !codeIsMember(typeChar, n) {
			c.errorf(parse.NodeSpan(b), "E_GLYPH_NOT_MEMBER",
				"CodePoint'code(%#x): %#x is not a member of CodePoint (R-02-SUBSET-4, R-02-CODE-3)", n, n)
		}
	}
}

// ruleRangeExcept enforces R-02-EXCEPT-1/-3 on `type X is lo..hi except`
// and `type X is Base lo..hi except`.
func (c *checker) ruleRangeExcept(n parse.Node) {
	var except []parse.Expr
	var span parse.Span
	var low, high parse.Expr
	var ti *TypeInfo
	switch d := n.(type) {
	case *parse.TypeDecl:
		rt, ok := d.Body.(*parse.RangeType)
		if !ok || rt.Except == nil {
			return
		}
		except, span, low, high = rt.Except, rt.ExceptSpan, rt.Low, rt.High
		if sym := c.cr.Symbols[d]; sym != nil {
			ti = sym.Type
		}
	case *parse.SubtypeDecl:
		if d.Except == nil {
			return
		}
		except, span, low, high = d.Except, d.ExceptSpan, d.Low, d.High
		if sym := c.cr.Symbols[d]; sym != nil {
			ti = sym.Type
		}
	default:
		return
	}
	if ti == nil || (ti.Kind != TkEnum && !ti.CharSubset) {
		c.errorf(span, "E_EXCEPT",
			"`except` applies to enumerations and their subsets only, never to an integer range, where x + 1 could land in a hole (R-02-EXCEPT-3)")
		return
	}
	if ti.CharSubset {
		c.checkExcept(except, ti.Low, ti.High, span)
		return
	}
	// An enumeration subset: the excluded members, by name, lie inside
	// the window.
	if len(except) == 0 {
		c.errorf(span, "E_EXCEPT", "the excluded set of `except` is empty (R-02-EXCEPT-1)")
		return
	}
	_ = low
	_ = high
	for _, e := range except {
		ord, ok := c.exceptMemberOrdinal(e, ti)
		if !ok {
			continue // diagnosed
		}
		if ord < ti.Low || ord > ti.High {
			c.errorf(parse.NodeSpan(e), "E_EXCEPT", "`except`: %s is not a member of the subset (R-02-EXCEPT-1)",
				exceptOperandText(e, ti, ord))
			continue
		}
		ti.CharHoles = append(ti.CharHoles, ord)
	}
}

// exceptMemberOrdinal maps one operand of an enumeration subset's
// `except` to the 0-based ordinal of the parent member it names. An
// operand is a member of the parent enumeration (R-02-EXCEPT-1): a name
// (`Wednesday`, `Day.Wednesday`), a one-glyph literal of a glyph or code
// enumeration (`"B"`, `Base("B")`), or the static `T'code(n)` of a code
// enumeration (R-02-CODE-3, E_GLYPH_NOT_MEMBER when n numbers no member).
// Anything else — a bare number, a run-time expression — is no member and
// is rejected with E_EXCEPT; such operands used to be skipped silently,
// leaving the member in the subset.
func (c *checker) exceptMemberOrdinal(e parse.Expr, ti *TypeInfo) (int64, bool) {
	byName := func(name string) (int64, bool) {
		for i, n := range ti.EnumNames {
			if n == name {
				return int64(i), true
			}
		}
		return 0, false
	}
	byGlyph := func(g rune) (int64, bool) {
		s := string(g)
		for i, eg := range ti.EnumGlyphs {
			if eg == s {
				return int64(i), true
			}
		}
		if ord, ok := byName(`"` + s + `"`); ok {
			return ord, true
		}
		for i, code := range ti.EnumCodes {
			if code == int64(g) {
				return int64(i), true
			}
		}
		return 0, false
	}
	notMember := func(what string) (int64, bool) {
		c.errorf(parse.NodeSpan(e), "E_EXCEPT", "`except`: %s is not a member of the subset's enumeration (R-02-EXCEPT-1)", what)
		return 0, false
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		if ord, ok := byName(x.Name.Name); ok {
			return ord, true
		}
		return notMember(x.Name.Name)
	case *parse.MemberExpr:
		if ord, ok := byName(x.Member.Name); ok {
			return ord, true
		}
		return notMember(x.Member.Name)
	case *parse.StringLiteral:
		if g, ok := parse.SingleGlyph(x); ok {
			if ord, ok := byGlyph(g); ok {
				return ord, true
			}
			return notMember(fmt.Sprintf("%q", string(g)))
		}
	case *parse.CallExpr:
		if a := CodeAttrCall(x); a != nil {
			if len(ti.EnumCodes) == 0 {
				return notMember("a 'code member of an enumeration that is not a code enumeration")
			}
			n, ok := parse.StaticInt(x.Args[0].Value)
			if !ok || len(x.Args) != 1 {
				return notMember("a run-time T'code(n)")
			}
			for i, code := range ti.EnumCodes {
				if code == n {
					return int64(i), true
				}
			}
			c.errorf(x.Span, "E_GLYPH_NOT_MEMBER", "'code(%#x): %#x is not a member of the enumeration (R-02-CODE-3)", n, n)
			return 0, false
		}
		if len(x.Args) == 1 {
			if s, ok := x.Args[0].Value.(*parse.StringLiteral); ok {
				if g, ok := parse.SingleGlyph(s); ok {
					if ord, ok := byGlyph(g); ok {
						return ord, true
					}
					return notMember(fmt.Sprintf("%q", string(g)))
				}
			}
		}
	case *parse.IntLiteral:
		return notMember("the number " + x.Text + " (write the member, or T'code(n) on a code enumeration)")
	}
	return notMember("this operand")
}

// exceptOperandText names an except operand's member for a diagnostic.
func exceptOperandText(e parse.Expr, ti *TypeInfo, ord int64) string {
	if int(ord) < len(ti.EnumNames) {
		return ti.EnumNames[ord]
	}
	return "the operand"
}

// ruleEnumOrder enforces R-02-ENUM-5 on an ordering comparison.
func (c *checker) ruleEnumOrder(bin *parse.BinaryExpr) {
	if bin == nil {
		return
	}
	switch bin.Op {
	case scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
	default:
		return
	}
	for _, side := range []parse.Expr{bin.Left, bin.Right} {
		t := c.cr.TypeOf[side]
		if t != nil && t.Kind == TkBoolean {
			c.errorf(bin.Span, "E_CONTRACT_MISSING",
				"Boolean is Equatable but not Comparable: there is no order between TRUE and FALSE (R-06-BUILTIN-2)")
			return
		}
		if t != nil && t.Kind == TkEnum && t.EnumCyclic {
			c.errorf(bin.Span, "E_MODULAR_ORDER",
				"`%s` orders the members of %s, a cyclic enumeration, which has no order: Monday is not less than Sunday, the week starts where it is cut. \"is b after a?\" is `nearest(a, to = b) > 0`; \"is d between a and b?\" is `within(d, a, to = b)` (R-02-CYCLIC-1)",
				opText(bin.Op), DisplayName(c.cr, t))
			return
		}
		if t != nil && t.Kind == TkEnum && !t.EnumComparable {
			c.errorf(bin.Span, "E_CONTRACT_MISSING",
				"the ordering operators exist only on an enumeration declared Comparable; %s is not (write `type %s is Comparable (...)`) (R-02-ENUM-5)",
				DisplayName(c.cr, t), DisplayName(c.cr, t))
			return
		}
	}
}

// CodeAttrCall returns the AttrExpr of a `T'code(n)` call, or nil.
func CodeAttrCall(x *parse.CallExpr) *parse.AttrExpr {
	a, ok := x.Func.(*parse.AttrExpr)
	if !ok || a.Attr.Name != "code" {
		return nil
	}
	return a
}

// checkCodeCall types `T'code(n)` (R-02-CODE-3): T is a code enumeration
// or CodePoint; a static n has type T and must be a member
// (E_GLYPH_NOT_MEMBER); a run-time n returns @T.
func (c *checker) checkCodeCall(x *parse.CallExpr, a *parse.AttrExpr) *TypeInfo {
	id, _ := a.X.(*parse.IdentExpr)
	var sym *Symbol
	if id != nil {
		sym = c.cr.Refs[id]
	}
	if sym == nil || sym.Kind != SymType || sym.Type == nil ||
		!(sym.Type.EnumCodes != nil || (sym.Type.Kind == TkChar && !sym.Type.CharSubset)) {
		c.errorf(a.Span, "E_ATTR", "'code is defined only on a code enumeration and its members (R-02-ATTR-4, R-02-CODE-3)")
		return BadType
	}
	if len(x.Args) != 1 || x.Args[0].Name.Name != "" {
		c.errorf(x.Span, "E_ATTR", "T'code(n) takes one positional argument, the member's number (R-02-CODE-3)")
		return BadType
	}
	t := sym.Type
	if n, ok := parse.StaticInt(x.Args[0].Value); ok {
		if !codeIsMember(t, n) {
			c.errorf(x.Span, "E_GLYPH_NOT_MEMBER", "%s'code(%#x): %#x is not a member of %s (R-02-CODE-3)",
				id.Name.Name, n, n, id.Name.Name)
		}
		return t
	}
	if t.Kind != TkChar {
		c.errorf(x.Span, "E_ATTR", "%s'code(n) with a run-time n (an @%s) is implemented for CodePoint only", id.Name.Name, id.Name.Name)
		return BadType
	}
	return &TypeInfo{Kind: TkRef, Elem: t}
}

// codeIsMember reports whether n is the number of a member of t.
func codeIsMember(t *TypeInfo, n int64) bool {
	if t.Kind == TkChar {
		return n >= 0 && n <= 0x10_FFFF && !(n >= 0xD800 && n <= 0xDFFF)
	}
	for _, m := range t.EnumCodes {
		if m == n {
			return true
		}
	}
	return false
}

// CodeOrdinal returns the 0-based ordinal of member n of code
// enumeration t, or -1.
func CodeOrdinal(t *TypeInfo, n int64) int {
	for i, m := range t.EnumCodes {
		if m == n {
			return i
		}
	}
	return -1
}

// ruleCodeAttr enforces R-02-ATTR-4 / R-02-CODE-3 on `m'code`: only a
// member literal of a code enumeration.
func (c *checker) ruleCodeAttr(e *parse.AttrExpr) {
	if e == nil || e.Attr.Name != "code" {
		return
	}
	id, ok := e.X.(*parse.IdentExpr)
	if ok {
		if sym := c.cr.Refs[id]; sym != nil && sym.Type != nil {
			if sym.Kind == SymType {
				return // T'code(n): checkCodeCall
			}
			if sym.Kind == SymConstant && sym.Type.EnumCodes != nil {
				return
			}
		}
	}
	c.errorf(e.Span, "E_ATTR", "'code is defined on a member literal of a code enumeration (m'code) and as T'code(n) on a code enumeration type (R-02-ATTR-4, R-02-CODE-3)")
}

// isEnumVariantSym reports whether s is an enumeration literal.
func isEnumVariantSym(s *Symbol) bool {
	if s == nil || s.Kind != SymConstant {
		return false
	}
	td, ok := s.Decl.(*parse.TypeDecl)
	if !ok {
		return false
	}
	_, ok = td.Body.(*parse.EnumType)
	return ok
}

// enumLiteralCandidates returns the distinct enumeration literals named
// name visible from the current scope (one per declaring enumeration).
func (c *checker) enumLiteralCandidates(name string) []*Symbol {
	var out []*Symbol
	seen := map[parse.Node]bool{}
	for _, s := range c.scope.LookupAll(name) {
		if isEnumVariantSym(s) && !seen[s.Decl] {
			seen[s.Decl] = true
			out = append(out, s)
		}
	}
	return out
}

// resolveCaseLiteral binds a bare `when` literal to the enumeration of
// the case scrutinee (R-02-ENUM-6): the one context that resolves a
// literal two enumerations declare.
func (c *checker) resolveCaseLiteral(v parse.Expr, subj *TypeInfo) {
	id, ok := v.(*parse.IdentExpr)
	if !ok || subj == nil || subj.Kind != TkEnum {
		return
	}
	cands := c.enumLiteralCandidates(id.Name.Name)
	if len(cands) < 2 {
		return
	}
	for _, s := range cands {
		if s.Type == subj || sameEnumFamily(s.Type, subj) {
			c.cr.Refs[id] = s
			if c.caseResolved == nil {
				c.caseResolved = map[*parse.IdentExpr]bool{}
			}
			c.caseResolved[id] = true
			return
		}
	}
}

// markCaseLiteral records a bare `when` name as resolved by the case
// scrutinee (R-05-DISPATCH-3, R-02-ENUM-6): the one context that resolves
// a name that a user type and CodePoint both declare.
func (c *checker) markCaseLiteral(v parse.Expr) {
	id, ok := v.(*parse.IdentExpr)
	if !ok {
		return
	}
	if c.caseResolved == nil {
		c.caseResolved = map[*parse.IdentExpr]bool{}
	}
	c.caseResolved[id] = true
}

// ruleCodePointNameAmbiguous enforces R-05-BARE-1/-2 and R-02-ENUM-6
// against Core's CodePoint (R-02-CODE-2): its named members (Nul, Tab,
// LineFeed, CarriageReturn, Space, Replacement) are visible everywhere,
// so a user enumeration literal or union variant of the same name is a
// second visible type declaring it. A bare use outside a `when` choice
// is E_NAME_AMBIGUOUS whatever the expected type; the user declaration
// does not win. Qualify it (`Spacing.Tab`, `CodePoint.Tab`).
func (c *checker) ruleCodePointNameAmbiguous(id *parse.IdentExpr) {
	if c.caseResolved[id] {
		return
	}
	if _, ok := codePointMembers[id.Name.Name]; !ok {
		return
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymConstant {
		return
	}
	td, ok := sym.Decl.(*parse.TypeDecl)
	if !ok {
		return
	}
	switch b := td.Body.(type) {
	case *parse.EnumType:
	case *parse.UnionTypeBody:
		if !b.VariantList {
			return
		}
	default:
		return
	}
	c.errorf(id.Span, "E_NAME_AMBIGUOUS",
		"bare name %s is declared by %s and by Core's CodePoint: qualify it (%s.%s or CodePoint.%s) (R-05-BARE-1, R-02-ENUM-6)",
		id.Name.Name, td.Name.Name, td.Name.Name, id.Name.Name, id.Name.Name)
}

// ruleCoreVariantAmbiguous enforces R-05-BARE-2 against Core's
// `Result(T, E)` (R-12-PRELUDE-2): its variants `Ok` and `Err` are
// visible everywhere, so a union or enumeration of the program's (or of a
// used package) declaring a variant or literal of either name is a second visible type declaring
// it. A bare use outside a `when` choice is E_NAME_AMBIGUOUS whatever the
// expected type (finding #1263); qualify it (`Outcome.Ok`, `Result.Ok`).
func (c *checker) ruleCoreVariantAmbiguous(id *parse.IdentExpr) {
	if c.caseResolved[id] || (id.Name.Name != "Ok" && id.Name.Name != "Err") {
		return
	}
	sym := c.cr.Refs[id]
	if sym == nil {
		return
	}
	td, ok := sym.Decl.(*parse.TypeDecl)
	if !ok {
		return
	}
	switch b := td.Body.(type) {
	case *parse.EnumType:
	case *parse.UnionTypeBody:
		if !b.VariantList {
			return
		}
	default:
		return
	}
	c.errorf(id.Span, "E_NAME_AMBIGUOUS",
		"bare variant name %s is declared by %s and by Core's Result: qualify it (%s.%s or Result.%s) (R-05-BARE-2)",
		id.Name.Name, td.Name.Name, td.Name.Name, id.Name.Name, id.Name.Name)
}

// ruleEnumLiteralAmbiguous enforces R-02-ENUM-6: a bare literal declared
// by two visible enumerations, not resolved by a case scrutinee, is
// E_NAME_AMBIGUOUS. No expected type resolves it.
func (c *checker) ruleEnumLiteralAmbiguous(id *parse.IdentExpr) {
	sym := c.cr.Refs[id]
	if !isEnumVariantSym(sym) || c.caseResolved[id] {
		return
	}
	cands := c.enumLiteralCandidates(id.Name.Name)
	if len(cands) < 2 {
		return
	}
	names := ""
	for i, s := range cands {
		if i > 0 {
			names += " or "
		}
		names += s.Decl.(*parse.TypeDecl).Name.Name + "." + id.Name.Name
	}
	c.errorf(id.Span, "E_NAME_AMBIGUOUS",
		"bare literal %s is declared by more than one visible enumeration (%s): qualify it (R-02-ENUM-6)",
		id.Name.Name, names)
}

// glyphLiteralAmbiguous enforces R-02-GLYPH-5: a one-glyph literal
// argument whose position admits more than one type among the
// surviving overloads — String and CodePoint, or two glyph types — is
// E_NAME_AMBIGUOUS; the spelling of a literal never selects a type.
// Qualify it: CodePoint("a"), Base("A").
func (c *checker) glyphLiteralAmbiguous(call *parse.CallExpr, name string, cands []*Symbol) bool {
	if len(cands) < 2 {
		return false
	}
	for i, a := range call.Args {
		if GlyphLiteralCode(a.Value) < 0 {
			continue
		}
		kinds := map[string]bool{}
		for _, cand := range cands {
			pts := callParamTypes(call, cand)
			if i >= len(pts) || pts[i] == nil {
				continue
			}
			pt := pts[i]
			if pt.Kind == TkRef {
				pt = pt.Elem
			}
			switch {
			case pt == nil:
			case IsText(pt):
				kinds["String"] = true
			case pt.Kind == TkChar:
				kinds["CodePoint"] = true
			case pt.Kind == TkEnum && pt.EnumGlyphs != nil:
				kinds[DisplayName(c.cr, pt)] = true
			}
		}
		if len(kinds) > 1 {
			c.errorf(parse.NodeSpan(a.Value), "E_NAME_AMBIGUOUS",
				"call to %q is ambiguous: the literal %s fits more than one overload's type; qualify it, e.g. CodePoint(%s) (R-02-GLYPH-5)",
				name, a.Value.(*parse.StringLiteral).Text, a.Value.(*parse.StringLiteral).Text)
			return true
		}
	}
	return false
}
