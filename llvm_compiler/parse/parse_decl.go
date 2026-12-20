package parse

import (
	"strings"

	"bravac/scan"
)

// parseTopLevel covers extra declaration kinds added in Step 4. The
// dispatcher in parser.go calls into here for groups, classes, contracts,
// gateways, packages, and functions. Each parser is independent so any
// declaration can appear at any nesting level (top level, inside package,
// inside class).

// parseUseDecl parses:
//
//	use Math
//	use Math.Trig
//	use Io, Tensor, Gpu, Gpu.Tensor
//
// The comma-separated form is shorthand for one `use` per name
// (R-12-USE-2): the first path is returned and each further path rides
// in extra until expandUseLists (run once the file is parsed) splices
// them in as sibling UseDecls.
func (p *Parser) parseUseDecl() *UseDecl {
	start := p.expect(scan.KW_USE).Span
	path := p.parseQualIdent()
	end := path[len(path)-1].Span
	var extra []*UseDecl
	for p.eat(scan.COMMA) {
		more := p.parseQualIdent()
		if len(more) == 0 {
			break
		}
		mend := more[len(more)-1].Span
		extra = append(extra, &UseDecl{Span: spanJoin(more[0].Span, mend), Path: more})
		end = mend
	}
	p.expect(scan.TERM)
	return &UseDecl{Span: spanJoin(start, end), Path: path, extra: extra}
}

// parseTypeDecl parses:
//
//	type Cost is 0..999_999                                # bare range (2026-05)
//	type PageIndex is Index 1..999                        # bare subtype (2026-05)
//	type Money is delta 0.01 -1e15..1e15                   # Ada-style fixed-point (2026-05 M0)
//	type Pi is digits 15 -1e10..1e10                       # IEEE-float (2026-05 M0)
//	type Color is (Red, Green, Blue)
//	type Result is | Ok(value: Integer) | Err(message: String)
//	type Index is Integer            # rejected: E_TYPE_ALIAS (R-05-SYNTAX-1)
//	type Cell is
//	    MatchCell(...)
//	    | Origin
//	end Cell
//
// The 2026-05 spec sweep replaced the `range` and `subtype` keywords
// with the bare forms; the corpus uses both. The legacy `range`
// keyword continues to parse during the staged migration. The
// decimal/i128-representation M0 (2026-05) shifted the surface to
// Ada style: `delta D a..b` is the fixed-point form (was `digits N
// a..b`); `digits N a..b` is the IEEE-float form (was `approximate
// digits N a..b`).
//
// A union type body may be terminated by an explicit `end Name`. Other
// type bodies usually end at the next TERM.
func (p *Parser) parseTypeDecl() Decl {
	start := p.expect(scan.KW_TYPE).Span
	name := p.parseIdent()
	p.expect(scan.KW_IS)
	// `type Name is group ... end Name` — unified syntax for groups.
	// `type Name is class ... end Name` — unified syntax for classes.
	if p.peek().Kind == scan.KW_GROUP {
		return p.parseGroupBodyAfterTypeIs(start, name)
	}
	if p.peek().Kind == scan.KW_CLASS {
		return p.parseClassBodyAfterTypeIs(start, name)
	}
	if p.startsBareRange() {
		return p.parseBareRangeTypeDecl(start, name)
	}
	if p.startsBareSubtype() {
		return p.parseBareSubtypeDecl(start, name)
	}
	body := p.parseTypeBody()
	end := NodeSpan(body)
	// `type X is A`, naming one existing type, is not a declaration
	// form (R-05-SYNTAX-1, R-02-SUBTYPE-3): write `A` itself, or a
	// range subtype `type X is A lo..hi` for a new nominal type.
	// Parameterised bodies (`List(Byte)`) remain named declarations of
	// a parameterised type (R-02-NO_ANON-1).
	if nt, ok := body.(*NamedType); ok && len(nt.Name) > 0 {
		full := make([]string, len(nt.Name))
		for i, id := range nt.Name {
			full[i] = id.Name
		}
		a := strings.Join(full, ".")
		p.errorf(nt.Span, "E_TYPE_ALIAS",
			"`type %s is %s` names one existing type: use `%s` itself (a new integer type is a range subtype, `type %s is %s lo..hi`) (R-05-SYNTAX-1, R-02-SUBTYPE-3)",
			name.Name, a, a, name.Name, a)
	}
	// The block form `type X is V1 | V2(...) end X` does not exist
	// (R-05-INLINE-1): new variants go in a variant list `( ... )`, and
	// `A | B` ends with its last member. Report a stray `end X` closer
	// and consume it so the rest of the file still parses.
	if _, isUnion := body.(*UnionTypeBody); isUnion {
		save := p.pos
		p.skipTerms()
		if p.peek().Kind == scan.KW_END && p.peek2().Kind == scan.IDENT &&
			p.peek2().Text == name.Name {
			endTok := p.advance()
			p.errorf(endTok.Span, "E_TYPE",
				"a union declaration has no `end %s`: list new variants in parentheses, `type %s is (V1, V2(field: T))` (R-05-INLINE-1), or combine existing types with `|` (R-05-SYNTAX-1)",
				name.Name, name.Name)
			end = p.parseMatchingNameOrSkip(name).Span
		} else {
			p.pos = save
		}
	}
	measure := p.parseMeasureOpt()
	if measure != nil {
		end = measure.Span
	}
	p.eat(scan.TERM)
	return &TypeDecl{Span: spanJoin(start, end), Name: name, Body: body, Measure: measure}
}

// startsBareRange reports whether the token cursor is at the start of
// a bare-form range type body (`LOW..HIGH`, no `range` keyword). The
// 2026-05 spec sweep made this the canonical form.
func (p *Parser) startsBareRange() bool {
	switch p.peek().Kind {
	case scan.INT, scan.REAL, scan.MINUS:
		return true
	case scan.STRING:
		// `"0".."9"`: a glyph subset of CodePoint (R-02-SUBSET-1).
		return p.peek2().Kind == scan.DOTDOT
	case scan.IDENT:
		// `MAX..LIMIT` — a named constant on the low side. Only
		// commit when `..` actually follows; otherwise we let the
		// alias path consume the IDENT.
		if isInitialUpper(p.peek().Text) && p.peek2().Kind == scan.DOTDOT {
			return true
		}
		// `CodePoint'code(0)..CodePoint'code(127)`: a subset bounded by
		// members reached by 'code (R-02-SUBSET-1, R-02-CODE-3).
		if isInitialUpper(p.peek().Text) && p.peek2().Kind == scan.TICK &&
			p.peekAt(2).Kind == scan.IDENT && p.peekAt(2).Text == "code" &&
			p.peekAt(3).Kind == scan.LPAREN && p.peekAt(4).Kind == scan.INT &&
			p.peekAt(5).Kind == scan.RPAREN && p.peekAt(6).Kind == scan.DOTDOT {
			return true
		}
		// `Base("A").."G"`: a subset of a glyph enumeration, one bound
		// qualified (R-02-SUBSET-1, R-02-CONV-9).
		if isInitialUpper(p.peek().Text) && p.peek2().Kind == scan.LPAREN &&
			p.peekAt(2).Kind == scan.STRING && p.peekAt(3).Kind == scan.RPAREN &&
			p.peekAt(4).Kind == scan.DOTDOT {
			return true
		}
	}
	return false
}

// startsBareSubtype reports whether the cursor is at the start of a
// bare-form subtype-narrowing body (`Base LOW..HIGH`, no `subtype` and
// no `range` keyword). The base must be a Type_id (Initial_capital);
// the bound must follow without an intervening TERM (a TERM after the
// base ends the alias declaration).
func (p *Parser) startsBareSubtype() bool {
	t := p.peek()
	if t.Kind != scan.IDENT || !isInitialUpper(t.Text) {
		return false
	}
	switch p.peek2().Kind {
	case scan.INT, scan.REAL, scan.MINUS:
		return true
	case scan.IDENT:
		// `Base CONST..` — base followed by a named constant
		// followed by `..`. Confirm the `..` by peeking three.
		return isInitialUpper(p.peek2().Text) && p.peek3().Kind == scan.DOTDOT
	}
	return false
}

// parseGroupBodyAfterTypeIs handles the unified `type Name is group
// ... end Name` syntax. The body is the same as `group Name is ...
// end Name`; we synthesise a GroupDecl with the outer Name and
// caller-anchored start span.
func (p *Parser) parseGroupBodyAfterTypeIs(start Span, name Ident) *GroupDecl {
	p.expect(scan.KW_GROUP)
	derives := p.parseContractListOpt()
	fields, invariants := p.parseGroupMembers()
	p.skipTerms()
	p.expect(scan.KW_END)
	endSpan := p.parseMatchingNameOrSkip(name).Span
	p.eat(scan.TERM)
	return &GroupDecl{
		Span:       spanJoin(start, endSpan),
		Name:       name,
		Fields:     fields,
		Derives:    derives,
		Invariants: invariants,
	}
}

// parseClassBodyAfterTypeIs handles `type Name is class ... end
// Name`. The body is the same as `class Name is ... end Name`; we
// synthesise a ClassDecl with the outer Name and caller-anchored
// start span.
func (p *Parser) parseClassBodyAfterTypeIs(start Span, name Ident) *ClassDecl {
	p.expect(scan.KW_CLASS)
	contracts := p.parseContractListOpt()
	var impls []TypeExpr
	if contracts != nil {
		for _, item := range contracts.Contracts {
			impls = append(impls, item.Contract)
		}
	}
	private, public := p.parseClassBody()
	p.expect(scan.KW_END)
	endSpan := p.parseMatchingNameOrSkip(name).Span
	p.eat(scan.TERM)
	cd := &ClassDecl{
		Span:    spanJoin(start, endSpan),
		Name:    name,
		Impls:   impls,
		Private: private,
		Public:  public,
	}
	p.desugarConstructors(cd)
	return cd
}

// parseBareRangeTypeDecl builds a *TypeDecl whose body is a RangeType,
// for `type X is LOW..HIGH`.
func (p *Parser) parseBareRangeTypeDecl(start Span, name Ident) *TypeDecl {
	expr := p.parseExpr()
	var rt *RangeType
	if r, ok := expr.(*RangeExpr); ok {
		rt = &RangeType{Span: NodeSpan(r), Low: r.Low, High: r.High}
	} else {
		p.errorf(NodeSpan(expr), "E1202", "expected '..' in range type")
		rt = &RangeType{Span: NodeSpan(expr), Low: expr, High: expr}
	}
	// `except` (R-02-EXCEPT-1): legal on a subset, E_EXCEPT on an
	// integer range (R-02-EXCEPT-3) — the checker decides.
	if t := p.peek(); t.Kind == scan.IDENT && t.Text == "except" {
		rt.ExceptSpan = p.advance().Span
		rt.Except = p.parseExceptOperands()
	}
	end := NodeSpan(rt)
	measure := p.parseMeasureOpt() // R-02-UNIT-4, R-02-SCALE-2
	if measure != nil {
		end = measure.Span
	}
	p.eat(scan.TERM)
	return &TypeDecl{Span: spanJoin(start, end), Name: name, Body: rt, Measure: measure}
}

// parseBareSubtypeDecl builds a *SubtypeDecl for `type X is Base LOW..HIGH`.
func (p *Parser) parseBareSubtypeDecl(start Span, name Ident) *SubtypeDecl {
	baseTok := p.advance()
	parent := TypeExpr(&NamedType{
		Span: baseTok.Span,
		Name: []Ident{{Name: baseTok.Text, Span: baseTok.Span}},
	})
	expr := p.parseExpr()
	var low, high Expr
	if r, ok := expr.(*RangeExpr); ok {
		low, high = r.Low, r.High
	} else {
		low = expr
	}
	var except []Expr
	var exceptSpan Span
	if t := p.peek(); t.Kind == scan.IDENT && t.Text == "except" {
		exceptSpan = p.advance().Span
		except = p.parseExceptOperands()
	}
	measure := p.parseMeasureOpt() // rejected by the checker (R-02-UNIT-4)
	p.eat(scan.TERM)
	end := NodeSpan(parent)
	if high != nil {
		end = NodeSpan(high)
	} else if low != nil {
		end = NodeSpan(low)
	}
	if measure != nil {
		end = measure.Span
	}
	return &SubtypeDecl{
		Span:       spanJoin(start, end),
		Name:       name,
		Parent:     parent,
		Low:        low,
		High:       high,
		Except:     except,
		ExceptSpan: exceptSpan,
		Measure:    measure,
	}
}

// isInitialUpper reports whether name's first letter is uppercase
// ASCII. Names with no letters (digits + underscores only) return
// false — those aren't type-or-constant identifiers.
func isInitialUpper(name string) bool {
	for i := 0; i < len(name); i++ {
		c := name[i]
		if c >= 'A' && c <= 'Z' {
			return true
		}
		if c >= 'a' && c <= 'z' {
			return false
		}
	}
	return false
}

// parseTypeBody parses the right-hand side of `type X is …`. The variant
// is decided by the leading token(s).
//
// A union body may begin with an explicit `|` (the spec form) or with an
// implicit first member (used in many examples: `M1(...)\n| M2(...)`).
// We detect the implicit form by peeking past the first member's optional
// parenthesised field list and any following TERMs to see whether a `|`
// follows.
func (p *Parser) parseTypeBody() TypeExpr {
	switch p.peek().Kind {
	case scan.KW_DELTA:
		return p.parseDeltaBody()
	case scan.LPAREN:
		if p.variantListHasData() {
			return p.parseVariantListBody()
		}
		return p.parseEnumBodyFull(false, false)
	case scan.PIPE:
		return p.parseUnionBody()
	case scan.IDENT:
		// `Comparable (...)`, `Comparable code (...)`, `code (...)`:
		// R-02-ENUM-5, R-02-CODE-1 (finding #431).
		// `Cyclic (...)` stands in the place of `Comparable`
		// (R-02-CYCLIC-1, #2635).
		if cmp, cyc, code, n := p.enumModifiers(); n > 0 {
			first := p.peek()
			for i := 0; i < n; i++ {
				p.advance()
			}
			if cmp && cyc {
				p.errorf(first.Span, "E_CONTRACT_CONFLICT",
					"an enumeration is ordered (`Comparable`) or circular (`Cyclic`), not both (R-02-CYCLIC-1)")
			}
			et := p.parseEnumBodyFull(cmp, code)
			et.Cyclic = cyc
			return et
		}
		switch p.peek().Text {
		case "digits":
			return p.parseFloatBody()
		case "range":
			return p.parseRangeBody()
		}
		if p.looksLikeImplicitUnion() {
			return p.parseUnionBodyImplicitFirst()
		}
	}
	// Fall through: a parameterised type (`List(Byte)`), or a bare type
	// name, which parseTypeDecl rejects (E_TYPE_ALIAS).
	return p.parseTypeExpr()
}

// enumModifiers reads the modifier words that precede the `(` of an
// enumeration body, `Comparable`, `Cyclic` and `code` in any order: the
// number n of tokens they take (0 where the cursor is not at such a
// list, so the body is parsed as before) and which of them were written.
func (p *Parser) enumModifiers() (comparable, cyclic, code bool, n int) {
	for {
		t := p.peekAt(n)
		if t.Kind != scan.IDENT {
			break
		}
		switch t.Text {
		case "Comparable":
			comparable = true
		case "Cyclic":
			cyclic = true
		case "code":
			code = true
		default:
			return false, false, false, 0
		}
		n++
	}
	if n == 0 || p.peekAt(n).Kind != scan.LPAREN {
		return false, false, false, 0
	}
	return
}

// looksLikeImplicitUnion peeks past the leading member — a possibly
// qualified type name (`Pkg.Type`) with an optional parenthesised
// argument or field list — and any following TERMs to determine whether
// a `|` follows. If so, the construct is a union of existing types
// (R-05-SYNTAX-1) whose first member lacks a leading `|`.
func (p *Parser) looksLikeImplicitUnion() bool {
	pos := p.pos
	if p.tokens[pos].Kind != scan.IDENT {
		return false
	}
	pos++
	for pos+1 < len(p.tokens) && p.tokens[pos].Kind == scan.DOT &&
		p.tokens[pos+1].Kind == scan.IDENT {
		pos += 2
	}
	// Skip an optional parenthesised section: (...)
	if pos < len(p.tokens) && p.tokens[pos].Kind == scan.LPAREN {
		depth := 1
		pos++
		for pos < len(p.tokens) && depth > 0 {
			switch p.tokens[pos].Kind {
			case scan.LPAREN:
				depth++
			case scan.RPAREN:
				depth--
			case scan.EOF:
				return false
			}
			pos++
		}
	}
	// Skip TERMs.
	for pos < len(p.tokens) && p.tokens[pos].Kind == scan.TERM {
		pos++
	}
	return pos < len(p.tokens) && p.tokens[pos].Kind == scan.PIPE
}

// parseUnionBodyImplicitFirst parses a union of existing types whose
// first member lacks a leading `|`. The first member is parsed
// directly, then the loop in parseUnionBody handles subsequent
// `|`-prefixed members.
func (p *Parser) parseUnionBodyImplicitFirst() *UnionTypeBody {
	startSpan := p.peek().Span
	first := p.parseUnionMember()
	rest := p.parseUnionBody()
	members := append([]UnionMember{first}, rest.Members...)
	end := startSpan
	if len(members) > 0 {
		end = members[len(members)-1].Span
	}
	return &UnionTypeBody{Span: spanJoin(startSpan, end), Members: members}
}

// parseUnionMember parses one member of a `|` union: the name of an
// existing type (R-05-SYNTAX-1), possibly qualified or parameterised
// (`Result(Score, String)`). A member written as a new variant with a
// field list, `Name(field: T, ...)`, mixes the two declaration forms
// (R-05-INLINE-6): it is reported, and its fields are kept so the rest
// of the declaration still parses.
func (p *Parser) parseUnionMember() UnionMember {
	if p.peek().Kind == scan.IDENT && p.peek2().Kind == scan.LPAREN &&
		p.pos+3 < len(p.tokens) &&
		(p.tokens[p.pos+2].Kind == scan.IDENT || isKeywordIdentish(p.tokens[p.pos+2].Kind)) &&
		p.tokens[p.pos+3].Kind == scan.COLON {
		mem := p.parseVariant()
		p.errorf(mem.Span, "E_TYPE",
			"`%s(...)` declares a new variant, but every member of a `|` union names an existing type; declare the variants in a list of their own, `type T is (%s(...), ...)`, and combine that type (R-05-INLINE-6)",
			mem.Name.Name, mem.Name.Name)
		return mem
	}
	te := p.parseTypeExpr()
	mem := UnionMember{Span: NodeSpan(te), Type: te}
	switch t := te.(type) {
	case *NamedType:
		if len(t.Name) > 0 {
			mem.Name = t.Name[len(t.Name)-1]
		}
	case *ParamType:
		if nt, ok := t.Base.(*NamedType); ok && len(nt.Name) > 0 {
			mem.Name = nt.Name[len(nt.Name)-1]
		}
	}
	return mem
}

// parseVariant parses one variant of a variant list: `Name [ ( field,
// field, ... ) ]` (R-05-INLINE-1). Variant names are name positions, so
// keywords-as-idents are permitted.
func (p *Parser) parseVariant() UnionMember {
	name := p.parseFlexIdent()
	mem := UnionMember{Span: name.Span, Name: name}
	if p.eat(scan.LPAREN) {
		p.skipTerms()
		if p.peek().Kind != scan.RPAREN {
			for {
				p.skipTerms()
				field := p.parseFieldDef()
				mem.Fields = append(mem.Fields, field)
				p.skipTerms()
				if !p.eat(scan.COMMA) {
					break
				}
			}
		}
		p.skipTerms()
		end := p.expect(scan.RPAREN).Span
		mem.Span = spanJoin(name.Span, end)
	}
	return mem
}

// parseRangeBody parses `range LOW .. HIGH`. The Pratt parser eats `..`
// as part of an expression, so `parseExpr` returns a RangeExpr that we
// then decompose. (We do not write the loose-form fallback because the
// Pratt parser is exhaustive here.)
func (p *Parser) parseRangeBody() *RangeType {
	start := p.advance().Span // consume "range"
	expr := p.parseExpr()
	if r, ok := expr.(*RangeExpr); ok {
		return &RangeType{Span: spanJoin(start, NodeSpan(r)), Low: r.Low, High: r.High}
	}
	p.errorf(NodeSpan(expr), "E1202", "expected '..' in range type")
	return &RangeType{Span: spanJoin(start, NodeSpan(expr)), Low: expr, High: expr}
}

// parseDeltaBody parses the post-2026-05 fixed-point surface
// `delta D [LOW..HIGH]`. The constant D is the type's smallest
// representable difference: it must be a real literal of the form
// `10^-K` for a non-negative integer K (the spec's power-of-10
// restriction — arbitrary-D Ada-style fixed-point is parked as a
// v2.7+ extension). The range clause is optional at parse, mirroring
// the legacy `digits N` form; M5 will tighten range narrowing on
// arithmetic results.
//
// Semantically, `delta D` produces an ExactType (TypeInfo.Exact = true)
// with the digits count = K. The AST node name is preserved across the
// M0 surface rename to keep the resolver / lowerer arms stable.
func (p *Parser) parseDeltaBody() *ExactType {
	start := p.advance().Span // consume KW_DELTA
	digits := p.parseDeltaConstant()
	end := NodeSpan(digits)
	low, high := p.parseOptionalRange(&end)
	return &ExactType{Span: spanJoin(start, end), Digits: digits, Low: low, High: high}
}

// parseFloatBody parses the post-2026-05 IEEE-float surface
// `digits N LOW..HIGH` (with the legacy `range` keyword between
// N and LOW optionally tolerated by parseOptionalRange). The range
// clause is mandatory per R-02-FLOAT-RANGE: a bare `digits N` is a
// compile error because every float type must declare a finite
// domain (±∞ is not a valid stored value).
//
// Semantically, `digits N` produces an ApproxType (TypeInfo.Approximate
// = true). The AST node name is preserved across the M0 surface rename
// to keep the resolver / lowerer arms stable.
func (p *Parser) parseFloatBody() *ApproxType {
	start := p.advance().Span // consume "digits"
	digits := p.parseDigitsCount()
	end := NodeSpan(digits)
	low, high := p.parseOptionalRange(&end)
	// `digits N scale S` on a modular scale states no range: the scale
	// supplies it (R-02-MOD-2); the checker rejects the form on any other.
	if t := p.peek(); low == nil && high == nil && t.Kind == scan.IDENT && t.Text == "scale" && p.peek2().Kind == scan.IDENT {
		return &ApproxType{Span: spanJoin(start, end), Digits: digits}
	}
	if low == nil || high == nil {
		p.errorf(spanJoin(start, end), "E_FLOAT_NO_RANGE",
			"float type requires a range clause (LOW..HIGH); bare `digits N` is not permitted (R-02-FLOAT-RANGE)")
	}
	return &ApproxType{Span: spanJoin(start, end), Digits: digits, Low: low, High: high}
}

// parseDigitsCount consumes the count after `digits`. It must be a
// single integer literal; consuming more (via parseExpr) would glue
// the count into the following bare range.
func (p *Parser) parseDigitsCount() Expr {
	tok := p.expect(scan.INT)
	return &IntLiteral{Span: tok.Span, Text: tok.Text}
}

// parseDeltaConstant consumes the D constant after `delta`. D must be
// a real literal of the form `10^-K` for a non-negative integer K —
// i.e. `1.0`, `0.1`, `0.01`, `0.001`, … or the scientific equivalents
// (`1e0`, `1e-1`, `1.0e-2`, …). The K so derived becomes the type's
// digits-of-precision count. Returns an IntLiteral carrying the K
// value so downstream passes can treat delta types and the legacy
// `digits N` exact-decimal types uniformly via ExactType.Digits.
//
// Anything else is rejected at parse time with
// E_DELTA_NOT_POWER_OF_10. Arbitrary-D Ada-style fixed-point (e.g.
// `delta 0.05`, `delta 1/3`) is parked as a v2.7+ extension; this
// restriction keeps the i128-scaled implementation simple.
func (p *Parser) parseDeltaConstant() Expr {
	tok := p.expect(scan.REAL)
	k, ok := deltaExponent(tok.Text)
	if !ok {
		p.errorf(tok.Span, "E_DELTA_NOT_POWER_OF_10",
			"`delta` requires a power-of-10 constant of the form 10^-K (e.g. 1.0, 0.1, 0.01, 1e-7); got %q", tok.Text)
	}
	// Produce a synthetic IntLiteral carrying K so that ExactType.Digits
	// continues to be an integer-literal-shaped AST node, the same shape
	// the legacy `digits N` form produced. K=0 corresponds to delta 1.0
	// (no fractional digits).
	return &IntLiteral{Span: tok.Span, Text: itoa(k)}
}

// deltaExponent inspects a REAL literal's source spelling and returns
// the non-negative integer K such that the literal equals 10^-K, or
// (0, false) if the literal is not a clean power of ten. The text is
// the raw scanner slice (digits, underscores, '.', optional 'e[+-]N'
// exponent). Underscore separators are stripped; the mantissa must
// reduce to exactly the digit 1 with K leading or trailing zeros,
// after applying the exponent.
//
// Accepted spellings: `1.0` (K=0), `0.1` (K=1), `0.01` (K=2),
// `0.000_1` (K=4), `1e-7` (K=7), `1.0e-15` (K=15), `10.0` is rejected
// (K=-1 — outside the non-negative-K restriction). Spec rule
// R-02-DELTA-POWER-OF-10.
func deltaExponent(text string) (int, bool) {
	// Strip underscores.
	cleaned := make([]byte, 0, len(text))
	for i := 0; i < len(text); i++ {
		if text[i] != '_' {
			cleaned = append(cleaned, text[i])
		}
	}
	s := string(cleaned)

	// Split mantissa / exponent.
	mant := s
	expVal := 0
	for i := 0; i < len(s); i++ {
		if s[i] == 'e' || s[i] == 'E' {
			mant = s[:i]
			rest := s[i+1:]
			sign := 1
			if len(rest) > 0 && (rest[0] == '+' || rest[0] == '-') {
				if rest[0] == '-' {
					sign = -1
				}
				rest = rest[1:]
			}
			if len(rest) == 0 {
				return 0, false
			}
			n := 0
			for j := 0; j < len(rest); j++ {
				if rest[j] < '0' || rest[j] > '9' {
					return 0, false
				}
				n = n*10 + int(rest[j]-'0')
			}
			expVal = sign * n
			break
		}
	}

	// Locate the decimal point in the mantissa. The REAL token must
	// always carry one when there is no exponent (per scanNumber); when
	// an exponent IS present the scanner allows exponent-only reals
	// like `1e-7`, with no point — treat that as point at end.
	point := -1
	for i := 0; i < len(mant); i++ {
		if mant[i] == '.' {
			point = i
			break
		}
	}
	var intPart, fracPart string
	if point < 0 {
		intPart = mant
		fracPart = ""
	} else {
		intPart = mant[:point]
		fracPart = mant[point+1:]
	}

	// Mantissa must be a power-of-10 form: all digits zero except a
	// single '1'. Compute the offset (in fractional-digit units from
	// the decimal point) of that '1' — positive when in fracPart,
	// negative when in intPart.
	oneOffset := 0
	found := false
	for i := 0; i < len(intPart); i++ {
		c := intPart[i]
		if c < '0' || c > '9' {
			return 0, false
		}
		if c == '1' {
			if found {
				return 0, false
			}
			found = true
			oneOffset = -(len(intPart) - 1 - i)
		} else if c != '0' {
			return 0, false
		}
	}
	for i := 0; i < len(fracPart); i++ {
		c := fracPart[i]
		if c < '0' || c > '9' {
			return 0, false
		}
		if c == '1' {
			if found {
				return 0, false
			}
			found = true
			oneOffset = i + 1
		} else if c != '0' {
			return 0, false
		}
	}
	if !found {
		return 0, false
	}

	// Final K: the '1' sits 10^-(oneOffset - expVal) of a unit. We want
	// K non-negative, i.e. the value 1.0 / 10^K.
	k := oneOffset - expVal
	if k < 0 {
		return 0, false
	}
	return k, true
}

// itoa formats a small non-negative int as decimal. Used by
// parseDeltaConstant to synthesise the K value carried as IntLiteral
// text; standalone helper to keep the parser package free of an
// `import strconv` for this one trivial call.
func itoa(n int) string {
	if n == 0 {
		return "0"
	}
	var buf [20]byte
	i := len(buf)
	for n > 0 {
		i--
		buf[i] = byte('0' + n%10)
		n /= 10
	}
	return string(buf[i:])
}

// parseOptionalRange parses an optional range clause and updates *end
// with the span of the consumed range. Accepts both the legacy
// `range LOW..HIGH` form and the bare `LOW..HIGH` form. Returns nil
// bounds if no range is present.
func (p *Parser) parseOptionalRange(end *Span) (low, high Expr) {
	hasRangeKw := p.peek().Kind == scan.IDENT && p.peek().Text == "range"
	if !hasRangeKw && !p.startsBareRange() {
		return nil, nil
	}
	if hasRangeKw {
		p.advance()
	}
	expr := p.parseExpr()
	if r, ok := expr.(*RangeExpr); ok {
		*end = NodeSpan(r)
		return r.Low, r.High
	}
	p.errorf(NodeSpan(expr), "E1202", "expected '..' in range clause")
	*end = NodeSpan(expr)
	return expr, expr
}

// parseVariantListBody parses a variant list `(V1, V2(field: T, ...),
// ...)` (R-05-INLINE-1). A list in which no variant carries data is an
// enumeration — a discrete union (§2.5) — and returns an EnumType;
// otherwise it returns a UnionTypeBody with VariantList set. Callers
// route a list without data to parseEnumBodyFull (glyphs, runs,
// `except`); this parser handles the data-carrying form. Variants
// are name positions, so keywords-as-idents are permitted (e.g.
// `(move_to, attack, stop, spawn)`). The list may span lines.
func (p *Parser) parseVariantListBody() TypeExpr {
	start := p.expect(scan.LPAREN).Span
	var members []UnionMember
	hasData := false
	p.skipTerms()
	if p.peek().Kind != scan.RPAREN {
		for {
			p.skipTerms()
			m := p.parseVariant()
			if m.Fields != nil {
				hasData = true
			}
			members = append(members, m)
			p.skipTerms()
			if !p.eat(scan.COMMA) {
				break
			}
		}
	}
	p.skipTerms()
	end := p.expect(scan.RPAREN).Span
	span := spanJoin(start, end)
	if !hasData {
		names := make([]Ident, len(members))
		for i, m := range members {
			names[i] = m.Name
		}
		return &EnumType{Span: span, Variants: names}
	}
	return &UnionTypeBody{Span: span, Members: members, VariantList: true}
}

// variantListHasData reports whether the parenthesised list at the
// cursor has a variant carrying data — `Name(` at the list's own depth.
func (p *Parser) variantListHasData() bool {
	depth := 0
	for pos := p.pos; pos < len(p.tokens); pos++ {
		switch p.tokens[pos].Kind {
		case scan.LPAREN:
			if depth == 1 && pos > 0 && (p.tokens[pos-1].Kind == scan.IDENT ||
				isKeywordIdentish(p.tokens[pos-1].Kind)) {
				return true
			}
			depth++
		case scan.RPAREN:
			depth--
			if depth == 0 {
				return false
			}
		case scan.EOF:
			return false
		}
	}
	return false
}

// parseUnionBody parses a union type body whose first member is
// preceded by `|`. Each member is `| Name [(field, ...)]`. The body may
// begin on a continuation line so we tolerate (but do not consume past)
// leading TERMs.
func (p *Parser) parseUnionBody() *UnionTypeBody {
	startSpan := p.peek().Span
	var members []UnionMember
	for {
		save := p.pos
		for p.tokens[p.pos].Kind == scan.TERM {
			p.pos++
		}
		if p.tokens[p.pos].Kind != scan.PIPE {
			p.pos = save
			break
		}
		p.advance() // consume PIPE
		p.skipTerms()
		members = append(members, p.parseUnionMember())
	}
	end := startSpan
	if len(members) > 0 {
		end = members[len(members)-1].Span
	}
	return &UnionTypeBody{Span: spanJoin(startSpan, end), Members: members}
}

// parseFieldDef parses `name: Type` (used in union members and group fields).
func (p *Parser) parseFieldDef() FieldDef {
	name := p.parseIdent()
	p.expect(scan.COLON)
	typ := p.parseTypeExpr()
	span := spanJoin(name.Span, NodeSpan(typ))
	return FieldDef{Span: span, Name: name, Typ: typ}
}

// parseSubtypeDecl parses:
//
//	subtype Small is Integer range 0..100
//	subtype Even  is Integer        (no narrowing)
func (p *Parser) parseSubtypeDecl() *SubtypeDecl {
	start := p.expect(scan.KW_SUBTYPE).Span
	name := p.parseIdent()
	p.expect(scan.KW_IS)
	parent := p.parseTypeExpr()
	end := NodeSpan(parent)
	low, high := p.parseOptionalRange(&end)
	measure := p.parseMeasureOpt() // rejected by the checker (R-02-UNIT-4)
	if measure != nil {
		end = measure.Span
	}
	p.expect(scan.TERM)
	return &SubtypeDecl{Span: spanJoin(start, end), Name: name, Parent: parent, Low: low, High: high, Measure: measure}
}

// parseConstDecl parses a top-level constant binding: `NAME : Type [= expr]`.
// The init clause is optional: a signature-only constant declares the
// existence and type of a constant whose value is provided elsewhere
// (analogous to `is external` for functions).
func (p *Parser) parseConstDecl() *ConstDecl {
	name := p.parseIdent()
	var typ TypeExpr
	var init Expr
	end := name.Span
	if p.eat(scan.COLON) {
		typ = p.parseTypeExpr()
		end = NodeSpan(typ)
		if p.eat(scan.EQ) {
			init = p.parseExpr()
			end = NodeSpan(init)
		}
	} else {
		// Named number (finding #232): `NAME = <static numeric expr>` with
		// no type mark — a typeless universal numeric constant (Ada's named
		// number). Typ stays nil; the checker classifies the initialiser as
		// universal_integer / universal_real and resolves it to a concrete
		// type at each use site. An initialiser is mandatory in this form.
		p.expect(scan.EQ)
		init = p.parseExpr()
		end = NodeSpan(init)
	}
	p.expect(scan.TERM)
	return &ConstDecl{Span: spanJoin(name.Span, end), Name: name, Typ: typ, Init: init}
}

// parseTypeParamList parses an optional `(P1: Constraint, P2: Constraint, ...)`.
// Returns a nil slice when no opening paren is present.
func (p *Parser) parseTypeParamList() []TypeParam {
	if !p.eat(scan.LPAREN) {
		return nil
	}
	var ps []TypeParam
	if p.peek().Kind != scan.RPAREN {
		for {
			name := p.parseIdent()
			tp := TypeParam{Name: name}
			if p.eat(scan.COLON) {
				tp.Constraint = p.parseTypeExpr()
				tp.Unit = p.parseTypeParamUnitOpt() // R-11-TYPEPARAM-5
			}
			ps = append(ps, tp)
			if !p.eat(scan.COMMA) {
				break
			}
		}
	}
	p.expect(scan.RPAREN)
	return ps
}

// parseGroupDecl parses:
//
//	group Name[(params)] is [Contract [, Contract]]
//	    field1: Type [= default]
//	    field2: Type
//	end Name
//
// The optional contract list appears immediately after `is`, before the
// first field declaration. An Initial_capital identifier in this position
// starts the list; a lowercase identifier begins the first field.
func (p *Parser) parseGroupDecl() *GroupDecl {
	start := p.expect(scan.KW_GROUP).Span
	name := p.parseIdent()
	params := p.parseTypeParamList()
	p.expect(scan.KW_IS)
	derives := p.parseContractListOpt()
	fields, invariants := p.parseGroupMembers()
	p.skipTerms()
	p.expect(scan.KW_END)
	endSpan := p.parseMatchingNameOrSkip(name).Span
	p.eat(scan.TERM)
	return &GroupDecl{
		Span: spanJoin(start, endSpan),
		Name: name, Params: params, Fields: fields, Derives: derives,
		Invariants: invariants,
	}
}

// parseGroupMembers parses the body of a group: its field definitions, then its
// `invariant <expr>` clauses (R-04-INV-1). `invariant` is contextual
// (R-01-CONTEXTUAL-1): a line that starts with it and continues with anything but `:` is a
// clause, so a field may still be named `invariant`. A field after a clause is rejected.
func (p *Parser) parseGroupMembers() ([]FieldDef, []Expr) {
	var fields []FieldDef
	var invariants []Expr
	for {
		p.skipTerms()
		k := p.peek().Kind
		if k == scan.KW_END || k == scan.EOF {
			break
		}
		if k != scan.IDENT && !isKeywordIdentish(k) {
			break
		}
		if t := p.peek(); k == scan.IDENT && t.Text == "invariant" && p.peek2().Kind != scan.COLON &&
			p.peek2().Kind != scan.TERM && p.peek2().Kind != scan.EOF {
			p.advance()
			invariants = append(invariants, p.parseExpr())
			p.expect(scan.TERM)
			continue
		}
		startPos := p.pos
		if len(invariants) > 0 {
			p.errorf(p.peek().Span, "E_GROUP_INVARIANT",
				"a field is declared after an invariant clause: the invariant clauses of a group follow its fields (R-04-INV-1)")
		}
		fields = append(fields, p.parseFieldDefStmt())
		if p.pos == startPos {
			p.advance()
		}
	}
	return fields, invariants
}

// parseFieldDefStmt parses one field definition followed by a TERM. It is
// the line-statement form of parseFieldDef used inside group bodies.
// Field names may be keywords-as-idents (`from`, `to`, etc.).
func (p *Parser) parseFieldDefStmt() FieldDef {
	name := p.parseFlexIdent()
	p.expect(scan.COLON)
	typ := p.parseTypeExpr()
	var def Expr
	end := NodeSpan(typ)
	if p.eat(scan.EQ) {
		def = p.parseExpr()
		end = NodeSpan(def)
	}
	p.expect(scan.TERM)
	return FieldDef{
		Span: spanJoin(name.Span, end),
		Name: name, Typ: typ, Default: def,
	}
}

// parseContractListOpt parses an optional contract list appearing after `is`
// on a group or class declaration: `C1 [, C2 [(field, field)]]*`.
//
// The list begins only if the next token is an Initial_capital identifier.
// A lowercase identifier, `private`, `public`, or `end` means no contract
// list.
//
// The contract reference is a simple (possibly qualified) name, not a full
// type expression: this lets `Comparable(x, y)` parse as a Comparable
// contract with field selectors `x` and `y`, rather than a parameterised
// type with two type arguments.
func (p *Parser) parseContractListOpt() *DerivesClause {
	p.skipTerms()
	if !p.atTypeIdent() {
		return nil
	}
	start := p.peek().Span
	var items []DerivesItem
	for {
		path := p.parseQualIdent()
		span := spanJoin(path[0].Span, path[len(path)-1].Span)
		item := DerivesItem{Contract: &NamedType{Span: span, Name: path}}
		if p.eat(scan.LPAREN) {
			if p.peek().Kind != scan.RPAREN {
				for {
					item.Fields = append(item.Fields, p.parseIdent())
					if !p.eat(scan.COMMA) {
						break
					}
				}
			}
			p.expect(scan.RPAREN)
		}
		items = append(items, item)
		// A trailing comma with a following Initial_capital continues the
		// list (possibly on the next line via line-continuation).
		if !p.eat(scan.COMMA) {
			break
		}
		p.skipTerms()
	}
	end := start
	if n := len(items); n > 0 {
		end = NodeSpan(items[n-1].Contract)
	}
	p.eat(scan.TERM)
	return &DerivesClause{Span: spanJoin(start, end), Contracts: items}
}

// atTypeIdent reports whether the next token is an Initial_capital
// identifier (a type or contract name).
func (p *Parser) atTypeIdent() bool {
	t := p.peek()
	if t.Kind != scan.IDENT || len(t.Text) == 0 {
		return false
	}
	c := t.Text[0]
	return c >= 'A' && c <= 'Z'
}

// parseMatchingNameOrSkip optionally consumes a closing name that should
// match the opener (e.g. `end Tree`, `end "&"`, `end assert`). The match
// is not enforced — a mismatch produces a diagnostic but parsing
// continues. Returns the token (or a synthetic placeholder if no
// closing name was present).
func (p *Parser) parseMatchingNameOrSkip(opener Ident) scan.Token {
	t := p.peek()
	switch t.Kind {
	case scan.IDENT:
		p.advance()
		if t.Text != opener.Name {
			p.errorf(t.Span, "E1301", "closing name %q does not match opener %q", t.Text, opener.Name)
		}
		return t
	case scan.STRING:
		p.advance()
		// Compare without surrounding quotes.
		want := t.Text
		if len(want) >= 2 && want[0] == '"' && want[len(want)-1] == '"' {
			want = want[1 : len(want)-1]
		}
		if want != opener.Name {
			p.errorf(t.Span, "E1301", "closing name %q does not match opener %q", want, opener.Name)
		}
		return t
	}
	// Allow keywords here too: `end assert`, `end select`, etc.
	if isKeywordIdentish(t.Kind) {
		p.advance()
		return t
	}
	return scan.Token{Span: opener.Span}
}

// parseFunctionEndName is the function-decl variant of
// parseMatchingNameOrSkip. The only difference is the diagnostic
// code on a mismatch: function close-name mismatches surface as
// E_FUNCTION_FORM (R-11-SYN-1), not the generic E1301 used for
// other openers. (Brief 14 Q5 aligned the front-end to spec; brief
// 16 stage 5 ported the alignment to the LLVM parser.)
func (p *Parser) parseFunctionEndName(opener Ident) scan.Token {
	t := p.peek()
	switch t.Kind {
	case scan.IDENT:
		p.advance()
		if t.Text != opener.Name {
			p.errorf(t.Span, "E_FUNCTION_FORM",
				"closing name %q does not match function %q", t.Text, opener.Name)
		}
		return t
	case scan.STRING:
		p.advance()
		want := t.Text
		if len(want) >= 2 && want[0] == '"' && want[len(want)-1] == '"' {
			want = want[1 : len(want)-1]
		}
		if want != opener.Name {
			p.errorf(t.Span, "E_FUNCTION_FORM",
				"closing name %q does not match function %q", want, opener.Name)
		}
		return t
	}
	if isKeywordIdentish(t.Kind) {
		p.advance()
		return t
	}
	return scan.Token{Span: opener.Span}
}

// parseClassDecl parses:
//
//	class Name[(params)] is [Contract [, Contract]]
//	    [private body | public body]+
//	end Name
//
// Contracts, if any, appear immediately after `is`, before `private` /
// `public` or the first body member.
func (p *Parser) parseClassDecl() *ClassDecl {
	start := p.expect(scan.KW_CLASS).Span
	name := p.parseIdent()
	params := p.parseTypeParamList()
	// EBNF: `'class' Type_id [type_params] ['is' [contract_list]]` —
	// `is` is optional; a class with no contracts may omit it.
	hasIs := p.eat(scan.KW_IS)
	// Optional `is external` clause — the class body is a signature-
	// only declaration whose implementation lives outside (Phase-2
	// runtime hook). The class body still parses normally; the
	// `external` marker is consumed and ignored at the AST level.
	external := hasIs && p.eat(scan.KW_EXTERNAL)
	var contracts *DerivesClause
	if hasIs {
		contracts = p.parseContractListOpt()
	}
	var impls []TypeExpr
	if contracts != nil {
		for _, item := range contracts.Contracts {
			impls = append(impls, item.Contract)
		}
	}
	// EBNF: `'is' [contract_list] ['external']` — external storage may
	// also follow the contracts (`class SinkHandle is Releasable external`).
	if p.eat(scan.KW_EXTERNAL) {
		external = true
	}
	private, public := p.parseClassBody()
	p.expect(scan.KW_END)
	endSpan := p.parseMatchingNameOrSkip(name).Span
	p.eat(scan.TERM)
	cd := &ClassDecl{
		Span: spanJoin(start, endSpan),
		Name: name, Params: params, Impls: impls,
		Private: private, Public: public,
		External: external,
	}
	p.desugarConstructors(cd)
	return cd
}

// parseClassBody collects the private and public sections of a class. The
// `private`/`public` keywords toggle the active section; either may appear
// multiple times. Members between toggles are appended to the active list.
func (p *Parser) parseClassBody() (private, public []Node) {
	section := &public // default section is public
	sawPrivate := false
	// R-07-CTOR-4: constructors come first in their zone.
	sawNonCtor := false
	for {
		p.skipTerms()
		k := p.peek().Kind
		if k == scan.KW_END || k == scan.EOF {
			break
		}
		if k == scan.KW_PRIVATE {
			sawPrivate = true
			p.advance()
			p.eat(scan.TERM)
			section = &private
			sawNonCtor = false
			continue
		}
		if k == scan.KW_PUBLIC {
			if sawPrivate {
				p.errorf(p.peek().Span, "E_FUNCTION_FORM",
					"class body has at most one private zone after the public zone; `public` may not follow `private`")
			}
			p.advance()
			p.eat(scan.TERM)
			section = &public
			sawNonCtor = false
			continue
		}
		startPos := p.pos
		d := p.parseClassMember()
		if d != nil {
			if fd, ok := d.(*FunctionDecl); ok && fd.Ctor != nil {
				if sawNonCtor {
					p.errorf(fd.Ctor.Class.Span, "E_FUNCTION_FORM",
						"constructors come first in their zone, before fields and functions (R-07-CTOR-4)")
				}
			} else {
				sawNonCtor = true
			}
			*section = append(*section, d)
		}
		if p.pos == startPos {
			p.advance()
		}
	}
	return private, public
}

// parseClassMember parses one declaration that can appear inside a class
// body: a function, a nested group/class, a contract, or a typed field.
func (p *Parser) parseClassMember() Node {
	switch p.peek().Kind {
	case scan.KW_CONSTRUCTOR:
		return p.parseConstructorDecl()
	case scan.KW_FUNCTION:
		return p.parseFunctionDecl()
	case scan.KW_GROUP:
		return p.parseGroupDecl()
	case scan.KW_CLASS:
		return p.parseClassDecl()
	case scan.KW_TYPE:
		return p.parseTypeDecl()
	case scan.KW_CALLBACK:
		return p.parseCallbackDecl()
	case scan.KW_USE:
		return p.parseUseDecl()
	case scan.IDENT:
		// field declaration: name: Type [= expr]
		return p.parseFieldAsTypedVar()
	}
	tok := p.peek()
	if tok.Kind == scan.KW_INTERNAL {
		p.errorf(tok.Span, "E_FUNCTION_FORM",
			"classes have no `internal` zone; use package internal instead")
	} else {
		p.errorf(tok.Span, "E1302", "unexpected token in class body: %s", tok.Kind)
	}
	p.syncToNextDecl()
	return nil
}

// parseFieldAsTypedVar parses a class field declared as `name: Type [= expr]`.
// The same shape as a top-level constant; we model it as a TypedVarDecl so
// downstream passes treat it uniformly.
func (p *Parser) parseFieldAsTypedVar() *TypedVarDecl {
	name := p.parseIdent()
	p.expect(scan.COLON)
	typ := p.parseTypeExpr()
	var init Expr
	end := NodeSpan(typ)
	if p.eat(scan.EQ) {
		init = p.parseExpr()
		end = NodeSpan(init)
	}
	p.expect(scan.TERM)
	return &TypedVarDecl{Span: spanJoin(name.Span, end), Name: name, Typ: typ, Init: init}
}

// parseContractDecl parses:
//
//	contract Name [is C1, C2] is
//	    function f(...) return T
//	    function g(...)
//	end Name
func (p *Parser) parseContractDecl() *ContractDecl {
	start := p.expect(scan.KW_CONTRACT).Span
	name := p.parseIdent()
	p.expect(scan.KW_IS)
	// Optional contract composition: `is C1, C2, ...` followed by
	// `end Name`. If the first non-TERM token is an Initial_capital
	// IDENT (not `function`), parse the comma list of contract names.
	var bases []TypeExpr
	p.skipTerms()
	if p.peek().Kind == scan.IDENT && isInitialUpper(p.peek().Text) {
		for {
			path := p.parseQualIdent()
			span := spanJoin(path[0].Span, path[len(path)-1].Span)
			bases = append(bases, &NamedType{Span: span, Name: path})
			p.skipTerms()
			if !p.eat(scan.COMMA) {
				break
			}
			p.skipTerms()
		}
	}
	var funcs []*FunctionDecl
	for {
		p.skipTerms()
		k := p.peek().Kind
		if k == scan.KW_END || k == scan.EOF {
			break
		}
		if k != scan.KW_FUNCTION {
			tok := p.peek()
			p.errorf(tok.Span, "E1303", "unexpected token in contract body: %s", tok.Kind)
			p.advance()
			continue
		}
		funcs = append(funcs, p.parseFunctionDecl())
	}
	p.expect(scan.KW_END)
	endSpan := p.parseMatchingNameOrSkip(name).Span
	p.eat(scan.TERM)
	return &ContractDecl{Span: spanJoin(start, endSpan), Name: name, Bases: bases, Funcs: funcs}
}

// parseGatewayDecl parses:
//
//	gateway Name is
//	    [use ...]
//	    [type ...]
//	    [CONST: T = expr]
//	    function f(...) [return T] is external [LIB SYM]
//	end Name
//
// Gateways may contain types, constants, and use declarations alongside
// the external function declarations themselves; the type checker enforces
// that every function inside a gateway is `is external`.
func (p *Parser) parseGatewayDecl() *GatewayDecl {
	start := p.expect(scan.KW_GATEWAY).Span
	name := p.parseIdent()
	impl := p.parseProvidesOpt()
	p.expect(scan.KW_IS)
	var funcs []*ExternalFunction
	var decls []Node
	for {
		p.skipTerms()
		k := p.peek().Kind
		if k == scan.KW_END || k == scan.EOF {
			break
		}
		switch k {
		case scan.KW_FUNCTION:
			fn := p.parseFunctionDecl()
			fn.Gateway = name.Name
			decls = append(decls, fn)
			ef := &ExternalFunction{
				Span:    fn.Span,
				Name:    fn.Name,
				Params:  fn.Params,
				Returns: fn.Returns,
				Ensures: fn.Ensures,
				Bodied:  fn.Body != nil && !fn.IsExternal,
			}
			// Extract lib/sym strings from Locals (where the parser
			// stashes `is external "lib" "sym"` metadata).
			var strs []string
			for _, l := range fn.Locals {
				if sl, ok := l.(*StringLiteralDecl); ok {
					text := sl.Text
					if len(text) >= 2 && text[0] == '"' && text[len(text)-1] == '"' {
						text = text[1 : len(text)-1]
					}
					strs = append(strs, text)
				}
			}
			if len(strs) >= 2 {
				ef.Lib = strs[0]
				ef.Sym = strs[1]
			} else if len(strs) == 1 {
				ef.Sym = strs[0]
			}
			funcs = append(funcs, ef)
		case scan.KW_USE:
			// Preserve the gateway's use-clauses in Decls so a provider
			// gateway's bodied functions can resolve an imported consumer's
			// types (e.g. `use Sysclock` for a Stamp return). Previously
			// parsed and discarded; harmless for external-only gateways
			// (consumers filter Decls for FunctionDecls). Finding #210.
			decls = append(decls, p.parseUseDecl())
		case scan.KW_TYPE:
			// Finding #421: keep gateway-local types so external
			// signatures that name them resolve (they were parsed and
			// discarded, so `return Small` resolved to nothing).
			decls = append(decls, p.parseTypeDecl())
		case scan.KW_SUBTYPE:
			p.parseSubtypeDecl()
		case scan.KW_CLASS:
			decls = append(decls, p.parseClassDecl())
		case scan.KW_GROUP:
			// EBNF gateway_decl admits any declaration: a group the
			// gateway's signatures pass or return.
			decls = append(decls, p.parseGroupDecl())
		case scan.KW_CALLBACK:
			// §16.4: a callback declaration (gateway-only, R-16-DISC-1).
			cb := p.parseCallbackDecl()
			cb.Gateway = name.Name
			decls = append(decls, cb)
		case scan.KW_LAYOUT:
			decls = append(decls, p.parseLayoutDecl())
		case scan.IDENT:
			if p.peek2().Kind == scan.COLON || p.peek2().Kind == scan.EQ {
				// A gateway constant (`STDOUT: PortId = 1`, §16.2): kept so
				// the gateway's bodies and qualified `Gw.NAME` uses resolve
				// (it was parsed and discarded).
				if cd := p.parseConstDecl(); cd != nil {
					decls = append(decls, cd)
				}
				break
			}
			fallthrough
		default:
			tok := p.peek()
			p.errorf(tok.Span, "E1304", "unexpected token in gateway body: %s", tok.Kind)
			p.advance()
		}
	}
	p.expect(scan.KW_END)
	endSpan := p.parseMatchingNameOrSkip(name).Span
	p.eat(scan.TERM)
	return &GatewayDecl{Span: spanJoin(start, endSpan), Name: []Ident{name}, Funcs: funcs, Decls: decls, Provides: impl}
}

// parseProvidesOpt parses an optional `provides P` clause that may
// appear in a package or gateway header between the unit name and the
// `is` keyword (R-12-IMPL-1, §12.14). `provides` is contextual
// (R-01-CONTEXTUAL-1): it is only recognised here, immediately before
// `is`, and reserves no identifier. The consumer name P may be a dotted
// package name. Returns nil when no `provides` clause is present.
//
// `implements` is a removed word (R-01-REMOVED-1): the scanner rejects
// it with E_LEX_REMOVED_KEYWORD naming `provides`; the header is still
// read through it so the parse continues without a cascade.
func (p *Parser) parseProvidesOpt() []Ident {
	if !(p.peek().Kind == scan.IDENT && (p.peek().Text == "provides" || p.peek().Text == "implements")) {
		return nil
	}
	p.advance() // consume `provides`
	name := []Ident{p.parseIdent()}
	for p.peek().Kind == scan.DOT {
		p.advance()
		name = append(name, p.parseIdent())
	}
	return name
}

// parsePackageDecl parses:
//
//	package Name [is]
//	    [body]
//	[public body]
//	[internal body]
//	[private body]
//	end Name
func (p *Parser) parsePackageDecl() *PackageDecl {
	start := p.expect(scan.KW_PACKAGE).Span
	name := p.parseIdent()
	// Multi-segment package names: Math.Trig
	path := []Ident{name}
	for p.peek().Kind == scan.DOT {
		p.advance()
		path = append(path, p.parseIdent())
	}
	impl := p.parseProvidesOpt()
	p.expect(scan.KW_IS)
	decls, visibilities := p.parsePackageBody()
	p.expect(scan.KW_END)
	// `end` may be followed by a qualified name matching the opener
	// (e.g. `end Collections.Map`). We consume the whole dotted path
	// and only check that the LAST segment matches the opener.
	endSpan := p.peek().Span
	if p.peek().Kind == scan.IDENT {
		var last Ident
		last = p.parseIdent()
		for p.peek().Kind == scan.DOT {
			p.advance()
			last = p.parseIdent()
		}
		endSpan = last.Span
		if last.Name != path[len(path)-1].Name {
			p.errorf(last.Span, "E_PACKAGE_END_MISMATCH",
				"closing name %q does not match opener %q",
				last.Name, path[len(path)-1].Name)
		}
	}
	p.eat(scan.TERM)
	return &PackageDecl{
		Span: spanJoin(start, endSpan), Name: path,
		Decls:        decls,
		Visibilities: visibilities,
		Provides:     impl,
	}
}

// parsePackageBody collects the package body as a flat source-order
// list. Each member's zone (public/internal/private) is recorded in a
// parallel slice. Use clauses are permitted before any zone keyword
// (file-local imports) and default to VisPublic — they have no
// visibility-bearing semantics but need a placeholder. Any other
// declaration appearing outside a zone is rejected with
// E_PACKAGE_NO_ZONE per R-12-FILE-3; the decl is still appended (with
// VisPublic) so downstream passes have something to read.
func (p *Parser) parsePackageBody() ([]Node, []Visibility) {
	current := VisPublic
	zoneSeen := false
	var decls []Node
	var visibilities []Visibility
	for {
		p.skipTerms()
		k := p.peek().Kind
		if k == scan.KW_END || k == scan.EOF {
			break
		}
		switch k {
		case scan.KW_PRIVATE:
			p.advance()
			p.eat(scan.TERM)
			current = VisPrivate
			zoneSeen = true
			continue
		case scan.KW_PUBLIC:
			p.advance()
			p.eat(scan.TERM)
			current = VisPublic
			zoneSeen = true
			continue
		case scan.KW_INTERNAL:
			p.advance()
			p.eat(scan.TERM)
			current = VisInternal
			zoneSeen = true
			continue
		}
		startPos := p.pos
		tokSpan := p.peek().Span
		d := p.parsePackageMember()
		if d != nil {
			// Use clauses are exempt — they live before the first
			// zone keyword as the package's file-local imports.
			if !zoneSeen {
				if _, isUse := d.(*UseDecl); !isUse {
					p.errorf(tokSpan, "E_PACKAGE_NO_ZONE",
						"declaration must sit inside a public/internal/private zone")
				}
			}
			decls = append(decls, d)
			visibilities = append(visibilities, current)
		}
		if p.pos == startPos {
			p.advance()
		}
	}
	return decls, visibilities
}

// parsePackageMember parses one declaration that can appear inside a
// package body. Same set as the top level plus class/group/contract/gateway.
func (p *Parser) parsePackageMember() Node {
	switch p.peek().Kind {
	case scan.KW_USE:
		return p.parseUseDecl()
	case scan.KW_TYPE:
		return p.parseTypeDecl()
	case scan.KW_SUBTYPE:
		return p.parseSubtypeDecl()
	case scan.KW_GROUP:
		return p.parseGroupDecl()
	case scan.KW_CLASS:
		return p.parseClassDecl()
	case scan.KW_CONTRACT:
		return p.parseContractDecl()
	case scan.KW_GATEWAY:
		return p.parseGatewayDecl()
	case scan.KW_FUNCTION:
		return p.parseFunctionDecl()
	case scan.KW_CALLBACK:
		return p.parseCallbackDecl()
	case scan.KW_LAYOUT:
		return p.parseLayoutDecl()
	case scan.IDENT:
		if p.atUnitDecl() {
			return p.parseUnitOrScaleDecl() // R-02-UNIT-1, R-02-SCALE-1
		}
		// Typed constant `NAME : Type [= expr]` or named number
		// `NAME = <static numeric expr>` (finding #232).
		if p.peek2().Kind == scan.COLON || p.peek2().Kind == scan.EQ {
			return p.parseConstDecl()
		}
	}
	tok := p.peek()
	p.errorf(tok.Span, "E1305", "unexpected token in package body: %s", tok.Kind)
	p.syncToNextDecl()
	return nil
}

// parseFunctionDecl parses a function declaration. The body is optional
// (`is external …` and bare contract signatures both omit the body).
//
//	function name([mutable] p1: T, ...) [return T1[, T2]] | yield T
//	    [require expr]*
//	    [is body end name]
//	    [is external [LIB SYM]]
//
// The function name may be a normal identifier, a quoted operator name
// (e.g. `function "&"(...)`), or any keyword that conventionally serves
// as a function name (`assert`, `step`, `spawn`, `do`, etc.).
//
// Function signatures and the `is` keyword may span multiple physical lines
// — the parser skips TERMs between the syntactic parts of the header.
func (p *Parser) parseFunctionDecl() *FunctionDecl {
	var pc PanicsClause
	fd := p.parseFunctionDeclWith(&pc)
	if fd != nil && pc.Present {
		clause := pc
		fd.Panics = &clause
	}
	return fd
}

// parsePanicsClause parses an optional `panics none | panics any |
// panics A | B | …` clause after a function's return type
// (R-11-SEPARATE-3). `panics` is a contextual word, not a keyword.
func (p *Parser) parsePanicsClause(pc *PanicsClause) {
	if p.peek().Kind != scan.IDENT || p.peek().Text != "panics" {
		return
	}
	p.parsePanicsWords(pc)
	p.skipTerms()
}

// parsePanicsWords parses `panics none | panics any | panics A | B | …`
// at the current `panics` word, skipping no terminator after it (a
// function type's clause, R-11-FNTYPE-1, ends where its line does).
func (p *Parser) parsePanicsWords(pc *PanicsClause) {
	tok := p.advance()
	pc.Present = true
	pc.Span = tok.Span
	if p.peek().Kind == scan.KW_NONE || (p.peek().Kind == scan.IDENT && (p.peek().Text == "none" || p.peek().Text == "any")) {
		w := p.advance()
		pc.None = w.Kind == scan.KW_NONE || w.Text == "none"
		pc.Any = w.Text == "any"
		pc.Span = spanJoin(pc.Span, w.Span)
		return
	}
	for {
		t := p.parseTypeExpr()
		pc.Types = append(pc.Types, t)
		pc.Span = spanJoin(pc.Span, NodeSpan(t))
		if !p.eat(scan.PIPE) {
			break
		}
	}
}

func (p *Parser) parseFunctionDeclWith(pc *PanicsClause) *FunctionDecl {
	start := p.expect(scan.KW_FUNCTION).Span
	name := p.parseFnName()
	params := p.parseParamList()
	p.skipTerms()
	var returns []TypeExpr
	var yieldTyp TypeExpr
	var yieldTyps []TypeExpr // `yield T, U` (R-11-YIELD-2)
	if p.eat(scan.KW_RETURN) {
		// R-11-RET-6: parens around multi-return type lists are
		// rejected. Detect `return (` and emit E_FUNCTION_FORM at
		// the LPAREN, then parse the parenthesised list anyway so
		// the function's return-type shape survives downstream
		// phases. (Brief 16 stage 5 — LLVM parser alignment with
		// go_compiler/parse_decl.go:139, brief 14 Q5.)
		if p.peek().Kind == scan.LPAREN {
			p.errorf(p.peek().Span, "E_FUNCTION_FORM",
				"parentheses are not used around multiple return types; write `return T1, T2`, not `return (T1, T2)`")
			p.advance()
			for {
				returns = append(returns, p.parseTypeExpr())
				if !p.eat(scan.COMMA) {
					break
				}
				p.skipTerms()
			}
			p.eat(scan.RPAREN)
		} else {
			for {
				returns = append(returns, p.parseTypeExpr())
				if !p.eat(scan.COMMA) {
					break
				}
			}
		}
	} else if p.eat(scan.KW_YIELD) {
		yieldTyp = p.parseTypeExpr()
		yieldTyps = append(yieldTyps, yieldTyp)
		for p.eat(scan.COMMA) {
			yieldTyps = append(yieldTyps, p.parseTypeExpr())
		}
	}
	p.skipTerms()
	p.parsePanicsClause(pc)
	var requires, ensures []Expr
	for p.peek().Kind == scan.KW_REQUIRE || p.peek().Kind == scan.KW_ENSURE {
		isEnsure := p.peek().Kind == scan.KW_ENSURE
		p.advance()
		clause := contractNone(p.parseExpr())
		if isEnsure {
			ensures = append(ensures, clause)
		} else {
			requires = append(requires, clause)
		}
		// Optional `, message` clause; we parse and discard.
		if p.eat(scan.COMMA) {
			_ = p.parseExpr()
		}
		p.skipTerms()
	}
	// Body section is optional: signature-only declarations end here.
	if !p.eat(scan.KW_IS) {
		p.eat(scan.TERM)
		if yieldTyp != nil {
			return &FunctionDecl{
				Span: spanJoin(start, name.Span), Name: name,
				Params: params, Returns: yieldTyps, Requires: requires,
				Ensures: ensures, Yields: true,
			}
		}
		return &FunctionDecl{
			Span: spanJoin(start, name.Span), Name: name,
			Params: params, Returns: returns, Requires: requires,
			Ensures: ensures,
		}
	}
	p.skipTerms()
	if p.peek().Kind == scan.KW_EXTERNAL {
		// Treat `is external [...]` as a body-less function. The
		// optional "lib" "sym" pair is captured as the function's
		// Locals — a minor abuse, but avoids adding new AST fields
		// for what is effectively linker metadata. Each string is
		// stored as a StringLiteral so downstream passes can read
		// the quoted text via parse.StringLiteral.Text.
		p.advance() // consume external
		var externMeta []Node
		if p.peek().Kind == scan.STRING {
			tok := p.advance()
			externMeta = append(externMeta, &StringLiteralDecl{
				Span: tok.Span, Text: tok.Text,
			})
			if p.peek().Kind == scan.STRING {
				tok2 := p.advance()
				externMeta = append(externMeta, &StringLiteralDecl{
					Span: tok2.Span, Text: tok2.Text,
				})
			}
		}
		p.eat(scan.TERM)
		if yieldTyp != nil {
			return &FunctionDecl{
				Span: spanJoin(start, name.Span), Name: name,
				Params: params, Returns: yieldTyps, Requires: requires,
				Ensures: ensures,
				Locals:  externMeta, IsExternal: true,
				Yields: true,
			}
		}
		return &FunctionDecl{
			Span: spanJoin(start, name.Span), Name: name,
			Params: params, Returns: returns, Requires: requires,
			Ensures: ensures,
			Locals:  externMeta, IsExternal: true,
		}
	}
	if p.peek().Kind == scan.IDENT && p.peek().Text == "separate" {
		// `is separate` — a bodyless form whose body is supplied by a
		// build-selected provider (§11.1.3, §12.14; brief 80). Like
		// `is intrinsic`, `separate` is a contextual word after `is`,
		// not a reserved keyword.
		p.advance() // consume separate
		p.eat(scan.TERM)
		if yieldTyp != nil {
			return &FunctionDecl{
				Span: spanJoin(start, name.Span), Name: name,
				Params: params, Returns: yieldTyps, Requires: requires,
				Ensures:    ensures,
				IsSeparate: true, Yields: true,
			}
		}
		return &FunctionDecl{
			Span: spanJoin(start, name.Span), Name: name,
			Params: params, Returns: returns, Requires: requires,
			Ensures:    ensures,
			IsSeparate: true,
		}
	}
	if p.peek().Kind == scan.IDENT && p.peek().Text == "intrinsic" {
		// `is intrinsic "name" ["operand"]` — same shape as is
		// external; the linker maps the function to an LLVM intrinsic
		// by name. Accept up to two trailing strings.
		p.advance()
		var intrinsicName string
		if p.peek().Kind == scan.STRING {
			tok := p.advance()
			intrinsicName = tok.Text
			if len(intrinsicName) >= 2 && intrinsicName[0] == '"' && intrinsicName[len(intrinsicName)-1] == '"' {
				intrinsicName = intrinsicName[1 : len(intrinsicName)-1]
			}
		}
		var intrinsicArgs []string
		for p.peek().Kind == scan.STRING {
			t := p.advance().Text
			if len(t) >= 2 && t[0] == '"' && t[len(t)-1] == '"' {
				t = t[1 : len(t)-1]
			}
			intrinsicArgs = append(intrinsicArgs, t)
		}
		p.eat(scan.TERM)
		return &FunctionDecl{
			Span: spanJoin(start, name.Span), Name: name,
			Params: params, Returns: returns, Requires: requires,
			Ensures:       ensures,
			IntrinsicName: intrinsicName,
			IntrinsicArgs: intrinsicArgs,
		}
	}
	// `is exported "symbol"` (§16.8, R-16-CEXP-1): a Brava body compiled
	// as the C symbol named by the string. `exported` is contextual after
	// `is`; the checker confines the form to gateways.
	var exportSym string
	var exportSpan Span
	if p.peek().Kind == scan.IDENT && p.peek().Text == "exported" && p.peek2().Kind == scan.STRING {
		w := p.advance()
		tok := p.advance()
		exportSym = tok.Text
		if len(exportSym) >= 2 && exportSym[0] == '"' && exportSym[len(exportSym)-1] == '"' {
			exportSym = exportSym[1 : len(exportSym)-1]
		}
		exportSpan = spanJoin(w.Span, tok.Span)
	}
	// Body is a single sequence of declarations and statements,
	// opened by `is` and closed by `end name`. Declarations may appear
	// anywhere a statement appears (point-of-use, per §11.3).
	body := p.parseEndBlock()
	p.expect(scan.KW_END)
	// R-11-SYN-1: function's trailing `end name` must repeat the
	// opener. Mismatch is reported as E_FUNCTION_FORM, not the
	// generic E1301 used by parseMatchingNameOrSkip for other
	// openers. (Brief 16 stage 5 — LLVM parser alignment with
	// go_compiler/parse_decl.go:265, brief 14 Q5.)
	endSpan := p.parseFunctionEndName(name).Span
	p.eat(scan.TERM)
	if yieldTyp != nil {
		return &FunctionDecl{
			Span: spanJoin(start, endSpan), Name: name,
			Params: params, Returns: yieldTyps, Requires: requires,
			Ensures:   ensures,
			Body:      body,
			Yields:    true,
			ExportSym: exportSym, ExportSpan: exportSpan,
		}
	}
	return &FunctionDecl{
		Span: spanJoin(start, endSpan), Name: name,
		Params: params, Returns: returns, Requires: requires,
		Ensures:   ensures,
		Body:      body,
		ExportSym: exportSym, ExportSpan: exportSpan,
	}
}

// parseParamList parses `(p1: T, p2: T, ...)`. The opening LPAREN must be
// the next token. Multi-line parameter lists are supported via skipTerms
// at every separator boundary.
func (p *Parser) parseParamList() []Parameter {
	p.expect(scan.LPAREN)
	var ps []Parameter
	p.skipTerms()
	if p.peek().Kind != scan.RPAREN {
		for {
			ps = append(ps, p.parseParameter())
			p.skipTerms()
			if !p.eat(scan.COMMA) {
				break
			}
			p.skipTerms()
		}
	}
	p.expect(scan.RPAREN)
	return ps
}

// parseParameter parses one parameter: `[mutable] name: Type [= default]`.
//
// Brava also allows a bare type-parameter slot in a value parameter list:
// `function query(c: Connection, Row, sql: String, ...)` introduces `Row`
// as an implicit type parameter at that position. We model the bare form
// as a Parameter whose Typ is nil; the type checker can later promote it
// to a TypeParam in the function's signature.
//
// Parameter names may be keywords used as identifiers (e.g. `from`,
// `with`, `step`).
func (p *Parser) parseParameter() Parameter {
	startSpan := p.peek().Span
	mutable := false
	if p.eat(scan.KW_MUTABLE) {
		mutable = true
	}
	name := p.parseFlexIdent()
	if p.peek().Kind != scan.COLON {
		// Bare type-parameter slot.
		return Parameter{Span: name.Span, Name: name}
	}
	p.advance() // consume COLON
	if p.peek().Kind == scan.KW_TYPE {
		// `name: type T [: Contract]` (R-11-TYPEPARAM-1).
		p.advance()
		tp := TypeParam{Name: p.parseIdent()}
		end := tp.Name.Span
		if p.eat(scan.COLON) {
			tp.Constraint = p.parseTypeExpr()
			end = NodeSpan(tp.Constraint)
			if tp.Unit = p.parseTypeParamUnitOpt(); tp.Unit != nil { // R-11-TYPEPARAM-5
				end = tp.Unit.Span
			}
		}
		return Parameter{Span: spanJoin(startSpan, end), Name: name, TypeParam: &tp, Mutable: mutable}
	}
	typ := p.parseTypeExpr()
	var def Expr
	end := NodeSpan(typ)
	if p.eat(scan.EQ) {
		def = p.parseExpr()
		end = NodeSpan(def)
	}
	return Parameter{
		Span: spanJoin(startSpan, end), Name: name,
		Typ: typ, Mutable: mutable, Default: def,
	}
}

// parseFnName parses a function-name token. Accepts a normal IDENT, a
// quoted operator string (`"&"`), or any keyword from the
// isKeywordIdentish set (`assert`, `then`, `select`, etc.).
func (p *Parser) parseFnName() Ident {
	tok := p.peek()
	if tok.Kind == scan.IDENT {
		return p.parseIdent()
	}
	if tok.Kind == scan.STRING {
		p.advance()
		text := tok.Text
		if len(text) >= 2 && text[0] == '"' && text[len(text)-1] == '"' {
			text = text[1 : len(text)-1]
		}
		return Ident{Name: text, Span: tok.Span}
	}
	if isKeywordIdentish(tok.Kind) {
		p.advance()
		return Ident{Name: tok.Text, Span: tok.Span}
	}
	p.errorf(tok.Span, "E1000", "expected function name, got %s", tok.Kind)
	return Ident{Span: tok.Span}
}

// parseCallbackDecl parses a `callback Name(...) ...` declaration. Step 4
// only recognises the simplest form; the full callback grammar (push/pull/
// request-response, capacity, etc.) lands in Step 7.
func (p *Parser) parseCallbackDecl() *CallbackDecl {
	start := p.expect(scan.KW_CALLBACK).Span
	name := p.parseIdent()
	params := p.parseParamList()
	var returns []TypeExpr
	if p.eat(scan.KW_RETURN) {
		returns = append(returns, p.parseTypeExpr())
	}
	// `overflow block | drop | overwrite` (R-16-CB-14); `overflow` and the
	// policy words are contextual here.
	overflow := ""
	if p.peek().Kind == scan.IDENT && p.peek().Text == "overflow" {
		p.advance()
		w := p.parseIdent()
		switch w.Name {
		case "block", "drop", "overwrite":
			overflow = w.Name
		default:
			p.errorf(w.Span, "E1000",
				"callback overflow policy is `block`, `drop` or `overwrite`, not %q (R-16-CB-14)", w.Name)
		}
	}
	kind := CallbackPush
	switch {
	case len(returns) > 0 && len(params) == 0:
		kind = CallbackPull
	case len(returns) > 0:
		kind = CallbackRequestResponse
	}
	p.eat(scan.TERM)
	return &CallbackDecl{
		Span: spanJoin(start, name.Span), Name: name, Kind: kind,
		Params: params, Returns: returns, Overflow: overflow,
	}
}

// parseLayoutDecl parses a layout declaration (§16.11):
//
//	layout Name is [option, ...]
//	    line
//	    ...
//	end Name
//
// The body syntax is provisional (R-16-LAYOUT-3): each line is kept as
// its words for the checker, which validates it (E_LAYOUT).
func (p *Parser) parseLayoutDecl() *LayoutDecl {
	start := p.expect(scan.KW_LAYOUT).Span
	name := p.parseIdent()
	p.expect(scan.KW_IS)
	d := &LayoutDecl{Name: name}
	// Header options: the byte and bit order words (R-16-LAYOUT-3).
	for {
		t := p.peek()
		if t.Kind == scan.COMMA {
			p.advance()
			continue
		}
		if t.Kind != scan.IDENT {
			break
		}
		switch t.Text {
		case "big_endian", "little_endian", "msb_first", "lsb_first":
			p.advance()
			d.Options = append(d.Options, Ident{Name: t.Text, Span: t.Span})
			continue
		}
		break
	}
	for {
		p.skipTerms()
		k := p.peek().Kind
		if k == scan.EOF || (k == scan.KW_END && p.peek2().Kind == scan.IDENT && p.peek2().Text == name.Name) {
			break
		}
		var line LayoutLine
		line.Span = p.peek().Span
		for p.peek().Kind != scan.TERM && p.peek().Kind != scan.EOF {
			t := p.advance()
			line.Words = append(line.Words, LayoutWord{Text: t.Text, Span: t.Span})
			line.Span = spanJoin(line.Span, t.Span)
		}
		if len(line.Words) > 0 {
			d.Lines = append(d.Lines, line)
		}
	}
	p.expect(scan.KW_END)
	endSpan := p.parseMatchingNameOrSkip(name).Span
	p.eat(scan.TERM)
	d.Span = spanJoin(start, endSpan)
	return d
}

// contractNone maps the clause `require none` / `ensure none` to the
// NoneLit every later pass keys the empty contract on. `none` is not a
// reserved word (R-01-RESERVED-1): it scans as an ordinary identifier,
// so a local or parameter may be named `none`; only the whole clause
// `none` is the empty-contract form.
func contractNone(e Expr) Expr {
	if id, ok := e.(*IdentExpr); ok && id.Name.Name == "none" {
		return &NoneLit{Span: id.Span}
	}
	return e
}
