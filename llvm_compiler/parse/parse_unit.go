package parse

import (
	"strconv"
	"strings"

	"bravac/scan"
)

// Units of measure (§2.14): unit and scale declarations, the measure
// clause, the unit clause of a type parameter, and `x to U`.
//
// No token is new (R-01-CONTEXTUAL-1): `unit`, `scale`, `to` and `pi` are
// identifiers with a keyword meaning in one position each.
//
//   - `unit` and `scale` open a declaration only when a type-category
//     name follows (atUnitDecl), and close a numeric type declaration
//     only after its bounds (parseMeasureOpt), so `unit = 3` and a
//     variable named `scale` keep their meaning.
//   - `to` is an operator only between a complete operand and a unit
//     expression on the same line (toFollows): in `round(x, to = T, mode
//     = m)` the name is followed by `=`, and a call `to(x)` starting a
//     line follows no operand.
//   - `pi` is a keyword only inside a unit's definition or a scale's
//     offset (parseUnitExpr with def set).

// bpTo is the binding power of `to` (R-09-PREC-1): looser than `+` and
// `-`, tighter than `&`, `..` and the comparisons.
const bpTo bindPower = 49

// atUnitDecl reports whether the cursor is at a unit or scale
// declaration: the word `unit` or `scale` followed by a type-category
// name (R-02-UNIT-1, R-02-SCALE-1).
func (p *Parser) atUnitDecl() bool {
	t := p.peek()
	if t.Kind != scan.IDENT || (t.Text != "unit" && t.Text != "scale") {
		return false
	}
	n := p.peek2()
	return n.Kind == scan.IDENT && isInitialUpper(n.Text)
}

// parseUnitOrScaleDecl parses the declaration atUnitDecl found.
func (p *Parser) parseUnitOrScaleDecl() Decl {
	if p.peek().Text == "scale" {
		return p.parseScaleDecl()
	}
	return p.parseUnitDecl()
}

// parseSymbolOpt parses the optional `as "symbol"` of a unit or a scale
// (R-02-UNIT-1).
func (p *Parser) parseSymbolOpt(end *Span) *StringLiteral {
	if t := p.peek(); t.Kind != scan.IDENT || t.Text != "as" {
		return nil
	}
	p.advance()
	tok := p.expect(scan.STRING)
	*end = tok.Span
	return &StringLiteral{Span: tok.Span, Text: tok.Text}
}

// parseUnitDecl parses `unit Name [as "symbol"] [is definition]`.
func (p *Parser) parseUnitDecl() *UnitDecl {
	start := p.advance().Span // `unit`
	d := &UnitDecl{Name: p.parseIdent()}
	end := d.Name.Span
	d.Symbol = p.parseSymbolOpt(&end)
	if p.eat(scan.KW_IS) {
		p.skipTerms()
		d.Def = p.parseUnitExpr(true)
		end = d.Def.Span
	}
	d.Span = spanJoin(start, end)
	p.expect(scan.TERM)
	return d
}

// parseScaleDecl parses `scale Name [as "symbol"] unit U [from Other (+|-)
// offset]` (R-02-SCALE-1).
func (p *Parser) parseScaleDecl() *ScaleDecl {
	start := p.advance().Span // `scale`
	d := &ScaleDecl{Name: p.parseIdent()}
	end := d.Name.Span
	d.Symbol = p.parseSymbolOpt(&end)
	if t := p.peek(); t.Kind == scan.IDENT && t.Text == "unit" {
		p.advance()
		d.Unit = p.parseUnitExpr(false)
		end = d.Unit.Span
	} else {
		p.errorf(t.Span, "E_UNIT_DECL",
			"a scale states the unit of its steps: `scale %s unit U` (R-02-SCALE-1)", d.Name.Name)
	}
	if t := p.peek(); t.Kind == scan.IDENT && t.Text == "modulo" && d.Unit != nil {
		p.advance()
		d.Modulo = p.parseUnitExpr(true)
		end = d.Modulo.Span
		if c := p.peek(); c.Kind == scan.IDENT && c.Text == "centred" {
			p.advance()
			d.Centred = true
			end = c.Span
		}
	}
	if t := p.peek(); d.Modulo == nil && t.Kind == scan.IDENT && t.Text == "centred" {
		p.errorf(t.Span, "E_UNIT_DECL",
			"`centred` places the residues of a modular scale: `scale %s unit U modulo P centred` (R-02-MOD-1)", d.Name.Name)
		p.advance()
	}
	if p.peek().Kind == scan.KW_FROM {
		p.advance()
		d.From = p.parseQualIdent()
		end = d.From[len(d.From)-1].Span
		switch t := p.peek(); t.Kind {
		case scan.PLUS, scan.MINUS:
			p.advance()
			d.Minus = t.Kind == scan.MINUS
			p.skipTerms()
			d.Offset = p.parseUnitExpr(true)
			end = d.Offset.Span
		default:
			p.errorf(t.Span, "E_UNIT_DECL",
				"`from %s` is followed by `+` or `-` and the offset between the two zeros (R-02-SCALE-1)",
				d.From[len(d.From)-1].Name)
		}
	}
	d.Span = spanJoin(start, end)
	p.expect(scan.TERM)
	return d
}

// parseMeasureOpt parses the `unit U` or `scale S` clause that may end a
// type declaration (R-02-UNIT-4, R-02-SCALE-2), on the line of its
// bounds; nil when there is none.
func (p *Parser) parseMeasureOpt() *Measure {
	t := p.peek()
	if t.Kind != scan.IDENT {
		return nil
	}
	switch t.Text {
	case "unit":
		if !startsUnitExpr(p.peek2()) {
			return nil
		}
		p.advance()
		u := p.parseUnitExpr(false)
		return &Measure{Span: spanJoin(t.Span, u.Span), Unit: u}
	case "scale":
		if p.peek2().Kind != scan.IDENT {
			return nil
		}
		p.advance()
		path := p.parseQualIdent()
		sp := spanJoin(path[0].Span, path[len(path)-1].Span)
		return &Measure{Span: spanJoin(t.Span, sp), Scale: true,
			Unit: &UnitExpr{Span: sp, Op: UnitName, Name: path}}
	}
	return nil
}

// parseTypeParamUnitOpt parses the `unit U` that may follow a type
// parameter's contract (R-11-TYPEPARAM-5).
func (p *Parser) parseTypeParamUnitOpt() *UnitExpr {
	if t := p.peek(); t.Kind != scan.IDENT || t.Text != "unit" || !startsUnitExpr(p.peek2()) {
		return nil
	}
	p.advance()
	return p.parseUnitExpr(false)
}

// startsUnitExpr reports whether t can begin a unit expression: a name
// (a unit, a scale or a type parameter, all type-category names), a
// number (only `1` is legal; any other is reported, E_UNIT_DECL), or a
// parenthesis.
func startsUnitExpr(t scan.Token) bool {
	switch t.Kind {
	case scan.IDENT:
		return isInitialUpper(t.Text)
	case scan.INT, scan.REAL, scan.LPAREN:
		return true
	}
	return false
}

// toFollows reports whether the token at the cursor is the operator `to`
// (R-02-UNIT-9): the word `to` followed by the start of a unit
// expression. The caller has checked that it continues an operand on
// the same line.
func (p *Parser) toFollows() bool {
	t := p.peek()
	return t.Kind == scan.IDENT && t.Text == "to" && startsUnitExpr(p.peek2())
}

// parseTo parses the right side of `x to U`; the cursor is at `to`. The
// unit expression extends over every `*`, `/` and `**` that follows, and
// `to` does not associate: an operator that would continue the operand
// is reported, since arithmetic continues only in parentheses.
func (p *Parser) parseTo(lhs Expr) Expr {
	p.advance() // `to`
	u := p.parseUnitExpr(false)
	te := &ToExpr{Span: spanJoin(NodeSpan(lhs), u.Span), X: lhs, Unit: u}
	t := p.peek()
	switch {
	case t.Kind == scan.PLUS || t.Kind == scan.MINUS || t.Kind == scan.STARSTAR ||
		t.Kind == scan.TICK || t.Kind == scan.DOT || t.Kind == scan.LBRACKET ||
		t.Kind == scan.QUESTION || p.toFollows():
		p.errorf(t.Span, "E_TYPE",
			"`to` does not associate: its unit expression ends the conversion, and arithmetic continues only in parentheses, `(x to U) + y` (R-02-UNIT-9)")
	}
	return te
}

// parseUnitExpr parses a unit expression (def false, R-02-UNIT-4) or a
// unit's definition or a scale's offset (def true, R-02-UNIT-2):
//
//	unit_expr = unit_term { ( '*' | '/' ) unit_term } .
//	unit_term = unit_atom [ '**' unit_power ] .
//
// An operator at the end of a line continues the expression on the next.
func (p *Parser) parseUnitExpr(def bool) *UnitExpr {
	left := p.parseUnitTerm(def)
	for {
		t := p.peek()
		var op UnitOp
		switch t.Kind {
		case scan.STAR:
			op = UnitMul
		case scan.SLASH:
			op = UnitDiv
		default:
			return left
		}
		p.advance()
		p.skipTerms()
		right := p.parseUnitTerm(def)
		left = &UnitExpr{Span: spanJoin(left.Span, right.Span), Op: op, Left: left, Right: right}
	}
}

func (p *Parser) parseUnitTerm(def bool) *UnitExpr {
	base := p.parseUnitAtom(def)
	if p.peek().Kind != scan.STARSTAR {
		return base
	}
	p.advance()
	num, den, end, ok := p.parseUnitPower()
	if !ok {
		return base
	}
	return &UnitExpr{Span: spanJoin(base.Span, end), Op: UnitPow, Left: base, Num: num, Den: den}
}

// parseUnitPower parses an exponent: `[-] integer` or `( [-] integer /
// integer )`. The fraction is kept in lowest terms with a positive
// denominator.
func (p *Parser) parseUnitPower() (num, den int64, end Span, ok bool) {
	start := p.peek().Span
	signedInt := func() (int64, bool) {
		neg := p.eat(scan.MINUS)
		t := p.peek()
		if t.Kind != scan.INT {
			p.errorf(t.Span, "E_UNIT_DECL",
				"the exponent of a unit is an integer or a fraction written `(p/q)` (R-02-UNIT-2, R-02-UNIT-4)")
			return 0, false
		}
		p.advance()
		end = t.Span
		v, err := strconv.ParseInt(strings.ReplaceAll(t.Text, "_", ""), 0, 64)
		if err != nil {
			p.errorf(t.Span, "E_UNIT_DECL", "the exponent %s of a unit is too large", t.Text)
			return 0, false
		}
		if neg {
			v = -v
		}
		return v, true
	}
	if p.peek().Kind != scan.LPAREN {
		n, ok := signedInt()
		return n, 1, spanJoin(start, end), ok
	}
	p.advance()
	n, ok1 := signedInt()
	if !ok1 {
		return 0, 1, start, false
	}
	if !p.eat(scan.SLASH) {
		p.errorf(p.peek().Span, "E_UNIT_DECL",
			"a fractional exponent of a unit is written `(p/q)` (R-02-UNIT-2, R-02-UNIT-4)")
		return 0, 1, start, false
	}
	d, ok2 := signedInt()
	if !ok2 {
		return 0, 1, start, false
	}
	end = p.expect(scan.RPAREN).Span
	if d == 0 {
		p.errorf(spanJoin(start, end), "E_UNIT_DECL", "the exponent of a unit has a zero denominator")
		return 0, 1, spanJoin(start, end), false
	}
	if d < 0 {
		n, d = -n, -d
	}
	g := gcd64(n, d)
	return n / g, d / g, spanJoin(start, end), true
}

func gcd64(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	for b != 0 {
		a, b = b, a%b
	}
	if a == 0 {
		return 1
	}
	return a
}

// parseUnitAtom parses one atom: a parenthesised expression, a name, a
// number, `pi` (definitions only) or, in a definition, a negation kept
// for the checker to report (UnitNeg).
func (p *Parser) parseUnitAtom(def bool) *UnitExpr {
	t := p.peek()
	switch t.Kind {
	case scan.LPAREN:
		p.advance()
		p.skipTerms()
		inner := p.parseUnitExpr(def)
		p.skipTerms()
		end := p.expect(scan.RPAREN).Span
		inner.Parenthesised = true
		inner.Span = spanJoin(t.Span, end)
		return inner
	case scan.IDENT:
		if def && t.Text == "pi" {
			p.advance()
			return &UnitExpr{Span: t.Span, Op: UnitPi}
		}
		path := p.parseQualIdent()
		return &UnitExpr{Span: spanJoin(path[0].Span, path[len(path)-1].Span), Op: UnitName, Name: path}
	case scan.INT, scan.REAL:
		p.advance()
		if !def && (t.Kind != scan.INT || strings.ReplaceAll(t.Text, "_", "") != "1") {
			p.errorf(t.Span, "E_UNIT_DECL",
				"a unit expression holds no number other than `1`: a multiple of a unit is declared and named, `unit Kilometre is 1000 * Metre` (R-02-UNIT-4); after `to`, arithmetic continues only in parentheses")
		}
		return &UnitExpr{Span: t.Span, Op: UnitNumber, Text: t.Text, Real: t.Kind == scan.REAL}
	case scan.MINUS:
		if def {
			p.advance()
			x := p.parseUnitTerm(def) // `-2 ** 2` is -(2 ** 2), as in an expression
			return &UnitExpr{Span: spanJoin(t.Span, x.Span), Op: UnitNeg, Left: x}
		}
	}
	p.errorf(t.Span, "E_UNIT_DECL", "expected a unit, got %s (R-02-UNIT-4)", t.Kind)
	return &UnitExpr{Span: t.Span, Op: UnitName}
}
