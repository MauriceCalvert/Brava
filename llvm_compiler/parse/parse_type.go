package parse

import "bravac/scan"

// parseTypeExpr parses a type expression. Covers named types
// (qualified, optionally parameterised), reference (`@T`) types, inline
// range types (`range LOW..HIGH`), and function types
// (`function(T1, T2) [return T3]`).
func (p *Parser) parseTypeExpr() TypeExpr {
	t := p.peek()
	switch t.Kind {
	case scan.AT:
		p.advance()
		elem := p.parseTypeExpr()
		return &RefType{Span: spanJoin(t.Span, NodeSpan(elem)), Elem: elem}
	case scan.KW_FUNCTION:
		return p.parseFuncType()
	case scan.IDENT:
		// Inline range type: `range LOW..HIGH`. "range" is not a
		// keyword; we recognise it by text.
		if t.Text == "range" {
			return p.parseInlineRangeType()
		}
		path := p.parseQualIdent()
		span := path[0].Span
		span = spanJoin(span, path[len(path)-1].Span)
		base := TypeExpr(&NamedType{Span: span, Name: path})
		// Optional parameterisation: T(A, B). Type arguments may be
		// types OR value expressions (used for dimensions in tensor
		// types like `Tensor(Float32, 2)`). Value arguments are
		// captured as a NamedType placeholder whose name is the raw
		// source text; the type checker resolves them later.
		if p.peek().Kind == scan.LPAREN {
			p.advance()
			var args []TypeExpr
			p.skipTerms()
			if p.peek().Kind != scan.RPAREN {
				for {
					args = append(args, p.parseTypeArgOrValue())
					p.skipTerms()
					if !p.eat(scan.COMMA) {
						break
					}
					p.skipTerms()
				}
			}
			end := p.expect(scan.RPAREN).Span
			pt := &ParamType{Span: spanJoin(span, end), Base: base, Args: args}
			base = pt
			// Effects of an Iterable/Iterator type (R-06-ITER-EFFECT-1):
			// `impure` and a `panics` clause on the same line, as a
			// function type's (R-11-FNTYPE-1).
			if leaf := path[len(path)-1].Name; leaf == "Iterable" || leaf == "Iterator" {
				if p.peek().Kind == scan.IDENT && p.peek().Text == "impure" {
					pt.Span = spanJoin(pt.Span, p.advance().Span)
					pt.Impure = true
				}
				if p.peek().Kind == scan.IDENT && p.peek().Text == "panics" {
					var pc PanicsClause
					p.parsePanicsWords(&pc)
					pt.Panics = &pc
					pt.Span = spanJoin(pt.Span, pc.Span)
				}
			}
		}
		// Constrained type parameter: `T: Constraint`. Only single-name
		// types can be constrained, and the constraint follows a `:`.
		// This appears in parameter signatures like
		// `function abs(x: T: Numeric)`.
		if len(path) == 1 && p.peek().Kind == scan.COLON {
			p.advance()
			constraint := p.parseTypeExpr()
			ct := &ConstrainedType{
				Span:       spanJoin(span, NodeSpan(constraint)),
				Name:       path[0],
				Constraint: constraint,
			}
			// `T: Approximate unit Radian` (R-11-TYPEPARAM-5).
			if ct.Unit = p.parseTypeParamUnitOpt(); ct.Unit != nil {
				ct.Span = spanJoin(ct.Span, ct.Unit.Span)
			}
			return ct
		}
		return base
	}
	// Anonymous-range type expression in a slot expecting a named type
	// (`counter: 0..234`, `field: 0..N`). The lex form is INT/IDENT
	// followed by DOTDOT followed by INT. We emit the spec-named
	// E_ANONYMOUS_RANGE diagnostic, swallow the trailing range tokens
	// so the parser keeps making progress, and return a placeholder.
	if (t.Kind == scan.INT || t.Kind == scan.MINUS) && p.peek2().Kind == scan.DOTDOT {
		p.errorf(t.Span, "E_ANONYMOUS_RANGE",
			"anonymous range type forbidden; declare `type X is A..B` and use the name")
		// Consume the range form: [-]INT .. [-]INT
		p.advance()
		if p.peek().Kind == scan.INT {
			p.advance()
		}
		if p.peek().Kind == scan.DOTDOT {
			p.advance()
		}
		if p.peek().Kind == scan.MINUS {
			p.advance()
		}
		if p.peek().Kind == scan.INT {
			p.advance()
		}
		return &NamedType{Span: t.Span, Name: nil}
	}
	p.errorf(t.Span, "E_TYPE", "expected type, got %s", t.Kind)
	p.advance()
	return &NamedType{Span: t.Span, Name: nil}
}

// parseTypeArgOrValue parses one type-application argument. If the
// leading token starts a value literal (INT, REAL, CHAR, STRING) or a
// unary minus, the argument is parsed as an expression and wrapped in a
// NamedType placeholder whose Name is empty and whose Span covers the
// expression. Otherwise the argument is a normal type expression.
func (p *Parser) parseTypeArgOrValue() TypeExpr {
	switch p.peek().Kind {
	case scan.INT, scan.REAL, scan.CHAR, scan.STRING, scan.MINUS:
		expr := p.parseExpr()
		return &NamedType{Span: NodeSpan(expr), Name: nil, Value: expr}
	}
	return p.parseTypeExpr()
}

// parseFuncType parses `function(T1, T2, ...) [return Tr]` as a type
// expression. Used for callback fields, function-typed locals, and
// parameter types whose value is itself a function.
func (p *Parser) parseFuncType() *FuncType {
	start := p.expect(scan.KW_FUNCTION).Span
	p.expect(scan.LPAREN)
	var params []TypeExpr
	if p.peek().Kind != scan.RPAREN {
		for {
			params = append(params, p.parseTypeExpr())
			if !p.eat(scan.COMMA) {
				break
			}
		}
	}
	end := p.expect(scan.RPAREN).Span
	var returns []TypeExpr
	if p.eat(scan.KW_RETURN) {
		// Only a single return type — a comma here belongs to the
		// enclosing context (e.g. the next parameter after a
		// function-typed parameter slot: `f: function(T) return T, n: T`).
		returns = append(returns, p.parseTypeExpr())
		end = NodeSpan(returns[0])
	}
	ft := &FuncType{Params: params, Returns: returns}
	// Effects (R-11-FNTYPE-1): `impure` and a `panics` clause, both
	// contextual words, on the same line as the return type. No
	// terminator is skipped: a function type ends a declaration line.
	if p.peek().Kind == scan.IDENT && p.peek().Text == "impure" {
		end = p.advance().Span
		ft.Impure = true
	}
	if p.peek().Kind == scan.IDENT && p.peek().Text == "panics" {
		var pc PanicsClause
		p.parsePanicsWords(&pc)
		ft.Panics = &pc
		end = pc.Span
	}
	ft.Span = spanJoin(start, end)
	return ft
}

// parseInlineRangeType parses `range LOW..HIGH` as a type expression.
// The Pratt expression parser absorbs `..` so the call returns a
// RangeExpr that we then decompose into a RangeType.
func (p *Parser) parseInlineRangeType() *RangeType {
	start := p.advance().Span // consume "range"
	expr := p.parseExpr()
	if r, ok := expr.(*RangeExpr); ok {
		return &RangeType{Span: spanJoin(start, NodeSpan(r)), Low: r.Low, High: r.High}
	}
	p.errorf(NodeSpan(expr), "E1202", "expected '..' in range type")
	return &RangeType{Span: spanJoin(start, NodeSpan(expr)), Low: expr, High: expr}
}
