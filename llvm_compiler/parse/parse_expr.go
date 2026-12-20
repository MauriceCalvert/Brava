package parse

import (
	"reflect"
	"strings"

	"bravac/scan"
)

// bindPower is the operator precedence table for the Pratt parser. Higher
// values bind tighter. Values match chapter 3 §6 of the spec.
type bindPower int

const (
	bpNone   bindPower = 0
	bpOr     bindPower = 10 // or
	bpAnd    bindPower = 20 // and
	bpNot    bindPower = 25 // not (prefix)
	bpCmp    bindPower = 30 // == <> < > <= >= in
	bpRange  bindPower = 35 // ..
	bpConcat bindPower = 40 // &
	bpBor    bindPower = 42 // bor
	bpBxor   bindPower = 44 // bxor
	bpBand   bindPower = 46 // band
	bpShift  bindPower = 48 // shl, shr
	bpAdd    bindPower = 50 // + -
	bpMul    bindPower = 60 // * / mod
	bpPow    bindPower = 70 // **
	bpUnary  bindPower = 80 // - (unary), bnot (unary)
	bpCall   bindPower = 90 // f(...) x[i] x.y x? x?.y x'attr
)

// infixBP returns the binding power of the binary operator at this token,
// or bpNone if the token is not an infix operator the parser recognises in
// the current context.
func infixBP(k scan.TokenKind) bindPower {
	switch k {
	case scan.KW_OR, scan.KW_XOR, scan.KW_IMPLIES:
		return bpOr
	case scan.KW_AND:
		return bpAnd
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ, scan.KW_IN:
		return bpCmp
	case scan.SLASH_EQ:
		// `/=` is compound divide-assign, never inequality. It only
		// reaches an infix position when misused as a comparison
		// (`if a /= b`, `require a /= b`). Bind it at the comparison
		// tier so parseInfix can report a targeted diagnostic with a
		// clean span instead of a cryptic "expected TERM".
		return bpCmp
	case scan.DOTDOT:
		return bpRange
	case scan.AMP:
		return bpConcat
	case scan.KW_BOR:
		return bpBor
	case scan.KW_BXOR:
		return bpBxor
	case scan.KW_BAND:
		return bpBand
	case scan.KW_SHL, scan.KW_SHR:
		return bpShift
	case scan.PLUS, scan.MINUS:
		return bpAdd
	case scan.STAR, scan.SLASH, scan.KW_MOD:
		return bpMul
	case scan.STARSTAR:
		return bpPow
	case scan.LPAREN, scan.LBRACKET, scan.DOT, scan.QUESTION, scan.DOTQUESTION, scan.TICK:
		return bpCall
	}
	return bpNone
}

// parseExpr parses an expression of the lowest precedence (full expression).
func (p *Parser) parseExpr() Expr {
	return p.parsePratt(bpNone)
}

// parsePratt is the Pratt loop: parse one prefix, then keep absorbing
// infix operators of strictly higher binding power than minBP.
//
// Per R-01-STMT_BOUND-4, an infix operator may not begin a fresh
// physical line — the continuation must appear at the END of the
// previous line. If we look past a TERM and find an infix that would
// continue the current expression, the source has violated the rule
// and we emit E_TYPE.
func (p *Parser) parsePratt(minBP bindPower) Expr {
	lhs := p.parsePrefix()
	for {
		save := p.pos
		crossedTerm := false
		for p.tokens[p.pos].Kind == scan.TERM {
			crossedTerm = true
			p.pos++
		}
		op := p.tokens[p.pos]
		bp := infixBP(op.Kind)
		if !crossedTerm && p.toFollows() {
			// `x to U` (R-02-UNIT-9): only after a complete operand on
			// the same line; a `to` starting a line is a name.
			if bpTo <= minBP {
				p.pos = save
				break
			}
			lhs = p.parseTo(lhs)
			continue
		}
		if bp <= minBP {
			p.pos = save
			break
		}
		if crossedTerm && isLeadingContinuationOp(op.Kind) {
			p.errorf(op.Span, "E_STMT_LEADING_OP",
				"continuation operator must end the previous line, not start a new one (§1.8 R-01-STMT_BOUND-4)")
		}
		lhs = p.parseInfix(lhs, op, bp)
	}
	return lhs
}

// parsePrefix consumes the token at the head of an expression: a literal,
// a parenthesised expression, an identifier reference, or a unary operator.
func (p *Parser) parsePrefix() Expr {
	t := p.peek()
	switch t.Kind {
	case scan.INT:
		p.advance()
		return &IntLiteral{Span: t.Span, Text: t.Text}
	case scan.REAL:
		p.advance()
		return &RealLiteral{Span: t.Span, Text: t.Text}
	case scan.CHAR:
		p.advance()
		return &CharLiteral{Span: t.Span, Text: t.Text}
	case scan.STRING:
		p.advance()
		sl := &StringLiteral{
			Span:  t.Span,
			Text:  t.Text,
			IsFmt: len(t.Text) > 0 && t.Text[0] == 'f',
		}
		if sl.IsFmt {
			sl.Parts = p.parseFmtParts(sl.Text, false, sl.Span)
		}
		return sl
	case scan.TRISTR:
		p.advance()
		sl := &StringLiteral{
			Span:     t.Span,
			Text:     t.Text,
			IsTriple: true,
			IsFmt:    len(t.Text) > 0 && t.Text[0] == 'f',
		}
		if sl.IsFmt {
			sl.Parts = p.parseFmtParts(sl.Text, true, sl.Span)
		}
		return sl
	case scan.KW_TRUE:
		p.advance()
		return &BoolLit{Span: t.Span, Val: true}
	case scan.KW_FALSE:
		p.advance()
		return &BoolLit{Span: t.Span, Val: false}
	case scan.KW_NONE:
		p.advance()
		return &NoneLit{Span: t.Span}
	case scan.IDENT:
		if q := p.parseQuantifier(); q != nil {
			return q
		}
		id := p.parseIdent()
		return &IdentExpr{Span: id.Span, Name: id}
	case scan.KW_FROM, scan.KW_STEP, scan.KW_SPAWN, scan.KW_ASSERT,
		scan.KW_RESPOND, scan.KW_THEN, scan.KW_SELECT, scan.KW_WITH,
		scan.KW_GROUP, scan.KW_DO,
		scan.KW_BAND, scan.KW_BOR, scan.KW_BXOR, scan.KW_SHL, scan.KW_SHR:
		// A keyword used as an identifier expression. Common in
		// programs that name local variables `step`, `from`, etc.
		id := p.parseFlexIdent()
		return &IdentExpr{Span: id.Span, Name: id}
	case scan.LPAREN:
		p.advance()
		x := p.parseExpr()
		p.expect(scan.RPAREN)
		// Record that the inner expression was wrapped in parens, so
		// the rule pass can distinguish `(a and b) or c` from
		// `a and b or c` (R-01-OP_BOOL-2, R-09-MIX-1/-2).
		switch e := x.(type) {
		case *BinaryExpr:
			e.Parenthesised = true
		case *UnaryExpr:
			e.Parenthesised = true
		case *ToExpr:
			e.Parenthesised = true
		case *CallExpr:
			if e.Quant != "" {
				e.Parenthesised = true
			}
		}
		return x
	case scan.MINUS:
		p.advance()
		// `**` binds tighter than unary minus (§9 precedence table):
		// `-2 ** 2` is -(2 ** 2) = -4, so the operand absorbs `**`.
		x := p.parsePratt(bpMul)
		return &UnaryExpr{Span: spanJoin(t.Span, NodeSpan(x)), Op: scan.MINUS, X: x}
	case scan.KW_NOT:
		p.advance()
		x := p.parsePratt(bpNot)
		p.quantOperand(x)
		return &UnaryExpr{Span: spanJoin(t.Span, NodeSpan(x)), Op: scan.KW_NOT, X: x}
	case scan.KW_BNOT:
		p.advance()
		x := p.parsePratt(bpUnary)
		return &UnaryExpr{Span: spanJoin(t.Span, NodeSpan(x)), Op: scan.KW_BNOT, X: x}
	case scan.AT:
		// @x is a reference-typed expression form; for now we treat it
		// as a unary that the type-expression parser also handles. The
		// expression form is rare in source but appears in defaults.
		p.advance()
		x := p.parsePratt(bpUnary)
		return &UnaryExpr{Span: spanJoin(t.Span, NodeSpan(x)), Op: scan.AT, X: x}
	}
	// `if` and `case` are statements only (R-10-IF-2, R-10-CASE-2,
	// R-09-PREC-4). In expression position report one E_TYPE at the
	// keyword and skip the whole construct through its `end if` /
	// `end case`, so parsing resumes at the next statement of the same
	// body instead of cascading into top-level errors (finding #621).
	if t.Kind == scan.KW_IF || t.Kind == scan.KW_CASE {
		word := "if"
		if t.Kind == scan.KW_CASE {
			word = "case"
		}
		p.errorf(t.Span, "E_TYPE",
			"`%s` is a statement only; it has no expression form — assign in each branch of a `%s` statement instead", word, word)
		p.skipConstruct(t.Kind)
		return &BadExpr{Span: t.Span}
	}
	// A reserved keyword in expression position is R-01-RESERVED-2:
	// keyword tokens cannot occupy identifier slots. Surface the spec-
	// named code so the corpus's @expect-diagnostic E_LEX_RESERVED
	// tests classify as expected_diag.
	if t.Kind >= scan.KW_AND && t.Kind <= scan.KW_SHR {
		p.errorf(t.Span, "E_LEX_RESERVED", "reserved keyword %q cannot be used as an identifier", t.Text)
	} else {
		p.errorf(t.Span, "E_TYPE", "expected expression, got %s", t.Kind)
	}
	// Consume the offending token so the parser makes progress.
	p.advance()
	return &BadExpr{Span: t.Span}
}

// quantOperand reports a quantifier expression that is an operand of an
// operator without parentheses (R-09-QUANT-2): its body extends as far
// right as the expression goes, so `(all x in xs: p) and q` needs the
// parentheses to say where the body ends.
func (p *Parser) quantOperand(e Expr) {
	if c, ok := e.(*CallExpr); ok && c.Quant != "" && !c.Parenthesised {
		p.errorf(c.Span, "E_TYPE",
			"a quantifier `%s x in ...: ...` used as an operand needs parentheses (R-09-QUANT-2)",
			map[string]string{"all": "all", "some": "some"}[c.Quant])
	}
}

// parseQuantifier parses `all x in xs: body` / `some x in xs: body` when
// the cursor is at the contextual word `all` / `some` followed by an
// identifier and `in` (R-09-QUANT-1, R-01-CONTEXTUAL-1); otherwise it
// returns nil and consumes nothing, so a variable or function named `all`
// or `some` keeps working. The result is the query call
// `xs.from(x).all(body)` / `xs.from(x).any(body)` with Quant set.
func (p *Parser) parseQuantifier() Expr {
	t := p.peek()
	if t.Text != "all" && t.Text != "some" {
		return nil
	}
	if p.peek2().Kind != scan.IDENT || p.peekAt(2).Kind != scan.KW_IN {
		return nil
	}
	p.advance()
	bind := p.parseIdent()
	p.advance() // in
	src := p.parsePratt(bpCmp)
	p.expect(scan.COLON)
	body := p.parsePratt(bpNone)
	span := spanJoin(t.Span, NodeSpan(body))
	method := "all"
	if t.Text == "some" {
		method = "any"
	}
	from := &CallExpr{
		Span: span,
		Func: &MemberExpr{Span: span, Object: src, Member: Ident{Name: "from", Span: bind.Span}},
		Args: []Argument{{Span: bind.Span, Value: &IdentExpr{Span: bind.Span, Name: bind}}},
	}
	return &CallExpr{
		Span:  span,
		Func:  &MemberExpr{Span: span, Object: from, Member: Ident{Name: method, Span: t.Span}},
		Args:  []Argument{{Span: NodeSpan(body), Value: body}},
		Quant: t.Text,
	}
}

// parseInfix consumes the operator at op and parses the right-hand side
// with the appropriate precedence.
func (p *Parser) parseInfix(lhs Expr, op scan.Token, bp bindPower) Expr {
	p.advance()
	switch op.Kind {
	case scan.PLUS, scan.MINUS, scan.STAR, scan.SLASH, scan.STARSTAR, scan.KW_MOD,
		scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ,
		scan.KW_AND, scan.KW_OR, scan.KW_XOR, scan.KW_IN,
		scan.KW_BAND, scan.KW_BOR, scan.KW_BXOR, scan.KW_SHL, scan.KW_SHR:
		rhs := p.parsePratt(bp)
		p.quantOperand(lhs)
		p.quantOperand(rhs)
		return &BinaryExpr{Span: spanJoin(NodeSpan(lhs), NodeSpan(rhs)), Op: op.Kind, Left: lhs, Right: rhs}
	case scan.KW_IMPLIES:
		// `a implies b` is `(not a) or b` (R-09-IMPLIES-1): the
		// synthesised `not` is parenthesised so the mixing rule
		// (R-09-MIX-2) never reads it as a written `not`.
		rhs := p.parsePratt(bp)
		p.quantOperand(lhs)
		p.quantOperand(rhs)
		neg := &UnaryExpr{Span: NodeSpan(lhs), Op: scan.KW_NOT, X: lhs, Parenthesised: true}
		return &BinaryExpr{Span: spanJoin(NodeSpan(lhs), NodeSpan(rhs)), Op: scan.KW_OR, Left: neg, Right: rhs, Implies: true}
	case scan.SLASH_EQ:
		// `/=` is the compound divide-assign operator, not inequality.
		// Brava spells inequality `<>`. Reject the Ada/C-style misuse
		// with a targeted diagnostic, then recover by treating the site
		// as `<>` (SLASHEQ) so the rest of the expression still parses.
		p.errorf(op.Span, "E_NEQ_OPERATOR",
			"`/=` is not an operator of Brava: inequality is `<>` (R-01-NEQ-1)")
		rhs := p.parsePratt(bp)
		return &BinaryExpr{Span: spanJoin(NodeSpan(lhs), NodeSpan(rhs)), Op: scan.SLASHEQ, Left: lhs, Right: rhs}
	case scan.AMP:
		rhs := p.parsePratt(bp)
		return &ConcatExpr{Span: spanJoin(NodeSpan(lhs), NodeSpan(rhs)), Left: lhs, Right: rhs}
	case scan.DOTDOT:
		rhs := p.parsePratt(bp)
		return &RangeExpr{Span: spanJoin(NodeSpan(lhs), NodeSpan(rhs)), Low: lhs, High: rhs}
	case scan.DOT:
		// Member name may be a keyword used as an identifier
		// (`x.next`, `x.from`, etc.).
		mem := p.parseFlexIdent()
		return &MemberExpr{Span: spanJoin(NodeSpan(lhs), mem.Span), Object: lhs, Member: mem}
	case scan.LBRACKET:
		idx := p.parseExpr()
		end := p.expect(scan.RBRACKET).Span
		return &IndexExpr{Span: spanJoin(NodeSpan(lhs), end), Array: lhs, Index: idx}
	case scan.LPAREN:
		// Plain positional call. Named args and the `mutable` loan
		// qualifier on arguments are parsed in parseCallArgs.
		args := p.parseCallArgs()
		end := p.expect(scan.RPAREN).Span
		span := spanJoin(NodeSpan(lhs), end)
		if ix := sliceOrAt(span, lhs, args); ix != nil {
			return ix
		}
		mapLiteralNameKeys(lhs, args)
		return &CallExpr{Span: span, Func: lhs, Args: args}
	case scan.QUESTION:
		return &ExistenceExpr{Span: spanJoin(NodeSpan(lhs), op.Span), X: lhs}
	case scan.DOTQUESTION:
		mem := p.parseIdent()
		return &SafeNavExpr{Span: spanJoin(NodeSpan(lhs), mem.Span), Object: lhs, Member: mem}
	case scan.TICK:
		// `T'try(x)` (R-02-ATTR-12): the attribute name `try` is the
		// keyword token; after a tick it can only be the attribute.
		if tok := p.peek(); tok.Kind == scan.KW_TRY {
			p.advance()
			attr := Ident{Name: "try", Span: tok.Span}
			return &AttrExpr{Span: spanJoin(NodeSpan(lhs), attr.Span), X: lhs, Attr: attr}
		}
		attr := p.parseIdent()
		return &AttrExpr{Span: spanJoin(NodeSpan(lhs), attr.Span), X: lhs, Attr: attr}
	}
	// infixBP guarantees we never reach here for the operators it knows.
	// If a future caller adds an operator without a handler we want to
	// fail loudly in tests rather than silently dropping it.
	p.errorf(op.Span, "E1101", "internal: unhandled infix operator %s", op.Kind)
	return lhs
}

// parseCallArgs parses a comma-separated argument list up to (but not
// including) the closing RPAREN. The empty list is allowed. Named
// arguments take the form `name = expr`; the name is either an
// identifier or (in collection literals) a string literal. Multi-line
// argument lists are supported via skipTerms at every separator.
func (p *Parser) parseCallArgs() []Argument {
	p.skipTerms()
	if p.peek().Kind == scan.RPAREN {
		return nil
	}
	var args []Argument
	for {
		arg := Argument{}
		// Leading `mutable` marks an in/out loan argument (§0.3.1
		// R-00-MUTABLE-15): the caller hands a `mutable` local to a
		// `mutable` parameter, made explicit at the call site. Applies
		// to positional and named arguments, so it is consumed before
		// the name/key forms below.
		if p.peek().Kind == scan.KW_MUTABLE {
			p.advance()
			arg.Mutable = true
		}
		// `from template` marks a copy-with-changes construction
		// (R-04-TEMPLATE-1) when an expression follows it: `from = x` /
		// `from: x` stay a named argument called `from`, and `f(a, from)`
		// passes a variable named `from`. A `from` that is not first is
		// marked too, so the checker can report it (E_FUNCTION_FORM).
		if p.peek().Kind == scan.KW_FROM {
			switch p.peek2().Kind {
			case scan.EQ, scan.COLON, scan.COMMA, scan.RPAREN:
			default:
				p.advance()
				arg.From = true
			}
		}
		// Named arg: NAME EQ expr  OR  NAME COLON expr (the latter
		// form is used for constructor calls like `Duration(total_ms:
		// n * MS_PER_DAY)`). NAME can be an IDENT or a keyword that
		// is also used as an identifier elsewhere in the program
		// (`from`, `with`, etc.).
		isName := p.peek().Kind == scan.IDENT || isKeywordIdentish(p.peek().Kind)
		if isName && (p.peek2().Kind == scan.EQ || p.peek2().Kind == scan.COLON) {
			name := p.parseFlexIdent()
			p.advance() // EQ or COLON
			arg.Name = name
		} else if p.peek().Kind == scan.STRING && p.peek2().Kind == scan.EQ && strings.HasPrefix(p.peek().Text, "\"") {
			// String-keyed arg in a Map literal:
			// `Map("key" = value, ...)`. We treat the
			// quoted text as the argument name. (An f-string key,
			// `Map(f"k{i}" = v)`, is a computed key: an expression,
			// KeyExpr below, never its source text.)
			tok := p.advance()
			text := tok.Text
			if len(text) >= 2 && text[0] == '"' && text[len(text)-1] == '"' {
				text = text[1 : len(text)-1]
			}
			arg.Name = Ident{Name: text, Span: tok.Span}
			arg.KeyText = true // finding #318: "" is a legal key
			arg.KeyString = true
			p.advance() // EQ
		} else if (p.peek().Kind == scan.INT || p.peek().Kind == scan.REAL) && p.peek2().Kind == scan.EQ {
			// Numeric-keyed arg in a Map literal:
			// `Map(1 = "high")`. The raw token text is the
			// argument name (the type checker reads the literal
			// back when assembling the map).
			tok := p.advance()
			arg.Name = Ident{Name: tok.Text, Span: tok.Span}
			arg.KeyText = true
			p.advance() // EQ
		}
		arg.Value = p.parseExpr()
		// Map-literal kv with a composite key: the parsed expression
		// is the key and a `= value` follows. Examples:
		//   Map(Cell(row=0, col=0) = 1)
		//   Map(x.y = 2)
		if p.peek().Kind == scan.EQ && arg.Name.Name == "" {
			p.advance() // consume `=`
			arg.KeyExpr = arg.Value
			arg.Value = p.parseExpr()
		}
		arg.Span = NodeSpan(arg.Value)
		args = append(args, arg)
		p.skipTerms()
		if !p.eat(scan.COMMA) {
			break
		}
		p.skipTerms()
	}
	return args
}

// parseFmtParts splits an f-string's body into alternating literal
// and expression parts. The body is the full token text minus the
// leading `f` prefix and the surrounding quotes (or triple quotes).
//
// An expression inside an f-string is delimited by `{` and `}`; a
// literal `{` is written as `{{` and a literal `}` as `}}`. The
// expression text is re-parsed as a Brava expression via a nested
// Parse call. Format specifiers after a `:` inside the braces are
// accepted and discarded for now; the type checker can wire them up
// later.
func (p *Parser) parseFmtParts(raw string, triple bool, anchor Span) []FmtPart {
	// Strip the f prefix and delimiters. bodyStart is the byte offset
	// of body[0] within raw.
	body := raw
	bodyStart := 0
	if len(body) > 0 && body[0] == 'f' {
		body = body[1:]
		bodyStart = 1
	}
	// off maps a byte of body to its offset past bodyStart in raw; nil
	// means the identity (a body that was not rewritten).
	var off []int
	if triple {
		if len(body) >= 6 &&
			body[0] == '"' && body[1] == '"' && body[2] == '"' &&
			body[len(body)-1] == '"' && body[len(body)-2] == '"' && body[len(body)-3] == '"' {
			body = body[3 : len(body)-3]
			bodyStart += 3
			// R-03-MULTI-9: f"""...""" is normalised like """...""" (the
			// baseline indent, the opening and closing newline, LF line
			// breaks: R-03-MULTI-4/-6/-7) before it is split; the offset
			// map keeps interpolation spans on their source (finding #1472).
			body, off = NormaliseTripleBodyMap(body)
		}
	} else {
		if len(body) >= 2 && body[0] == '"' && body[len(body)-1] == '"' {
			body = body[1 : len(body)-1]
			bodyStart++
		}
	}
	// The token text is the source slice at anchor, so a body offset
	// maps 1:1 onto a file offset. When it is not (a synthesised
	// literal), interpolation spans collapse onto the literal itself.
	textIsSource := p.src != nil && anchor.Start >= 0 && anchor.Start <= anchor.End &&
		anchor.End <= len(p.src) && string(p.src[anchor.Start:anchor.End]) == raw
	var parts []FmtPart
	var lit []byte
	for i := 0; i < len(body); {
		c := body[i]
		// Doubled-quote escape (ordinary and triple-quoted: R-03-MULTI-8).
		if c == '"' && i+1 < len(body) && body[i+1] == '"' {
			lit = append(lit, '"')
			i += 2
			continue
		}
		// Literal { escape.
		if c == '{' && i+1 < len(body) && body[i+1] == '{' {
			lit = append(lit, '{')
			i += 2
			continue
		}
		if c == '}' && i+1 < len(body) && body[i+1] == '}' {
			lit = append(lit, '}')
			i += 2
			continue
		}
		if c == '{' {
			// Flush any pending literal.
			if len(lit) > 0 {
				parts = append(parts, FmtPart{Text: string(lit)})
				lit = lit[:0]
			}
			// Find the matching closing brace. Expressions cannot
			// contain raw `{` or `}` in this simplified parser — a
			// format spec starts with `:` and may not contain `}`.
			j := i + 1
			depth := 1
			for j < len(body) && depth > 0 {
				if body[j] == '{' {
					depth++
				}
				if body[j] == '}' {
					depth--
					if depth == 0 {
						break
					}
				}
				j++
			}
			if j >= len(body) {
				// Unterminated — treat the rest as a literal.
				lit = append(lit, body[i:]...)
				break
			}
			exprText := body[i+1 : j]
			// R-03-FSTR-3: there is no format specifier syntax. A
			// `{x:.2}` (any text after a top-level `:`) is
			// E_FSTR_GRAMMAR; fewer digits are a named rounding,
			// `fixed(x, places, mode)` (§17.5). The expression before
			// the colon is still parsed, so it is checked as usual.
			if colon := indexByteIgnoringQuotes(exprText, ':'); colon >= 0 {
				p.errorf(anchor, "E_FSTR_GRAMMAR",
					"format specifier %q in f-string interpolation; f-strings have no specifiers, write fixed(x, places, mode) for fixed places (R-03-FSTR-3)",
					":"+exprText[colon+1:])
				exprText = exprText[:colon]
			}
			// F-string grammar (R-03-FSTR_GRAM-2): statement forms —
			// in particular assignment — are forbidden inside `{...}`.
			// Detect a top-level `=` that is not part of `==`/`<=`/
			// `>=`/`/=`/`:=` and not inside parens.
			if hasTopLevelAssign(exprText) {
				p.errorf(anchor, "E_FSTR_GRAMMAR",
					"statement form inside f-string interpolation: %q", exprText)
			}
			exprNode := parseExprString(exprText)
			// Rebase the snippet's spans (relative to the wrapper
			// parseExprString builds) onto the file, so a diagnostic on
			// an interpolated sub-expression points into the f-string
			// rather than at the top of the file (finding #607).
			if textIsSource {
				exprAt := i + 1
				if off != nil {
					exprAt = off[exprAt]
				}
				rebaseSpans(exprNode, anchor.Start+bodyStart+exprAt-len(fmtWrapPrefix), -1)
			} else {
				rebaseSpans(exprNode, 0, anchor.Start)
			}
			parts = append(parts, FmtPart{IsExpr: true, Expr: exprNode})
			i = j + 1
			continue
		}
		lit = append(lit, c)
		i++
	}
	if len(lit) > 0 {
		parts = append(parts, FmtPart{Text: string(lit)})
	}
	return parts
}

// fmtWrapPrefix is the declaration parseExprString wraps a snippet in;
// snippet offset k sits at wrapped offset len(fmtWrapPrefix)+k.
const fmtWrapPrefix = "X: Integer = "

// rebaseSpans walks an AST subtree and moves every non-empty Span: with
// at < 0 it adds delta; otherwise it sets the span to the point at.
func rebaseSpans(n any, delta, at int) {
	spanT := reflect.TypeOf(Span{})
	seen := map[uintptr]bool{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Pointer:
			if v.IsNil() || seen[v.Pointer()] {
				return
			}
			seen[v.Pointer()] = true
			walk(v.Elem())
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		case reflect.Slice, reflect.Array:
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Struct:
			if v.Type() == spanT {
				sp := v.Interface().(Span)
				if !v.CanSet() || sp == (Span{}) {
					return
				}
				if at < 0 {
					sp.Start += delta
					sp.End += delta
				} else {
					sp = Span{Start: at, End: at}
				}
				v.Set(reflect.ValueOf(sp))
				return
			}
			for i := 0; i < v.NumField(); i++ {
				walk(v.Field(i))
			}
		}
	}
	walk(reflect.ValueOf(n))
}

// parseExprString re-parses a snippet as a Brava expression and
// returns the AST. Any diagnostics are discarded because the
// surrounding f-string already reported location context; a
// broken subexpression degrades to a BadExpr.
func parseExprString(src string) Expr {
	// We wrap the snippet in a const decl so the main parser's
	// top-level dispatcher can reach it.
	wrapped := fmtWrapPrefix + src + "\n"
	f, _ := Parse([]byte(wrapped), "<fmt>")
	if len(f.Decls) == 0 {
		return &BadExpr{}
	}
	if c, ok := f.Decls[0].(*ConstDecl); ok && c.Init != nil {
		return c.Init
	}
	return &BadExpr{}
}

// hasTopLevelAssign reports whether s contains a top-level `=` that
// is not part of a compound operator (`==`, `<=`, `>=`, `/=`, `:=`)
// and not inside parentheses. Used to detect statement-form
// assignment inside an f-string interpolation, which §3.4.1
// disallows.
func hasTopLevelAssign(s string) bool {
	depth := 0
	inQuote := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '"' {
			inQuote = !inQuote
			continue
		}
		if inQuote {
			continue
		}
		switch c {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			depth--
		case '=':
			if depth != 0 {
				continue
			}
			// Compound right side: `==`.
			if i+1 < len(s) && s[i+1] == '=' {
				i++
				continue
			}
			// Compound left side: `<=` `>=` `/=` `!=` `:=`.
			if i > 0 {
				switch s[i-1] {
				case '<', '>', '/', '!', ':':
					continue
				}
			}
			return true
		}
	}
	return false
}

// indexByteIgnoringQuotes finds the first occurrence of c at the top
// level of s, ignoring occurrences inside quoted strings. Used so
// `"a:b"` inside a format spec is not treated as a format-spec delimiter.
func indexByteIgnoringQuotes(s string, c byte) int {
	inQuote := false
	for i := 0; i < len(s); i++ {
		if s[i] == '"' {
			inQuote = !inQuote
			continue
		}
		if !inQuote && s[i] == c {
			return i
		}
	}
	return -1
}

// spanJoin returns the smallest span covering both inputs. It is the
// central helper for building parent-node spans from child-node spans.
// A zero-value span (Start==End==0) is treated as "no information" so it
// does not pollute the result.
func spanJoin(a, b Span) Span {
	if (a == Span{}) {
		return b
	}
	if (b == Span{}) {
		return a
	}
	out := a
	if b.Start < out.Start {
		out.Start = b.Start
	}
	if b.End > out.End {
		out.End = b.End
	}
	return out
}

// sliceOrAt desugars the eager `slice(xs, a..b)` (R-09-IDX-12) and the
// lazy selection `xs.at(keys)` (R-09-IDX-13) to an IndexExpr marked with
// its form, so they share the range / gather lowering that `[]` once
// had; a written `xs[...]` takes one index or key (R-09-IDX-1). nil when
// the call is neither shape.
func sliceOrAt(span Span, fn Expr, args []Argument) *IndexExpr {
	positional := func(n int) bool {
		if len(args) != n {
			return false
		}
		for _, a := range args {
			if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil || a.KeyText {
				return false
			}
		}
		return true
	}
	switch f := fn.(type) {
	case *IdentExpr:
		if f.Name.Name == "slice" && positional(2) {
			return &IndexExpr{Span: span, Array: args[0].Value, Index: args[1].Value, Via: "slice"}
		}
		// `slice(m, lo, hi)` of a Set or Map takes two keys of the key
		// type, inclusive (R-09-IDX-12, finding #1312); the bounds are held
		// as the RangeExpr the key-range lowering already reads.
		if f.Name.Name == "slice" && positional(3) {
			return &IndexExpr{Span: span, Array: args[0].Value, Via: "slice", KeyPair: true,
				Index: &RangeExpr{Span: span, Low: args[1].Value, High: args[2].Value}}
		}
	case *MemberExpr:
		if f.Member.Name == "at" && positional(1) {
			return &IndexExpr{Span: span, Array: f.Object, Index: args[0].Value, Via: "at"}
		}
	}
	return nil
}

// skipConstruct consumes an `if` / `case` construct (opener kw at the
// cursor) through its matching `end if` / `end case`, counting nested
// openers of the same kind; it stops at EOF.
func (p *Parser) skipConstruct(kw scan.TokenKind) {
	depth := 0
	prevEnd := false
	for p.peek().Kind != scan.EOF {
		tk := p.peek().Kind
		if tk == scan.KW_END && p.peek2().Kind == kw {
			p.advance()
			p.advance()
			depth--
			if depth <= 0 {
				return
			}
			prevEnd = false
			continue
		}
		if tk == kw && !prevEnd {
			depth++
		}
		prevEnd = tk == scan.KW_END
		p.advance()
	}
}

// mapLiteralNameKeys rewrites each `name = value` pair of a Map literal
// (`Map(alice = 30)`) into a key-value pair whose key is the expression
// `name` (R-07-LIT-7: the key is the value of `alice`, decided by name
// lookup, not a named argument). Finding #1147: the name was kept as the
// argument's name and stored as its text. A quoted or numeric key
// (KeyText) stays the literal it is. `Map` and `BoundedMap` are universe
// names that no declaration may shadow, so the callee's spelling decides.
func mapLiteralNameKeys(fn Expr, args []Argument) {
	id, ok := fn.(*IdentExpr)
	if !ok || (id.Name.Name != "Map" && id.Name.Name != "BoundedMap") {
		return
	}
	for i := range args {
		a := &args[i]
		if a.Name.Name == "" || a.KeyText || a.KeyExpr != nil {
			continue
		}
		a.KeyExpr = &IdentExpr{Span: a.Name.Span, Name: a.Name}
		a.Name = Ident{}
	}
}
