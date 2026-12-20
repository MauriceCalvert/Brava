package parse

import "bravac/scan"

// parseBlock parses a sequence of statements terminated by a structural
// keyword (`end`, `else`, `elsif`, `when`) or by EOF. The terminator is
// left for the caller to consume. A nil block is never returned; an
// empty block has Stmts == nil.
func (p *Parser) parseBlock() *Block {
	startSpan := p.peek().Span
	var stmts []Stmt
	for {
		p.skipTerms()
		k := p.peek().Kind
		if k == scan.EOF || k == scan.KW_END || k == scan.KW_ELSE ||
			k == scan.KW_ELSIF || k == scan.KW_WHEN {
			break
		}
		if isLeadingContinuationOp(k) {
			t := p.peek()
			p.errorf(t.Span, "E_STMT_LEADING_OP",
				"continuation operator must end the previous line, not start a new one (§1.8 R-01-STMT_BOUND-4)")
			p.advance()
			continue
		}
		startPos := p.pos
		s := p.parseStmt()
		if s != nil {
			stmts = append(stmts, s)
		}
		if p.pos == startPos {
			p.advance()
		}
	}
	end := startSpan
	if len(stmts) > 0 {
		end = NodeSpan(stmts[len(stmts)-1])
	}
	return &Block{Span: spanJoin(startSpan, end), Stmts: stmts}
}

// parseEndBlock parses a block that only `end` closes (a function or
// constructor body, a loop, `spawn`, an `else` arm). A `when`, `else` or
// `elsif` there belongs to no enclosing `case` / `if`: report it once,
// skip its line and keep parsing the same body, rather than ending the
// body early and cascading into top-level errors (finding #621).
func (p *Parser) parseEndBlock() *Block {
	b := p.parseBlock()
	for {
		t := p.peek()
		if t.Kind != scan.KW_WHEN && t.Kind != scan.KW_ELSE && t.Kind != scan.KW_ELSIF {
			return b
		}
		owner := "a `case` statement"
		if t.Kind != scan.KW_WHEN {
			owner = "an `if` statement"
		}
		p.errorf(t.Span, "E1000", "`%s` outside %s", t.Text, owner)
		for k := p.peek().Kind; k != scan.TERM && k != scan.EOF; k = p.peek().Kind {
			p.advance()
		}
		more := p.parseBlock()
		b.Stmts = append(b.Stmts, more.Stmts...)
		if len(more.Stmts) > 0 {
			b.Span = spanJoin(b.Span, more.Span)
		}
	}
}

// isLeadingContinuationOp reports whether tok kind is a binary
// operator that may only appear at the end of the previous line as a
// continuation token, never as the first token of a fresh statement.
// `-` is excluded because it doubles as the unary negation operator
// at statement start.
func isLeadingContinuationOp(k scan.TokenKind) bool {
	switch k {
	case scan.PLUS, scan.STAR, scan.SLASH, scan.STARSTAR, scan.AMP:
		return true
	}
	return false
}

// parseStmt parses one statement and consumes its terminating TERM.
// Returns nil only on a syntactic disaster the synchroniser couldn't
// recover from.
func (p *Parser) parseStmt() Stmt {
	t := p.peek()
	switch t.Kind {
	case scan.KW_IF:
		return p.parseIf()
	case scan.KW_WHILE:
		return p.parseWhile()
	case scan.KW_FOR:
		return p.parseFor()
	case scan.KW_RETURN:
		return p.parseReturn()
	case scan.KW_YIELD:
		return p.parseYield()
	case scan.KW_PANIC:
		return p.parsePanic()
	case scan.KW_ASSERT:
		return p.parseAssert()
	case scan.KW_EXIT:
		return p.parseExitWhen()
	case scan.KW_CASE:
		return p.parseCase()
	case scan.KW_TRY:
		return p.parseTry()
	case scan.KW_WITH:
		return p.parseWith()
	case scan.KW_SPAWN:
		return p.parseSpawn()
	case scan.KW_SELECT:
		return p.parseSelect()
	case scan.KW_MUTABLE:
		return p.parseMutableVarStmt()
	case scan.KW_FUNCTION:
		// §11.6 nested function (R-11-NEST-1).
		fd := p.parseFunctionDecl()
		if fd == nil {
			return nil
		}
		return &NestedFuncStmt{Span: fd.Span, Decl: fd}
	case scan.IDENT:
		// R-10-GOTO-1: `goto` is not a Brava keyword (so the scanner emits
		// IDENT) but the spec rejects any use of it. Surface the spec-named
		// code before falling through to the generic statement parser.
		if p.isNextLoopControl() {
			return p.parseNextWhen()
		}
		if t.Text == "goto" {
			p.errorf(t.Span, "E_GOTO_FORBIDDEN",
				"`goto` is not part of Brava; use exit when / next when / structured control flow")
		}
		// Could be a typed var decl (name: Type = expr) or an
		// expression statement / assignment.
		if p.peek2().Kind == scan.COLON {
			return p.parseTypedVarStmt()
		}
		return p.parseExprOrAssign()
	}
	// Identish keywords (`step = ...`, `from = ...`) reach here as
	// the leading token of an assignment or expression statement.
	if isKeywordIdentish(t.Kind) {
		if p.peek2().Kind == scan.COLON {
			return p.parseTypedVarStmt()
		}
		return p.parseExprOrAssign()
	}
	// Anything else: try expression-or-assign which will report an error
	// and synchronise if there's nothing to parse.
	return p.parseExprOrAssign()
}

// parseExprOrAssign parses a statement that begins with an expression. The
// trailing operator (=, +=, ..., or none) determines the statement kind.
//
// We parse a "designator" first — a primary expression with only call,
// member, index and similar postfix operators. After the designator we
// look at the next token: if it is an assignment operator (including
// `/=`, the compound divide-assign — SLASH_EQ), the statement is an
// assignment; otherwise we feed the designator back through the Pratt
// loop to grow it into a full expression for an ExprStmt.
func (p *Parser) parseExprOrAssign() Stmt {
	startSpan := p.peek().Span
	startPos := p.pos
	lhs := p.parseDesignator()
	switch p.peek().Kind {
	case scan.EQ:
		p.advance()
		rhs := p.parseExpr()
		p.expect(scan.TERM)
		return &NameBindStmt{Span: spanJoin(startSpan, NodeSpan(rhs)), LHS: lhs, RHS: rhs}
	case scan.PLUS_EQ, scan.MINUS_EQ, scan.STAR_EQ, scan.STARSTAR_EQ, scan.AMP_EQ:
		// R-01-OP_COMPOUND-6: `target op= e` is exactly the plain
		// assignment `target = target op (e)`, so it is desugared here and
		// checked and lowered as that long form, with no rules of its own.
		// The target is parsed a second time from its tokens so the read
		// operand is a node of its own (the assignment target and the
		// operand are distinct AST nodes, as in the long form).
		op := p.advance()
		afterOp := p.pos
		p.pos = startPos
		operand := p.parseDesignator()
		p.pos = afterOp
		rhs := p.parseExpr()
		p.expect(scan.TERM)
		if b, ok := rhs.(*BinaryExpr); ok {
			b.Parenthesised = true // `x *= a + b` is `x = x * (a + b)`
		}
		span := spanJoin(NodeSpan(operand), NodeSpan(rhs))
		var long Expr
		if op.Kind == scan.AMP_EQ {
			long = &ConcatExpr{Span: span, Left: operand, Right: rhs}
		} else {
			long = &BinaryExpr{Span: span, Op: compoundBinaryOp(op.Kind), Left: operand, Right: rhs}
		}
		return &NameBindStmt{Span: spanJoin(startSpan, NodeSpan(rhs)), LHS: lhs, RHS: long}
	case scan.SLASH_EQ, scan.BAND_EQ, scan.BOR_EQ, scan.BXOR_EQ, scan.SHL_EQ, scan.SHR_EQ:
		op := p.advance()
		opKind := op.Kind
		if opKind == scan.SLASH_EQ {
			// R-01-NEQ-1: `/=` has one meaning in every position — the
			// rejected inequality — so `x /= y` is not a divide-assign.
			p.errorf(op.Span, "E_NEQ_OPERATOR",
				"`/=` is not an operator of Brava: inequality is `<>`, and there is no compound divide-assign; write `x = x / y` (R-01-NEQ-1)")
		}
		rhs := p.parseExpr()
		p.expect(scan.TERM)
		return &CompoundAssignStmt{
			Span: spanJoin(startSpan, NodeSpan(rhs)),
			LHS:  lhs, Op: opKind, RHS: rhs,
		}
	case scan.COMMA:
		// Destructure: name, name = expr
		var names []Ident
		if id, ok := lhs.(*IdentExpr); ok {
			names = append(names, id.Name)
		} else {
			p.errorf(NodeSpan(lhs), "E1300", "destructure target must be an identifier")
		}
		return p.parseDestructureTail(startSpan, names, []TypeExpr{nil})
	}
	// Not an assignment: continue the Pratt loop to extend the designator
	// into a full expression.
	expr := p.continuePratt(lhs, bpNone)
	p.expect(scan.TERM)
	return &ExprStmt{Span: spanJoin(startSpan, NodeSpan(expr)), Expr: expr}
}

// compoundBinaryOp maps an arithmetic compound-assignment token to the
// binary operator of its long form (R-01-OP_COMPOUND-6); `&=` builds a
// ConcatExpr instead.
func compoundBinaryOp(k scan.TokenKind) scan.TokenKind {
	switch k {
	case scan.PLUS_EQ:
		return scan.PLUS
	case scan.MINUS_EQ:
		return scan.MINUS
	case scan.STAR_EQ:
		return scan.STAR
	}
	return scan.STARSTAR
}

// parseDesignator parses a primary expression with only postfix call,
// member, index, safe-nav, existence, and attribute operators applied. It
// stops at any infix arithmetic, comparison, or logical operator. The
// result is suitable as either an assignment target or as the LHS of a
// continued Pratt parse for an ExprStmt.
func (p *Parser) parseDesignator() Expr {
	lhs := p.parsePrefix()
	for {
		op := p.peek()
		switch op.Kind {
		case scan.LPAREN, scan.LBRACKET, scan.DOT,
			scan.QUESTION, scan.DOTQUESTION, scan.TICK:
			lhs = p.parseInfix(lhs, op, bpCall)
			continue
		}
		return lhs
	}
}

// continuePratt resumes the Pratt loop on an already-parsed lhs. It is
// used by parseExprOrAssign to extend a designator into a full expression
// when no assignment operator follows.
func (p *Parser) continuePratt(lhs Expr, minBP bindPower) Expr {
	for {
		op := p.peek()
		bp := infixBP(op.Kind)
		if bp <= minBP {
			break
		}
		lhs = p.parseInfix(lhs, op, bp)
	}
	return lhs
}

// parseDestructureTail parses the rest of a destructure after its first
// target: `, target ... = expr`, where each target is `name` (assigns, or
// binds on first use) or `name: Type` (declares, finding #455 — the
// declaring form `q: T, r: T = f()`; targets may mix the two).
func (p *Parser) parseDestructureTail(start Span, names []Ident, types []TypeExpr) Stmt {
	for p.peek().Kind == scan.COMMA {
		p.advance()
		names = append(names, p.parseFlexIdent())
		var t TypeExpr
		if p.peek().Kind == scan.COLON {
			p.advance()
			t = p.parseTypeExpr()
		}
		types = append(types, t)
	}
	p.expect(scan.EQ)
	rhs := p.parseExpr()
	p.expect(scan.TERM)
	return &DestructureStmt{Span: spanJoin(start, NodeSpan(rhs)), Names: names, Types: types, RHS: rhs}
}

// parseTypedVarStmt parses `name: Type [= expr]` as a local declaration.
// The name may be a keyword used as an identifier. The `=` may sit on a
// continuation line, so we skip TERMs before looking for it. The
// trailing TERM is optional because the initialiser may end in a token
// that does not trigger TERM insertion.
func (p *Parser) parseTypedVarStmt() Stmt {
	name := p.parseFlexIdent()
	p.expect(scan.COLON)
	typ := p.parseTypeExpr()
	if p.peek().Kind == scan.COMMA {
		// `q: T, r: T = f()` — a declaring destructure (finding #455).
		return p.parseDestructureTail(name.Span, []Ident{name}, []TypeExpr{typ})
	}
	var init Expr
	end := NodeSpan(typ)
	save := p.pos
	for p.tokens[p.pos].Kind == scan.TERM {
		p.pos++
	}
	if p.tokens[p.pos].Kind == scan.EQ {
		p.pos++
		init = p.parseExpr()
		end = NodeSpan(init)
	} else {
		p.pos = save
	}
	p.eat(scan.TERM)
	return &TypedVarDecl{Span: spanJoin(name.Span, end), Name: name, Typ: typ, Init: init}
}

// parseMutableVarStmt parses `mutable name: Type [= expr]`. The `=` may
// sit on a continuation line; the trailing TERM is optional.
func (p *Parser) parseMutableVarStmt() Stmt {
	start := p.expect(scan.KW_MUTABLE).Span
	name := p.parseFlexIdent()
	p.expect(scan.COLON)
	typ := p.parseTypeExpr()
	var init Expr
	end := NodeSpan(typ)
	save := p.pos
	for p.tokens[p.pos].Kind == scan.TERM {
		p.pos++
	}
	if p.tokens[p.pos].Kind == scan.EQ {
		p.pos++
		init = p.parseExpr()
		end = NodeSpan(init)
	} else {
		p.pos = save
	}
	p.eat(scan.TERM)
	return &MutableVarDecl{Span: spanJoin(start, end), Name: name, Typ: typ, Init: init}
}

// parseIf parses:
//
//	if cond then
//	    body
//	[elsif cond then body]*
//	[else body]
//	end if
func (p *Parser) parseIf() Stmt {
	start := p.expect(scan.KW_IF).Span
	cond := p.parseExpr()
	then := p.parseBlock()
	var elsifs []ElsifClause
	for p.peek().Kind == scan.KW_ELSIF {
		clauseStart := p.advance().Span
		econd := p.parseExpr()
		ebody := p.parseBlock()
		elsifs = append(elsifs, ElsifClause{
			Span: spanJoin(clauseStart, ebody.Span),
			Cond: econd, Body: ebody,
		})
	}
	var elseBlock *Block
	if p.eat(scan.KW_ELSE) {
		elseBlock = p.parseEndBlock()
	}
	p.expect(scan.KW_END)
	endSpan := p.expect(scan.KW_IF).Span
	p.eat(scan.TERM)
	return &IfStmt{
		Span: spanJoin(start, endSpan),
		Cond: cond, Then: then, Elsifs: elsifs, Else: elseBlock,
	}
}

// parseWhile parses `while cond body end while`.
func (p *Parser) parseWhile() Stmt {
	start := p.expect(scan.KW_WHILE).Span
	cond := p.parseExpr()
	invs := p.parseLoopInvariants()
	body := p.parseEndBlock()
	p.expect(scan.KW_END)
	endSpan := p.expect(scan.KW_WHILE).Span
	p.eat(scan.TERM)
	return &WhileStmt{Span: spanJoin(start, endSpan), Cond: cond, Invariants: invs, Body: body}
}

// parseLoopInvariants parses the `{ 'invariant' expr }` clauses of a loop
// header (R-10-INVARIANT-2). `invariant` is contextual (R-01-CONTEXTUAL-1):
// on the header line it always opens a clause; at the start of a following
// line it does when the next token begins an expression that is not a
// statement's continuation (an identifier, a literal or `not`), so a body
// statement `invariant = 3` keeps its meaning.
func (p *Parser) parseLoopInvariants() []Expr {
	var invs []Expr
	for {
		t := p.peek()
		switch {
		case t.Kind == scan.IDENT && t.Text == "invariant" && p.peek2().Kind != scan.TERM && p.peek2().Kind != scan.EOF:
			p.advance()
		case t.Kind == scan.TERM && p.peek2().Kind == scan.IDENT && p.peek2().Text == "invariant" && startsInvariant(p.peek3().Kind):
			p.advance()
			p.advance()
		default:
			return invs
		}
		invs = append(invs, p.parseExpr())
	}
}

func startsInvariant(k scan.TokenKind) bool {
	switch k {
	case scan.IDENT, scan.KW_NOT, scan.INT, scan.REAL, scan.CHAR, scan.STRING:
		return true
	}
	return false
}

// parseFor parses:
//
//	for var in iter body end for
//	for var, var2 in iter body end for
//	for var, var2, var3, ... in iter body end for   (a multi-value yield)
//	for var in iter step expr body end for
//
// The loop variable can be a keyword used as an identifier (e.g.
// `for step in 1..n`), so parseFlexIdent is used.
func (p *Parser) parseFor() Stmt {
	start := p.expect(scan.KW_FOR).Span
	v1 := p.parseFlexIdent()
	var v2 Ident
	var more []Ident
	if p.eat(scan.COMMA) {
		v2 = p.parseFlexIdent()
		for p.eat(scan.COMMA) {
			more = append(more, p.parseFlexIdent())
		}
	}
	p.expect(scan.KW_IN)
	iter := p.parseExpr()
	var step Expr
	if p.eat(scan.KW_STEP) {
		step = p.parseExpr()
	}
	invs := p.parseLoopInvariants()
	body := p.parseEndBlock()
	p.expect(scan.KW_END)
	endSpan := p.expect(scan.KW_FOR).Span
	p.eat(scan.TERM)
	return &ForStmt{
		Span: spanJoin(start, endSpan),
		Var:  v1, Var2: v2, More: more, Iter: iter, Step: step, Invariants: invs, Body: body,
	}
}

// parseReturn parses `return [expr [, expr]*]`.
func (p *Parser) parseReturn() Stmt {
	start := p.expect(scan.KW_RETURN).Span
	var vals []Expr
	if p.peek().Kind != scan.TERM && p.peek().Kind != scan.EOF {
		for {
			vals = append(vals, p.parseExpr())
			if !p.eat(scan.COMMA) {
				break
			}
		}
	}
	p.expect(scan.TERM)
	end := start
	if len(vals) > 0 {
		end = NodeSpan(vals[len(vals)-1])
	}
	return &ReturnStmt{Span: spanJoin(start, end), Values: vals}
}

// parseYield parses `yield expr` or `yield from expr`.
func (p *Parser) parseYield() Stmt {
	start := p.expect(scan.KW_YIELD).Span
	if p.peek().Kind == scan.KW_FROM {
		p.advance()
		iter := p.parseExpr()
		p.expect(scan.TERM)
		return &YieldFromStmt{Span: spanJoin(start, NodeSpan(iter)), Iter: iter}
	}
	val := p.parseExpr()
	st := &YieldStmt{Span: spanJoin(start, NodeSpan(val)), Value: val}
	// `yield a, b` supplies one value per declared element type
	// (R-11-YIELD-2).
	for p.eat(scan.COMMA) {
		v := p.parseExpr()
		st.More = append(st.More, v)
		st.Span = spanJoin(start, NodeSpan(v))
	}
	p.expect(scan.TERM)
	return st
}

// parsePanic parses `panic expr` or `panic(expr, expr)`.
func (p *Parser) parsePanic() Stmt {
	start := p.expect(scan.KW_PANIC).Span
	// Two-argument form: panic(msg, location_id)
	if p.peek().Kind == scan.LPAREN {
		p.advance() // consume (
		val := p.parseExpr()
		var loc Expr
		if p.peek().Kind == scan.COMMA {
			p.advance() // consume ,
			loc = p.parseExpr()
		}
		p.expect(scan.RPAREN)
		p.eat(scan.TERM)
		return &PanicStmt{Span: spanJoin(start, NodeSpan(val)), Value: val, LocationID: loc}
	}
	val := p.parseExpr()
	p.expect(scan.TERM)
	return &PanicStmt{Span: spanJoin(start, NodeSpan(val)), Value: val}
}

// parseAssert parses `assert cond [, message]`.
func (p *Parser) parseAssert() Stmt {
	start := p.expect(scan.KW_ASSERT).Span
	cond := p.parseExpr()
	var msg Expr
	end := NodeSpan(cond)
	if p.eat(scan.COMMA) {
		msg = p.parseExpr()
		end = NodeSpan(msg)
	}
	p.expect(scan.TERM)
	return &AssertStmt{Span: spanJoin(start, end), Cond: cond, Message: msg}
}

// parseExitWhen parses `exit [label] [when cond]`.
func (p *Parser) parseExitWhen() Stmt {
	start := p.expect(scan.KW_EXIT).Span
	var label Ident
	if p.peek().Kind == scan.IDENT && p.peek().Text != "when" {
		label = p.parseIdent()
	}
	var cond Expr
	end := start
	if p.peek().Kind == scan.KW_WHEN {
		p.advance()
		cond = p.parseExpr()
		end = NodeSpan(cond)
	}
	p.expect(scan.TERM)
	return &ExitWhenStmt{Span: spanJoin(start, end), Label: label, Cond: cond}
}

// isNextLoopControl reports whether the cursor is at the loop-control
// statement `next [when cond]`. `next` is a contextual keyword
// (R-01-CONTEXTUAL-1): the scanner emits it as an IDENT, and it has its
// keyword meaning only as the first token of a statement followed by
// `when` or by the end of the statement. Everywhere else — the iterator
// advance `next(mutable it)` (§6.4.1), the position step `next(p)`
// (R-02-POS-4), `next = …`, `next: T = …` — it is an ordinary identifier.
func (p *Parser) isNextLoopControl() bool {
	t := p.peek()
	if t.Kind != scan.IDENT || t.Text != "next" {
		return false
	}
	switch p.peek2().Kind {
	case scan.KW_WHEN, scan.TERM, scan.EOF:
		return true
	}
	return false
}

// parseNextWhen parses `next [when cond]` (the cursor is at a `next`
// for which isNextLoopControl holds).
func (p *Parser) parseNextWhen() Stmt {
	start := p.advance().Span
	var cond Expr
	end := start
	if p.peek().Kind == scan.KW_WHEN {
		p.advance()
		cond = p.parseExpr()
		end = NodeSpan(cond)
	}
	p.expect(scan.TERM)
	return &NextWhenStmt{Span: spanJoin(start, end), Cond: cond}
}

// parseCase parses:
//
//	case subject is
//	    when val [, val ...] => body
//	    when others => body
//	    when TypeName => body         (union dispatch)
//	end case
func (p *Parser) parseCase() Stmt {
	start := p.expect(scan.KW_CASE).Span
	subj := p.parseExpr()
	p.expect(scan.KW_IS)
	var whens []WhenClause
	for {
		p.skipTerms()
		if p.peek().Kind != scan.KW_WHEN {
			break
		}
		clauseStart := p.advance().Span
		pat := p.parseWhenPattern()
		body := p.parseBlock()
		whens = append(whens, WhenClause{
			Span:    spanJoin(clauseStart, body.Span),
			Pattern: pat, Body: body,
		})
	}
	p.expect(scan.KW_END)
	endSpan := p.expect(scan.KW_CASE).Span
	p.eat(scan.TERM)
	return &CaseStmt{Span: spanJoin(start, endSpan), Subject: subj, Whens: whens}
}

// parseWhenPattern parses one of:
//
//	others
//	value [, value | | value]*    -- comma OR pipe both serve as
//	                                 separators in or-patterns
//	TypeName
func (p *Parser) parseWhenPattern() WhenPattern {
	if p.peek().Kind == scan.IDENT && p.peek().Text == "others" {
		p.advance()
		return WhenPattern{Others: true}
	}
	pat := WhenPattern{}
	pat.Values = append(pat.Values, p.parseExpr())
	for p.peek().Kind == scan.COMMA || p.peek().Kind == scan.PIPE {
		p.advance()
		pat.Values = append(pat.Values, p.parseExpr())
	}
	return pat
}

// parseTry parses `try body when panic(e) [then] handler end try`. The
// `then` keyword after `when panic(...)` is optional in Brava (some
// examples use it for visual symmetry with `if ... then`). Step 14 will
// refine this with panic inference and union-typed dispatch.
func (p *Parser) parseTry() Stmt {
	start := p.expect(scan.KW_TRY).Span
	body := p.parseBlock()
	var panicVar, infoVar Ident
	var handler *Block
	if p.eat(scan.KW_WHEN) {
		// when panic(e) [, info[: PanicInfo]] [then]
		p.expect(scan.KW_PANIC)
		p.expect(scan.LPAREN)
		panicVar = p.parseIdent()
		// optional info var; the type annotation `: PanicInfo` is
		// permitted by the spec example but informational only — the
		// runtime always delivers a PanicInfo regardless.
		if p.eat(scan.COMMA) {
			infoVar = p.parseIdent()
			if p.eat(scan.COLON) {
				p.parseTypeExpr()
			}
		}
		p.expect(scan.RPAREN)
		handler = p.parseBlock()
	}
	p.expect(scan.KW_END)
	endSpan := p.expect(scan.KW_TRY).Span
	p.eat(scan.TERM)
	return &TryStmt{
		Span: spanJoin(start, endSpan),
		Body: body, PanicVar: panicVar, InfoVar: infoVar, Handler: handler,
	}
}

// parseWith parses
//
//	with [mutable] name [: type] = expr [, …]* body
//
// The grammar requires the annotation (R-15-WITH-23); an omitted one
// parses (Typ nil) and the checker rejects it as E_TYPE.
//
//	[when panic(lc_id) handler]
//	end with
//
// The optional `when panic` handler mirrors §15.4 / R-15-WITH-2 and the
// EBNF in tree-sitter-brava/brava.ebnf. The handler shape on `with` is
// narrower than `try`: only `when panic(lc_id)` — no `info` parameter,
// no nested case dispatch — because §15.4 example R-15-WITH-2 shows
// only that form and the release walk delivers the panic value without
// further destructuring.
func (p *Parser) parseWith() Stmt {
	start := p.expect(scan.KW_WITH).Span
	var bindings []WithBinding
	for {
		mutable := p.eat(scan.KW_MUTABLE)
		name := p.parseIdent()
		var typ TypeExpr
		if p.eat(scan.COLON) {
			typ = p.parseTypeExpr()
		}
		// `with a: A, b: B = f()` binds several results of one call
		// (R-15-WITH-31): a target followed by a comma and no `=` opens one.
		var pack *DestructureStmt
		var packMut []bool
		if p.peek().Kind == scan.COMMA {
			pack = &DestructureStmt{Names: []Ident{name}, Types: []TypeExpr{typ}}
			packMut = []bool{mutable}
			for p.eat(scan.COMMA) {
				m2 := p.eat(scan.KW_MUTABLE)
				n2 := p.parseIdent()
				var t2 TypeExpr
				if p.eat(scan.COLON) {
					t2 = p.parseTypeExpr()
				}
				pack.Names = append(pack.Names, n2)
				pack.Types = append(pack.Types, t2)
				packMut = append(packMut, m2)
			}
		}
		p.expect(scan.EQ)
		init := p.parseExpr()
		if pack != nil {
			pack.RHS = init
			pack.Span = spanJoin(name.Span, NodeSpan(init))
		}
		bindings = append(bindings, WithBinding{
			Span: spanJoin(name.Span, NodeSpan(init)),
			Name: name, Typ: typ, Mutable: mutable, Init: init,
			Pack: pack, PackMutable: packMut,
		})
		if !p.eat(scan.COMMA) {
			break
		}
	}
	body := p.parseBlock()
	var fail *WithFail
	if p.peek().Kind == scan.KW_WHEN && p.peek2().Kind != scan.KW_PANIC {
		// the failure arm of an owning Result / optional (R-15-WITH-33)
		ws := p.expect(scan.KW_WHEN).Span
		fail = &WithFail{Span: ws}
		tag := p.expect(scan.IDENT)
		switch tag.Text {
		case "NONE":
			fail.None = true
		case "Err":
			p.expect(scan.LPAREN)
			fail.Var = p.parseIdent()
			p.expect(scan.RPAREN)
		default:
			p.errorf(tag.Span, "E1000", "a with failure arm is `when Err(name)` or `when NONE` (R-15-WITH-33)")
		}
		fail.Body = p.parseBlock()
	}
	var panicVar Ident
	var handler *Block
	if p.eat(scan.KW_WHEN) {
		p.expect(scan.KW_PANIC)
		p.expect(scan.LPAREN)
		panicVar = p.parseIdent()
		p.expect(scan.RPAREN)
		handler = p.parseBlock()
	}
	p.expect(scan.KW_END)
	endSpan := p.expect(scan.KW_WITH).Span
	p.eat(scan.TERM)
	return &WithStmt{
		Span: spanJoin(start, endSpan), Bindings: bindings, Body: body,
		Fail: fail, PanicVar: panicVar, Handler: handler,
	}
}

// parseSpawn parses `spawn body end spawn`. Declarations and
// statements freely interleave within the body.
func (p *Parser) parseSpawn() Stmt {
	start := p.expect(scan.KW_SPAWN).Span
	body := p.parseEndBlock()
	p.expect(scan.KW_END)
	endSpan := p.expect(scan.KW_SPAWN).Span
	p.eat(scan.TERM)
	return &SpawnStmt{Span: spanJoin(start, endSpan), Body: body}
}

// parseSelect parses (§13.3; finding #438 replaced the #244
// E_SELECT_UNIMPLEMENTED placeholder)
//
//	select
//	    when name: Type = receive(channel)
//	        body
//	    when timeout(duration)
//	        body
//	end select
//
// A binding without its annotation parses (Typ nil) so the checker can
// reject it as E_TYPE (R-13-SELECT-6). `timeout` is recognised by its
// spelling in branch position.
func (p *Parser) parseSelect() Stmt {
	start := p.expect(scan.KW_SELECT).Span
	st := &SelectStmt{}
	for {
		p.skipTerms()
		if !p.eat(scan.KW_WHEN) {
			break
		}
		var br SelectBranch
		br.Span = p.peek().Span
		if p.peek().Kind == scan.IDENT && p.peek().Text == "timeout" && p.peek2().Kind == scan.LPAREN {
			w := p.advance()
			br.TimeoutSpan = w.Span
			p.expect(scan.LPAREN)
			br.Timeout = p.parseExpr()
			p.expect(scan.RPAREN)
		} else {
			br.Var = p.parseIdent()
			if p.eat(scan.COLON) {
				br.Typ = p.parseTypeExpr()
			}
			p.expect(scan.EQ)
			br.Recv = p.parseExpr()
			if call, ok := br.Recv.(*CallExpr); ok && len(call.Args) == 1 {
				if id, ok := call.Func.(*IdentExpr); ok && id.Name.Name == "receive" {
					br.Channel = call.Args[0].Value
				}
			}
		}
		br.Body = p.parseBlock()
		br.Span = spanJoin(br.Span, br.Body.Span)
		st.Branches = append(st.Branches, br)
	}
	p.expect(scan.KW_END)
	endSpan := p.expect(scan.KW_SELECT).Span
	p.eat(scan.TERM)
	st.Span = spanJoin(start, endSpan)
	if len(st.Branches) == 0 {
		p.errorf(start, "E1000", "a select has at least one `when` branch (§13.3)")
	}
	return st
}
