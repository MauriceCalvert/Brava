package parse

import "bravac/scan"

// parse_ctor.go — class constructors (§7.4, finding #434).
//
//	constructor Name(params)
//	    require …
//	is
//	    field = expr          # top-level, each field exactly once
//	    …
//	end Name
//
// A constructor parses into a *FunctionDecl carrying a CtorInfo and is
// desugared, once its class body is complete, into an ordinary function
// that returns the class: every top-level `field = expr` becomes a
// typed local (CtorField) and the body ends with a synthetic internal
// construction call `return Name(f1 = f1, …)` (a template constructor's
// call starts from its `from` parameter: `return Name(old, f = f)`).
// Reading an unassigned field is then an unresolved identifier
// (R-07-CTOR-8), and checking, purity, compile-time evaluation and
// lowering all see a plain function.
//
// The structural rules checked here are R-07-CTOR-1 (the name is the
// class's), R-07-CTOR-2/3 (each field assigned exactly once, at the top
// level), R-07-CTOR-4 (placement, in parseClassBody), R-07-CTOR-6 (no
// parameter defaults), R-07-CTOR-7 (require only), R-07-CTOR-8 (fields
// shadow: no parameter or local named like a field), R-07-CTOR-9 (no
// `return`) and R-07-TEMPLATE-1 (a template assigns at least one
// field).

// parseConstructorDecl parses one `constructor` declaration.
func (p *Parser) parseConstructorDecl() *FunctionDecl {
	start := p.expect(scan.KW_CONSTRUCTOR).Span
	class := p.parseIdent()
	params, template := p.parseCtorParamList()
	p.skipTerms()
	if p.peek().Kind == scan.KW_RETURN {
		p.errorf(p.peek().Span, "E_FUNCTION_FORM",
			"a constructor declares no result type; it builds the class %q (R-07-CTOR-1)", class.Name)
		p.advance()
		p.parseTypeExpr()
		p.skipTerms()
	}
	var requires []Expr
	for p.peek().Kind == scan.KW_REQUIRE || p.peek().Kind == scan.KW_ENSURE {
		tok := p.advance()
		// `require none` is the empty contract, as for any function:
		// `none` scans as an identifier (R-01-RESERVED-1 does not
		// reserve it), so the whole-clause form is folded here too.
		e := contractNone(p.parseExpr())
		if tok.Kind == scan.KW_ENSURE {
			p.errorf(tok.Span, "E_FUNCTION_FORM",
				"a constructor takes `require` clauses and no `ensure` clause (R-07-CTOR-7)")
		} else {
			requires = append(requires, e)
		}
		if p.eat(scan.COMMA) {
			_ = p.parseExpr()
		}
		p.skipTerms()
	}
	if len(requires) == 0 {
		p.errorf(class.Span, "E_CONTRACT_MISSING",
			"constructor %q needs at least `require none` (R-07-CTOR-7, R-11-CONTRACT-1)", class.Name)
	}
	fd := &FunctionDecl{
		Name:     Ident{Name: CtorFuncName(class.Name, template), Span: class.Span},
		Params:   params,
		Requires: requires,
		Ensures:  []Expr{&NoneLit{Span: class.Span}},
		Ctor:     &CtorInfo{Class: class, Template: template},
	}
	if !p.eat(scan.KW_IS) {
		p.errorf(p.peek().Span, "E_FUNCTION_FORM",
			"constructor %q needs an `is` body (R-07-CTOR-1)", class.Name)
		fd.Span = spanJoin(start, class.Span)
		fd.Body = &Block{Span: class.Span}
		p.syncToNextDecl()
		return fd
	}
	body := p.parseEndBlock()
	p.expect(scan.KW_END)
	endSpan := p.parseFunctionEndName(class).Span
	p.eat(scan.TERM)
	fd.Span = spanJoin(start, endSpan)
	fd.Body = body
	return fd
}

// parseCtorParamList parses a constructor's parameter list. The first
// parameter may be written `from old: Name` (a template constructor).
func (p *Parser) parseCtorParamList() ([]Parameter, bool) {
	p.expect(scan.LPAREN)
	var ps []Parameter
	template := false
	p.skipTerms()
	if p.peek().Kind != scan.RPAREN {
		for {
			if p.peek().Kind == scan.KW_FROM {
				fromTok := p.advance()
				if len(ps) > 0 {
					p.errorf(fromTok.Span, "E_FUNCTION_FORM",
						"`from` marks only the first constructor parameter (R-07-TEMPLATE-1)")
				}
				prm := p.parseParameter()
				prm.From = true
				prm.Span = spanJoin(fromTok.Span, prm.Span)
				template = template || len(ps) == 0
				ps = append(ps, prm)
			} else {
				ps = append(ps, p.parseParameter())
			}
			if d := ps[len(ps)-1].Default; d != nil {
				p.errorf(NodeSpan(d), "E_FUNCTION_FORM",
					"constructor parameters take no defaults (R-07-CTOR-6, R-11-NAMED-1)")
				ps[len(ps)-1].Default = nil
			}
			p.skipTerms()
			if !p.eat(scan.COMMA) {
				break
			}
			p.skipTerms()
		}
	}
	p.expect(scan.RPAREN)
	return ps, template
}

// classFieldDefs returns the class's fields (typed declarations in its
// zones), in declaration order.
func classFieldDefs(cd *ClassDecl) []*TypedVarDecl {
	var out []*TypedVarDecl
	for _, zone := range [][]Node{cd.Public, cd.Private} {
		for _, m := range zone {
			if tv, ok := m.(*TypedVarDecl); ok {
				out = append(out, tv)
			}
		}
	}
	return out
}

// classSelfType is the class's own type as written in its body:
// `Name`, or `Name(T, …)` for a parameterised class.
func classSelfType(cd *ClassDecl, span Span) TypeExpr {
	base := &NamedType{Span: span, Name: []Ident{{Name: cd.Name.Name, Span: span}}}
	if len(cd.Params) == 0 {
		return base
	}
	pt := &ParamType{Span: span, Base: base}
	for _, tp := range cd.Params {
		pt.Args = append(pt.Args, &NamedType{Span: span, Name: []Ident{{Name: tp.Name.Name, Span: span}}})
	}
	return pt
}

// desugarConstructors checks each constructor of cd and rewrites it
// into an ordinary function (see the file comment).
func (p *Parser) desugarConstructors(cd *ClassDecl) {
	fields := classFieldDefs(cd)
	fieldByName := make(map[string]*TypedVarDecl, len(fields))
	for _, f := range fields {
		fieldByName[f.Name.Name] = f
	}
	for _, zone := range [][]Node{cd.Public, cd.Private} {
		for _, m := range zone {
			fd, ok := m.(*FunctionDecl)
			if !ok {
				continue
			}
			if fd.Ctor != nil {
				p.desugarConstructor(cd, fd, fields, fieldByName)
			} else if fd.Body != nil {
				p.checkStrayFieldAssigns(fd, fieldByName)
			}
		}
	}
	desugarKeyProjections(cd)
}

func (p *Parser) desugarConstructor(cd *ClassDecl, fd *FunctionDecl, fields []*TypedVarDecl, fieldByName map[string]*TypedVarDecl) {
	ci := fd.Ctor
	if ci.Class.Name != cd.Name.Name {
		p.errorf(ci.Class.Span, "E_FUNCTION_FORM",
			"a constructor is named after its class: `constructor %s`, not %q (R-07-CTOR-1)",
			cd.Name.Name, ci.Class.Name)
	}
	span := ci.Class.Span
	fd.Returns = []TypeExpr{classSelfType(cd, span)}
	for i := range fd.Params {
		prm := &fd.Params[i]
		if _, clash := fieldByName[prm.Name.Name]; clash {
			p.errorf(prm.Name.Span, "E_SHADOW",
				"constructor parameter %q has the name of a field of %q; fields are in scope in the body (R-07-CTOR-8, R-11-SHADOW-1)",
				prm.Name.Name, cd.Name.Name)
		}
		if prm.From {
			if nt, ok := prm.Typ.(*NamedType); !ok || len(nt.Name) != 1 || nt.Name[0].Name != cd.Name.Name {
				p.errorf(prm.Span, "E_TYPE",
					"the `from` parameter of a template constructor has the class's own type %q (R-07-TEMPLATE-2)",
					cd.Name.Name)
			} else {
				// The class's own type is the instance being built:
				// `Box(T)` in a generic class, so the template binds T
				// and `Box(from t, …)` builds exactly t's instance
				// (R-07-TEMPLATE-1/-2, finding #2269). For a plain class
				// this is the bare name again.
				prm.Typ = classSelfType(cd, nt.Span)
			}
		}
	}
	if fd.Body == nil {
		return
	}
	nested := nestedFunctionNodes(fd.Body)
	// No `return` (R-07-CTOR-9), and field assignments only at the top
	// level (R-07-CTOR-2).
	top := make(map[Stmt]bool, len(fd.Body.Stmts))
	for _, s := range fd.Body.Stmts {
		top[s] = true
	}
	Walk(fd.Body, func(n Node) {
		if nested[n] {
			return
		}
		switch s := n.(type) {
		case *ReturnStmt:
			p.errorf(s.Span, "E_FUNCTION_FORM",
				"a constructor has no `return`; the instance comes into existence at `end %s` (R-07-CTOR-9)",
				cd.Name.Name)
		case *NameBindStmt:
			if top[s] {
				return
			}
			if id, ok := s.LHS.(*IdentExpr); ok && fieldByName[id.Name.Name] != nil {
				p.errorf(s.Span, "E_CLASS_PRIVATE",
					"field %q is assigned only as a top-level statement of the constructor body, not inside `if`, `case`, a loop, a `try` or a nested function; compute the value into a local first (R-07-CTOR-2)",
					id.Name.Name)
			}
		case *CompoundAssignStmt:
			if id, ok := s.LHS.(*IdentExpr); ok && fieldByName[id.Name.Name] != nil {
				p.errorf(s.Span, "E_FIELD_WRITE",
					"field %q is assigned exactly once, as `%s = expression` (R-07-CTOR-3)",
					id.Name.Name, id.Name.Name)
			}
		case *TypedVarDecl:
			if fieldByName[s.Name.Name] != nil && !s.CtorField {
				p.errorf(s.Name.Span, "E_SHADOW",
					"local %q has the name of a field of %q; fields are in scope in the constructor body (R-07-CTOR-8, R-11-SHADOW-1)",
					s.Name.Name, cd.Name.Name)
			}
		case *MutableVarDecl:
			if fieldByName[s.Name.Name] != nil {
				p.errorf(s.Name.Span, "E_SHADOW",
					"local %q has the name of a field of %q; fields are in scope in the constructor body (R-07-CTOR-8, R-11-SHADOW-1)",
					s.Name.Name, cd.Name.Name)
			}
		}
	})
	assigned := map[string]bool{}
	for i, s := range fd.Body.Stmts {
		nb, ok := s.(*NameBindStmt)
		if !ok {
			continue
		}
		id, ok := nb.LHS.(*IdentExpr)
		if !ok {
			continue
		}
		f := fieldByName[id.Name.Name]
		if f == nil {
			continue
		}
		if assigned[id.Name.Name] {
			p.errorf(nb.Span, "E_FIELD_WRITE",
				"field %q is assigned twice; a constructor assigns each field exactly once (R-07-CTOR-3)",
				id.Name.Name)
			continue
		}
		assigned[id.Name.Name] = true
		ci.Fields = append(ci.Fields, id.Name.Name)
		fd.Body.Stmts[i] = &TypedVarDecl{
			Span:      nb.Span,
			Name:      id.Name,
			Typ:       f.Typ,
			Init:      nb.RHS,
			CtorField: true,
		}
	}
	call := &CallExpr{
		Span:      span,
		Func:      &IdentExpr{Span: span, Name: Ident{Name: cd.Name.Name, Span: span}},
		Synthetic: true,
	}
	if ci.Template {
		if len(ci.Fields) == 0 {
			p.errorf(span, "E_FUNCTION_FORM",
				"a template constructor assigns at least one field; the others keep the template's values (R-07-TEMPLATE-1)")
		}
		if len(fd.Params) > 0 {
			call.Args = append(call.Args, Argument{
				Span:  span,
				Value: &IdentExpr{Span: span, Name: Ident{Name: fd.Params[0].Name.Name, Span: span}},
			})
		}
	} else {
		for _, f := range fields {
			if !assigned[f.Name.Name] {
				p.errorf(span, "E_GROUP_MISSING_FIELD",
					"constructor %q leaves field %q unassigned; the body assigns every field exactly once (R-07-CTOR-3)",
					cd.Name.Name, f.Name.Name)
			}
		}
	}
	for _, f := range fields {
		if !assigned[f.Name.Name] {
			continue
		}
		call.Args = append(call.Args, Argument{
			Span:  span,
			Name:  Ident{Name: f.Name.Name, Span: span},
			Value: &IdentExpr{Span: span, Name: Ident{Name: f.Name.Name, Span: span}},
		})
	}
	fd.Body.Stmts = append(fd.Body.Stmts, &ReturnStmt{Span: span, Values: []Expr{call}})
}

// checkStrayFieldAssigns rejects a bare `field = expr` in a class
// function that is not a constructor (R-07-CTOR-2): only a constructor
// assigns fields. A name the function declares itself (a parameter or
// a local) is an ordinary binding.
func (p *Parser) checkStrayFieldAssigns(fd *FunctionDecl, fieldByName map[string]*TypedVarDecl) {
	declared := map[string]bool{}
	for _, prm := range fd.Params {
		declared[prm.Name.Name] = true
	}
	Walk(fd.Body, func(n Node) {
		switch d := n.(type) {
		case *TypedVarDecl:
			declared[d.Name.Name] = true
		case *MutableVarDecl:
			declared[d.Name.Name] = true
		}
	})
	Walk(fd.Body, func(n Node) {
		nb, ok := n.(*NameBindStmt)
		if !ok {
			return
		}
		id, ok := nb.LHS.(*IdentExpr)
		if !ok || fieldByName[id.Name.Name] == nil || declared[id.Name.Name] {
			return
		}
		p.errorf(nb.Span, "E_CLASS_PRIVATE",
			"field %q is assigned only in a constructor body; a function that changes a field returns a new instance built by a constructor (R-07-CTOR-2, R-07-IMMUT-2)",
			id.Name.Name)
	})
}

// nestedFunctionNodes returns every node inside a nested function of b
// (the nested declarations included), which the constructor checks skip.
func nestedFunctionNodes(b *Block) map[Node]bool {
	out := map[Node]bool{}
	Walk(b, func(n Node) {
		if nf, ok := n.(*NestedFuncStmt); ok && !out[nf] {
			Walk(nf, func(m Node) { out[m] = true })
		}
	})
	return out
}
