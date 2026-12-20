package check

import "bravac/parse"

// ruleStmt dispatches per-statement rules and recurses into nested
// statements and expressions. LHS of an assignment is walked via
// ruleExprLHS so the discard-read check sees the right context.
func (c *checker) ruleStmt(s parse.Stmt) {
	switch st := s.(type) {
	case *parse.NameBindStmt:
		c.ruleImmutableTarget(st.LHS, st.Span)
		c.ruleSingleBindOfMulti(st.RHS)
		c.ruleRefBind(st.RHS, c.cr.TypeOf[st.LHS], "assignment") // R-08-CHECK-2 (#536)
		c.ruleExprLHS(st.LHS)
		c.ruleExpr(st.RHS)
		c.rebindNarrowing(st.LHS, st.RHS) // R-08-CHECK-7 (#1304)
	case *parse.CompoundAssignStmt:
		c.ruleImmutableTarget(st.LHS, st.Span)
		c.ruleCompoundDivide(st)
		c.ruleIntLitInCompoundAssign(st)
		c.ruleUnitCompound(st) // R-02-UNIT-6..8 through R-01-OP_COMPOUND-6
		c.ruleExprLHS(st.LHS)
		c.ruleExpr(st.RHS)
	case *parse.DestructureStmt:
		for i, t := range st.Types {
			if t != nil && i < len(st.Names) {
				c.ruleIntegralStorage(t, "variable "+st.Names[i].Name) // R-02-COUNT-4 (#840)
			}
		}
		c.ruleExpr(st.RHS)
	case *parse.IfStmt:
		c.ruleIfStmtWithNarrowing(st)
	case *parse.CaseStmt:
		c.ruleCaseApprox(st)
		c.ruleCaseOptional(st)
		c.ruleCaseStmt(st)
	case *parse.LoopStmt:
		c.loopDepth++
		c.ruleBlock(st.Body)
		c.loopDepth--
	case *parse.WhileStmt:
		c.ruleRefOperand(st.Cond, "a condition")
		c.ruleExpr(st.Cond)
		for _, inv := range st.Invariants {
			c.ruleExpr(inv)
		}
		c.loopDepth++
		c.ruleBlock(st.Body)
		c.loopDepth--
	case *parse.ForStmt:
		c.ruleLoopVarNames(st)
		if call, ok := st.Iter.(*parse.CallExpr); ok {
			if c.forIterCalls == nil {
				c.forIterCalls = map[*parse.CallExpr]bool{}
			}
			c.forIterCalls[call] = true // a multi-value yield's one place (R-11-YIELD-2)
		}
		c.ruleExpr(st.Iter)
		c.ruleForIter(st)
		c.ruleForYieldArity(st)
		if st.Step != nil {
			c.ruleExpr(st.Step)
			c.ruleStepZero(st)
			c.ruleForStep(st)
		}
		for _, inv := range st.Invariants {
			c.ruleExpr(inv)
		}
		c.loopDepth++
		c.ruleBlock(st.Body)
		c.loopDepth--
	case *parse.ReturnStmt:
		c.ruleIntLitInReturn(st)
		c.ruleRefReturn(st) // R-08-CHECK-2 (#536)
		if fn := c.currentFn; fn != nil && len(fn.Returns) == 1 && len(st.Values) == 1 {
			var rt *TypeInfo
			if sym := c.cr.Symbols[fn]; sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
				rt = sym.Type.Returns[0]
			}
			c.ruleParserBuildBinding(fn.Returns[0], st.Values[0], "the result of "+fn.Name.Name, rt) // R-17-PARSE-24 (#542)
		}
		for _, v := range st.Values {
			c.ruleExpr(v)
		}
	case *parse.YieldStmt:
		c.ruleExpr(st.Value)
		if fd := c.currentFn; fd != nil && fd.Yields && len(st.More)+1 != len(fd.Returns) {
			c.errorf(st.Span, "E_TYPE",
				"yield supplies %d value(s) but %s yields %d per element; supply one value per declared element type (R-11-YIELD-2)",
				len(st.More)+1, lit(fd.Name.Name), len(fd.Returns))
		}
		for _, v := range st.More {
			c.ruleExpr(v)
		}
	case *parse.YieldFromStmt:
		c.ruleYieldFromIterable(st)
		c.ruleExpr(st.Iter)
	case *parse.PanicStmt:
		c.ruleExpr(st.Value)
	case *parse.AssertStmt:
		c.ruleRefOperand(st.Cond, "a condition")
		c.ruleExpr(st.Cond)
		c.ruleExpr(st.Message)
	case *parse.ExitWhenStmt:
		// Finding #243: `exit when` outside any loop is meaningless. The
		// lowerer silently discards it (no branch, the condition not even
		// evaluated) — a silent no-op. Reject it loudly here instead.
		if c.loopDepth == 0 {
			c.errorf(st.Span, "E_EXIT_OUTSIDE_LOOP",
				"`exit when` is only valid inside a loop")
		}
		c.ruleExpr(st.Cond)
		// The rest of the loop body runs only when the condition is
		// false: `exit when not x?` narrows x there (R-08-CHECK-4).
		c.applyGuards(negativeGuards(st.Cond))
	case *parse.NextWhenStmt:
		// Finding #243: `next when` outside any loop is the same silent
		// no-op as `exit when`; reject it.
		if c.loopDepth == 0 {
			c.errorf(st.Span, "E_NEXT_OUTSIDE_LOOP",
				"`next when` is only valid inside a loop")
		}
		c.ruleExpr(st.Cond)
		// The rest of the loop body runs only when the condition is
		// false: `exit when not x?` narrows x there (R-08-CHECK-4).
		c.applyGuards(negativeGuards(st.Cond))
	case *parse.TryStmt:
		c.ruleBlock(st.Body)
		c.ruleBlock(st.Handler)
	case *parse.WithStmt:
		for _, b := range st.Bindings {
			c.ruleExpr(b.Init)
		}
		c.ruleBlock(st.Body)
		if st.Fail != nil {
			c.ruleBlock(st.Fail.Body)
		}
		if st.Handler != nil {
			c.ruleBlock(st.Handler)
		}
	case *parse.SpawnStmt:
		c.ruleBlock(st.Body)
	case *parse.SelectStmt:
		for _, br := range st.Branches {
			c.ruleExpr(br.Channel)
			c.ruleExpr(br.Value)
			c.ruleBlock(br.Body)
		}
	case *parse.ExprStmt:
		c.ruleDiscardedResult(st)
		c.ruleExpr(st.Expr)
	case *parse.NestedFuncStmt:
		// A nested function body gets every per-function rule, starting
		// outside any loop (finding #322 / #243): `exit when` in a nested
		// function declared inside a loop is outside a loop.
		if st.Decl != nil {
			c.nestedDepth++
			c.ruleDecl(st.Decl)
			c.nestedDepth--
		}
	case *parse.TypedVarDecl:
		c.ruleDecl(st)
		if st.Init == nil {
			c.errorf(st.Span, "E_TYPE",
				"variable %q must be initialised at declaration", st.Name.Name)
		}
	case *parse.MutableVarDecl:
		c.ruleDecl(st)
		if st.Init == nil {
			c.errorf(st.Span, "E_TYPE",
				"variable %q must be initialised at declaration", st.Name.Name)
		}
	}
}

// ruleSingleBindOfMulti enforces R-11-RET-4 (finding #435): the result of
// a function with several return values is destructured into named
// variables; binding it to one variable is E_TYPE.
func (c *checker) ruleSingleBindOfMulti(e parse.Expr) {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		if id, ok := call.Func.(*parse.IdentExpr); ok {
			sym = c.cr.Refs[id]
		}
	}
	if sym == nil || sym.Kind != SymFunction || sym.Type == nil || len(sym.Type.Returns) < 2 {
		return
	}
	if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Yields {
		return
	}
	c.errorf(parse.NodeSpan(call), "E_TYPE",
		"%q returns %d values: destructure them into named variables (`a: T, b: U = ...`, R-11-RET-4)",
		sym.Name, len(sym.Type.Returns))
}

// ruleForYieldArity enforces R-11-YIELD-3 (finding #435): a `for` over a
// yield function binds exactly as many variables as the function yields
// per step (`for a, b in pairs()` for `yield T, U`).
func (c *checker) ruleForYieldArity(st *parse.ForStmt) {
	call, ok := st.Iter.(*parse.CallExpr)
	if !ok {
		return
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		if id, ok := call.Func.(*parse.IdentExpr); ok {
			sym = c.cr.Refs[id]
		}
	}
	if sym == nil {
		return
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || !fd.Yields || len(fd.Returns) == 0 {
		return
	}
	bound := len(st.Vars())
	if bound != len(fd.Returns) {
		c.errorf(st.Var.Span, "E_TYPE",
			"`for` binds %d variable(s) but %q yields %d value(s) per step (R-11-YIELD-3)",
			bound, fd.Name.Name, len(fd.Returns))
	}
}

// ruleYieldFromIterable enforces R-11-YIELD-6 (finding #435): `yield from`
// takes an Iterable; a scalar is E_TYPE.
func (c *checker) ruleYieldFromIterable(st *parse.YieldFromStmt) {
	if RangeValueElem(c.cr, st.Iter) != nil {
		return
	}
	if _, ok := st.Iter.(*parse.RangeExpr); ok {
		return
	}
	if a, ok := st.Iter.(*parse.AttrExpr); ok && a.Attr.Name == "range" {
		return
	}
	// A call to a yield function is an iterator (the checker types the
	// call by its element).
	if call, ok := st.Iter.(*parse.CallExpr); ok {
		sym := c.cr.Overload[call]
		if sym == nil {
			if id, ok := call.Func.(*parse.IdentExpr); ok {
				sym = c.cr.Refs[id]
			}
		}
		if sym == nil {
			return // unresolved callee: no claim
		}
		if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.Yields {
			return
		}
	}
	ti := c.cr.TypeOf[st.Iter]
	if ti == nil {
		return
	}
	if view := LibraryCollectionView(ti); view.Kind == TkCollection && c.currentFn != nil {
		if sym := c.cr.Symbols[c.currentFn]; sym != nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
			if entries := c.querySourceView(st.Iter, view); entries != nil {
				if !SameStaticType(sym.Type.Returns[0], entries.Elem) {
					c.errorf(parse.NodeSpan(st.Iter), "E_TYPE",
						"`yield from` a Map of this type yields %s (R-11-YIELD-6)", c.typeName(entries.Elem))
					return
				}
				if c.cr.CollectBinds == nil {
					c.cr.CollectBinds = map[parse.Expr]*TypeInfo{}
				}
				c.cr.CollectBinds[st.Iter] = entries
			}
		}
	}
	switch ti.Kind {
	case TkIntegral, TkCountable, TkRange, TkByte, TkBoolean, TkReal, TkDecimal, TkEnum, TkGroup:
		c.errorf(parse.NodeSpan(st.Iter), "E_TYPE",
			"`yield from` takes an Iterable (a collection, range or iterator), not a %s (R-11-YIELD-6)",
			c.typeName(ti))
	}
}
