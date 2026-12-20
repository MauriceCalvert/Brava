package check

import "bravac/parse"

// Owning Result and owning optional (R-15-WITH-26, R-15-WITH-33, #1932).
//
// An acquisition that can fail returns `Result(T, E)` with a Releasable
// `T`, or `@T` with a Releasable `T`. Such a value exists only in transit:
// it is written only as a function's return type, produced only by a
// `return` operand, and consumed only by a `with` whose failure arm
// (`when Err(name)` / `when NONE`) takes it apart. Every other position
// would give the resource an owner that cannot release it.

// resultArgs returns the type arguments of a Result(T, E) instance.
func resultArgs(ti *TypeInfo) (ok, err *TypeInfo, is bool) {
	if !isResultShape(ti) {
		return nil, nil, false
	}
	if len(ti.Params) == 2 && ti.Params[0] != nil && ti.Params[0].Kind != TkTypeParam {
		return ti.Params[0], ti.Params[1], true
	}
	if len(ti.Cases[0].Fields) == 1 && len(ti.Cases[1].Fields) == 1 {
		return ti.Cases[0].Fields[0].Type, ti.Cases[1].Fields[0].Type, true
	}
	return nil, nil, false
}

// owningResult reports a Result(T, E) whose T is or holds a Releasable.
func (c *checker) owningResult(ti *TypeInfo) bool {
	ok, _, is := resultArgs(ti)
	return is && c.containsRelTI(ok, map[*TypeInfo]bool{})
}

// owningOptional reports an optional `@T` whose T is or holds a Releasable.
func (c *checker) owningOptional(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkRef && !ti.RawAddress &&
		c.containsRelTI(ti.Elem, map[*TypeInfo]bool{})
}

// owningUnion reports either transit-only form.
func (c *checker) owningUnion(ti *TypeInfo) bool {
	return c.owningResult(ti) || c.owningOptional(ti)
}

// withFailPayload returns, for a `with` initialiser of an owning type,
// the type its binding receives and the error type of its `when Err` arm
// (nil for an optional).
func (c *checker) withFailPayload(ti *TypeInfo) (payload, errT *TypeInfo, optional bool) {
	if ok, err, is := resultArgs(ti); is {
		return ok, err, false
	}
	if ti != nil && ti.Kind == TkRef && !ti.RawAddress {
		return ti.Elem, nil, true
	}
	return nil, nil, false
}

// writtenOwning classifies a written type: an owning optional or an
// owning Result, and whether a Result's error type holds a Releasable.
func (c *checker) writtenOwning(s *Scope, t parse.TypeExpr) (owning, badErr bool) {
	switch x := t.(type) {
	case *parse.RefType:
		return c.containsRelTypeIn(s, x.Elem), false
	case *parse.ParamType:
		if simpleTypeName(x.Base) != "Result" || len(x.Args) != 2 {
			return false, false
		}
		return c.containsRelTypeIn(s, x.Args[0]), c.containsRelTypeIn(s, x.Args[1])
	}
	return false, false
}

// ruleOwningUnion enforces the positions of R-15-WITH-26: the written
// types, and the expressions of an owning type.
func (c *checker) ruleOwningUnion() {
	if c.file == nil {
		return
	}
	// return types: the one place an owning type is written
	retType := map[parse.Node]bool{}
	// the expressions an owning value may be: a `return` operand, the
	// initialiser of a `with` with a failure arm
	transit := map[parse.Node]bool{}
	parse.Walk(c.file, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.FunctionDecl:
			for _, r := range x.Returns {
				retType[r] = true
			}
		case *parse.FuncType:
			for _, r := range x.Returns {
				retType[r] = true
			}
		case *parse.ReturnStmt:
			for _, v := range x.Values {
				transit[v] = true
			}
		case *parse.WithStmt:
			for _, b := range x.Bindings {
				if x.Fail != nil {
					transit[b.Init] = true
					continue
				}
				// an owning initialiser without the failure arm that takes
				// it apart: the binding's type cannot match it
				if ce, ok := b.Init.(*parse.CallExpr); ok && b.Pack == nil && c.owningUnion(c.cr.TypeOf[ce]) {
					arm := "when Err(name)"
					if c.owningOptional(c.cr.TypeOf[ce]) {
						arm = "when NONE"
					}
					c.errorf(b.Name.Span, "E_TYPE",
						"`with` binding %q receives an acquisition that can fail; take it apart with a `%s` arm after the body (R-15-WITH-33)",
						b.Name.Name, arm)
					transit[ce] = true
				}
			}
		}
	})
	parse.Walk(c.file, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.RefType, *parse.ParamType:
			t := x.(parse.TypeExpr)
			owning, badErr := c.writtenOwning(c.scope, t)
			if badErr {
				c.errorf(parse.NodeSpan(x), "E_RELEASABLE_LEAK",
					"a Result's error type cannot hold a Releasable value: the failure path owns nothing (R-15-WITH-26)")
				return
			}
			if owning && !retType[x] {
				if _, isRef := x.(*parse.RefType); isRef {
					c.errorf(parse.NodeSpan(x), "E_RELEASABLE_LEAK",
						"an optional holding a Releasable value exists only in transit: write it only as a function's return type, and take it apart with `with x: T = … when NONE` (R-15-WITH-26, R-15-WITH-33)")
				} else {
					c.errorf(parse.NodeSpan(x), "E_RELEASABLE_LEAK",
						"a Result holding a Releasable value exists only in transit: write it only as a function's return type, and take it apart with `with x: T = … when Err(name)` (R-15-WITH-26, R-15-WITH-33)")
				}
			}
		case *parse.CallExpr:
			ti := c.cr.TypeOf[x]
			if !c.owningUnion(ti) {
				return
			}
			if transit[x] {
				if !c.owningProducer(x) {
					// `get(m, k)` of a Releasable map lends the value the
					// map keeps: it is no acquisition, and a `with`
					// binding of it would be a second owner
					c.errorf(x.Span, "E_RELEASABLE_LEAK",
						"this call lends a Releasable value its source keeps (its declared result is generic); only a function declared to return an owning Result or optional, or `take`, hands one over (R-15-WITH-26, R-15-WITH-30)")
				}
				return
			}
			arm, what := "when Err(name)", "a Result holding a Releasable value"
			if c.owningOptional(ti) {
				arm, what = "when NONE", "an optional holding a Releasable value"
			}
			c.errorf(x.Span, "E_RELEASABLE_LEAK",
				"this call returns %s, which exists only in transit; receive it in `with x: T = … %s` or return it (R-15-WITH-26, R-15-WITH-33)", what, arm)
		}
	})
}

// checkWithFail types a `with` with a failure arm (R-15-WITH-33): one
// binding, an initialiser of an owning Result (`when Err(name)`) or an
// owning optional (`when NONE`), whose payload is the binding's type. The
// error binder of `when Err` takes the Result's error type.
func (c *checker) checkWithFail(st *parse.WithStmt, b parse.WithBinding, declared *TypeInfo) {
	ti := c.checkExpr(b.Init)
	if len(st.Bindings) != 1 || b.Pack != nil {
		if b.Init == st.Bindings[0].Init {
			c.errorf(st.Fail.Span, "E_TYPE",
				"a `with` failure arm takes apart the one binding's initialiser; give each acquisition that can fail its own `with` (R-15-WITH-33)")
		}
		return
	}
	payload, errT, optional := c.withFailPayload(ti)
	if declared != nil && mentionsTypeParam(payload) {
		// Like a typed variable binding, an owning acquisition supplies
		// the payload type to a result-only generic. Keep the Result or
		// optional shape and substitute it for the later proof and lowering.
		subst := map[string]*TypeInfo{}
		unifyTypeParamsAny(payload, declared, subst)
		if len(subst) != 0 {
			ti = c.substituteInstance(ti, subst)
			c.cr.TypeOf[b.Init] = ti
			payload, errT, optional = c.withFailPayload(ti)
		}
	}
	arm := "when Err(name)"
	if st.Fail.None {
		arm = "when NONE"
	}
	switch {
	case payload == nil, optional != st.Fail.None:
		want := "a Result"
		if st.Fail.None {
			want = "an optional"
		}
		got := DisplayName(c.cr, ti)
		if _, _, isRes := resultArgs(ti); isRes {
			got = "a Result"
		} else if ti != nil && ti.Kind == TkRef {
			got = "an optional"
		}
		c.errorf(st.Fail.Span, "E_TYPE",
			"`%s` takes apart %s initialiser; this initialiser is %s (R-15-WITH-33)",
			arm, want, got)
		return
	case !c.containsRelTI(payload, map[*TypeInfo]bool{}):
		what := DisplayName(c.cr, ti)
		if optional {
			what = "optional"
		} else if _, _, isRes := resultArgs(ti); isRes {
			what = "Result"
		}
		c.errorf(st.Fail.Span, "E_TYPE",
			"a `with` failure arm receives a Releasable value; take a plain %s apart with `case` (R-15-WITH-33, R-10-CASE-1)",
			what)
		return
	case declared != nil && payload != declared && !sameTypeDisplay(c.cr, payload, declared):
		c.errorf(b.Name.Span, "E_TYPE",
			"`with` binding %q is declared %s, but the initialiser delivers %s (R-15-WITH-33)",
			b.Name.Name, DisplayName(c.cr, declared), DisplayName(c.cr, payload))
	}
	if !st.Fail.None && st.Fail.Var.Name != "" {
		if s := c.cr.Scopes[st.Fail]; s != nil {
			for _, sym := range s.Symbols[st.Fail.Var.Name] {
				sym.Type = errT
			}
		}
	}
}

// sameTypeDisplay compares two types by their displayed names: an
// instance and its re-instantiation are distinct TypeInfos of one type.
func sameTypeDisplay(cr *CheckResult, a, b *TypeInfo) bool {
	return a != nil && b != nil && DisplayName(cr, a) == DisplayName(cr, b)
}

// owningVariant reports an Ok or Err construction of an owning
// Result (R-15-WITH-26): its arguments travel with the Result.
func (c *checker) owningVariant(ce *parse.CallExpr) bool {
	return ResultCtorTag(c.cr, ce) >= 0 &&
		(c.owningResult(c.cr.ExprTypes[ce]) || c.owningResult(c.cr.TypeOf[ce]))
}

// owningProducer reports a call that hands over an owning Result or
// optional: `take` (R-15-WITH-30), an `Ok` / `Err` construction, or a
// call of a function whose declared result names the owning type rather
// than a type parameter. A generic accessor (`get`) lends what its
// source keeps.
func (c *checker) owningProducer(ce *parse.CallExpr) bool {
	if c.isTakeCall(ce) || ResultCtorTag(c.cr, ce) >= 0 {
		return true
	}
	var sym *Symbol
	if s := c.cr.Overload[ce]; s != nil {
		sym = s
	} else if id, ok := ce.Func.(*parse.IdentExpr); ok {
		sym = c.cr.Refs[id]
	} else if me, ok := ce.Func.(*parse.MemberExpr); ok {
		if id, ok := me.Object.(*parse.IdentExpr); ok {
			if ps := c.cr.Refs[id]; ps != nil && (ps.Kind == SymPackage || ps.Kind == SymType) && ps.Members != nil {
				if syms := ps.Members.Symbols[me.Member.Name]; len(syms) > 0 {
					sym = syms[0]
				}
			}
		}
	}
	if sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || len(fd.Returns) != 1 || fd.Yields {
		return false
	}
	if !c.mentionsTypeParam(fd, fd.Returns[0]) {
		return true
	}
	// Result(Resource(T), E) declares ownership even though it is
	// polymorphic in the resource's payload. Result(T, E) alone does not.
	owning, _ := c.writtenOwning(sym.Scope, fd.Returns[0])
	return owning
}
