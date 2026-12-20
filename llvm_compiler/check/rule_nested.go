package check

import "bravac/parse"

// ruleNestedFunctions enforces the §11.6 rules on the nested functions
// declared anywhere inside the top-level function root (finding #322):
//
//   - R-11-NEST-2 / -3 (E_TYPE): a nested function may be called or
//     passed as a call argument, and nothing else — not returned, stored
//     in a variable or field, or placed in a collection;
//   - R-11-NEST-5 (E_IMMUTABLE): capture is read-only, so assigning to a
//     captured variable is an error;
//   - R-11-NEST-7 (E_MUTABLE_ESCAPE): a `mutable` local or parameter may
//     not be captured.
func (c *checker) ruleNestedFunctions(root *parse.FunctionDecl) {
	nested := map[parse.Node]bool{}
	var decls []*parse.FunctionDecl
	parse.Walk(root, func(n parse.Node) {
		if st, ok := n.(*parse.NestedFuncStmt); ok && st.Decl != nil {
			nested[st.Decl] = true
			decls = append(decls, st.Decl)
		}
	})
	if len(decls) == 0 {
		return
	}

	// R-11-NEST-2 / -3: the only legal positions are a call's callee and
	// a call's argument.
	allowed := map[*parse.IdentExpr]bool{}
	parse.Walk(root, func(n parse.Node) {
		call, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		if id, ok := call.Func.(*parse.IdentExpr); ok {
			allowed[id] = true
		}
		// A type constructor stores its arguments (a collection element,
		// a group field): those are not loans.
		if c.isConstructorCallee(call.Func) {
			return
		}
		for _, arg := range call.Args {
			id, ok := arg.Value.(*parse.IdentExpr)
			if !ok {
				continue
			}
			argSym := c.cr.Refs[id]
			if argSym == nil || !nested[argSym.Decl] {
				continue
			}
			if !c.callRetainsArg(call, arg.Value) {
				allowed[id] = true
			}
		}
	})
	parse.Walk(root, func(n parse.Node) {
		id, ok := n.(*parse.IdentExpr)
		if !ok || allowed[id] {
			return
		}
		if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymFunction && nested[sym.Decl] {
			c.errorf(parse.NodeSpan(id), "E_TYPE",
				"nested function %q may only be called or passed to a function that does not retain it (§11.6 R-11-NEST-2)",
				sym.Name)
		}
	})

	inRoot := map[parse.Node]bool{}
	parse.Walk(root, func(n parse.Node) { inRoot[n] = true })
	for _, fd := range decls {
		inside := map[parse.Node]bool{}
		parse.Walk(fd, func(n parse.Node) { inside[n] = true })
		captured := func(id *parse.IdentExpr) *Symbol {
			sym := c.cr.Refs[id]
			if sym == nil || (sym.Kind != SymVariable && sym.Kind != SymParameter) || sym.Decl == nil {
				return nil
			}
			if !inRoot[sym.Decl] || inside[sym.Decl] {
				return nil
			}
			return sym
		}
		reported := map[*Symbol]bool{}
		parse.Walk(fd, func(n parse.Node) {
			var lhs parse.Expr
			switch st := n.(type) {
			case *parse.NameBindStmt:
				lhs = st.LHS
			case *parse.CompoundAssignStmt:
				lhs = st.LHS
			case *parse.IdentExpr:
				// R-11-NEST-7.
				if sym := captured(st); sym != nil && sym.Mutable && !reported[sym] {
					reported[sym] = true
					c.errorf(parse.NodeSpan(st), "E_MUTABLE_ESCAPE",
						"nested function %q may not capture the mutable %q; pass it as an argument instead (§11.6 R-11-NEST-7)",
						fd.Name.Name, sym.Name)
				}
				return
			default:
				return
			}
			if id, ok := lhs.(*parse.IdentExpr); ok {
				if sym := captured(id); sym != nil {
					c.errorf(parse.NodeSpan(id), "E_IMMUTABLE",
						"nested function %q cannot assign to the captured %q: capture is read-only (§11.6 R-11-NEST-5)",
						fd.Name.Name, sym.Name)
				}
			}
		})
	}
}

// isConstructorCallee reports whether fn names a type (a constructor
// call such as `List(...)` or `Point(x = 1)`), as opposed to a function.
func (c *checker) isConstructorCallee(fn parse.Expr) bool {
	var id *parse.IdentExpr
	switch f := fn.(type) {
	case *parse.IdentExpr:
		id = f
	case *parse.MemberExpr:
		return c.isConstructorCallee(f.Object) // qualified: Pkg.Type(...)
	default:
		return false
	}
	if sym := c.cr.Refs[id]; sym != nil {
		return sym.Kind == SymType
	}
	switch id.Name.Name {
	case "List", "Set", "Map", "PriorityQueue":
		return true
	}
	return false
}
