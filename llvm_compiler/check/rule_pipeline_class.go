package check

import "bravac/parse"

// lazyQueryOps are the query operations that yield a lazy pipeline
// (§9.6, §17.2); a call chain ending in one of them is a pipeline.
// Terminal operations (count, sum, first_or, any, ...) and explicit
// materialisers consume the pipeline in place.
var lazyQueryOps = map[string]bool{
	"where": true, "select": true, "order_by": true, "order_by_descending": true,
	"then_by": true, "take": true, "skip": true, "distinct": true,
	"flat_map": true, "chunk": true, "at": true,
}

// rulePipelineClass enforces R-09-QUERY-12 and R-09-QUERY-13 (finding
// #437) over a top-level function and every nested function in it.
//
// A pipeline that captures a `mutable` local or parameter, or calls a
// nested function, is second-class (R-09-QUERY-12): it may be the source
// of a `for`, a call argument, or an immediate materialisation into a
// concrete collection. Binding it to an `Iterable` variable or
// returning it as an `Iterable` is E_PIPELINE_ESCAPE.
//
// While a `for` consumes a second-class pipeline, a `mutable` binding it
// captures may not be assigned or lent (R-09-QUERY-13):
// E_PIPELINE_SOURCE_MODIFIED.
func (c *checker) rulePipelineClass(root *parse.FunctionDecl) {
	nested := map[parse.Node]bool{}
	fns := []*parse.FunctionDecl{root}
	parse.Walk(root, func(n parse.Node) {
		if st, ok := n.(*parse.NestedFuncStmt); ok && st.Decl != nil {
			nested[st.Decl] = true
			fns = append(fns, st.Decl)
		}
	})
	// Each return belongs to the innermost function declaring it: walk
	// the nested functions first and claim their returns.
	owner := map[*parse.ReturnStmt]*parse.FunctionDecl{}
	for i := len(fns) - 1; i >= 0; i-- {
		fd := fns[i]
		parse.Walk(fd, func(n parse.Node) {
			if r, ok := n.(*parse.ReturnStmt); ok {
				if _, claimed := owner[r]; !claimed {
					owner[r] = fd
				}
			}
		})
	}

	parse.Walk(root, func(n parse.Node) {
		switch st := n.(type) {
		case *parse.TypedVarDecl:
			c.pipelineEscape(st.Init, st.Typ, nested, "bound to the Iterable variable "+st.Name.Name)
		case *parse.MutableVarDecl:
			c.pipelineEscape(st.Init, st.Typ, nested, "bound to the Iterable variable "+st.Name.Name)
		case *parse.NameBindStmt:
			if id, ok := st.LHS.(*parse.IdentExpr); ok {
				c.pipelineEscape(st.RHS, declaredTypeExpr(c.cr, id), nested, "assigned to the Iterable variable "+id.Name.Name)
			}
		case *parse.ReturnStmt:
			fd := owner[st]
			if fd != nil && len(st.Values) == len(fd.Returns) {
				for i, v := range st.Values {
					c.pipelineEscape(v, fd.Returns[i], nested, "returned as an Iterable")
				}
			}
		case *parse.ForStmt:
			captured, second := c.secondClassPipeline(st.Iter, nested)
			if !second || len(captured) == 0 || st.Body == nil {
				return
			}
			c.pipelineSourceModified(st.Body, captured)
		}
	})
}

// pipelineEscape reports E_PIPELINE_ESCAPE when e is a second-class
// pipeline flowing into a slot whose declared type is Iterable.
func (c *checker) pipelineEscape(e parse.Expr, target parse.TypeExpr, nested map[parse.Node]bool, where string) {
	if e == nil || !isIterableTypeExpr(target) {
		return
	}
	captured, second := c.secondClassPipeline(e, nested)
	if !second {
		return
	}
	why := "calls a nested function"
	if len(captured) > 0 {
		why = "captures the mutable binding " + captured[0].Name
	}
	c.errorf(parse.NodeSpan(e), "E_PIPELINE_ESCAPE",
		"this pipeline %s, so it may only be a for source, a call argument or materialised into a concrete collection; it cannot be %s (R-09-QUERY-12)",
		why, where)
}

// secondClassPipeline reports whether e is a pipeline that captures a
// `mutable` binding or calls a nested function, and which mutable
// bindings it captures.
func (c *checker) secondClassPipeline(e parse.Expr, nested map[parse.Node]bool) ([]*Symbol, bool) {
	if !isPipelineExpr(e) {
		return nil, false
	}
	var captured []*Symbol
	seen := map[*Symbol]bool{}
	callsNested := false
	parse.Walk(e, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.IdentExpr:
			sym := c.cr.Refs[x]
			if sym == nil {
				return
			}
			if sym.Mutable && (sym.Kind == SymVariable || sym.Kind == SymParameter) && !seen[sym] {
				seen[sym] = true
				captured = append(captured, sym)
			}
			if sym.Kind == SymFunction && nested[sym.Decl] {
				callsNested = true
			}
		}
	})
	return captured, len(captured) > 0 || callsNested
}

// isPipelineExpr reports whether e's outermost operation is a lazy query
// operation, in method (`xs.where(p)`) or free (`where(xs, p)`) form.
func isPipelineExpr(e parse.Expr) bool {
	if ix, ok := e.(*parse.IndexExpr); ok {
		return ix.Via == "at" // `xs.at(keys)`, desugared by the parser
	}
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	switch f := call.Func.(type) {
	case *parse.MemberExpr:
		return lazyQueryOps[f.Member.Name]
	case *parse.IdentExpr:
		// `at` is a query only in method form (`xs.at(keys)`, desugared by
		// the parser); a free `at(xs, i)` is an ordinary function.
		return f.Name.Name != "at" && lazyQueryOps[f.Name.Name] && len(call.Args) >= 2
	}
	return false
}

func isIterableTypeExpr(te parse.TypeExpr) bool {
	pt, ok := te.(*parse.ParamType)
	if !ok {
		return false
	}
	nt, ok := pt.Base.(*parse.NamedType)
	return ok && len(nt.Name) >= 1 && nt.Name[len(nt.Name)-1].Name == "Iterable"
}

// pipelineSourceModified reports every assignment to, or `mutable` loan
// of, a captured binding inside the consuming loop's body.
func (c *checker) pipelineSourceModified(body *parse.Block, captured []*Symbol) {
	in := map[*Symbol]bool{}
	for _, s := range captured {
		in[s] = true
	}
	report := func(at parse.Node, sym *Symbol, how string) {
		c.errorf(parse.NodeSpan(at), "E_PIPELINE_SOURCE_MODIFIED",
			"%s %q while the enclosing for loop consumes a pipeline that captures it (R-09-QUERY-13)",
			how, sym.Name)
	}
	parse.Walk(body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.NameBindStmt:
			if sym := c.rootSymbol(x.LHS); sym != nil && in[sym] {
				report(x, sym, "assigns")
			}
		case *parse.CompoundAssignStmt:
			if sym := c.rootSymbol(x.LHS); sym != nil && in[sym] {
				report(x, sym, "assigns")
			}
		case *parse.DestructureStmt:
			for _, name := range x.Names {
				for _, s := range captured {
					if s.Name == name.Name {
						report(x, s, "assigns")
					}
				}
			}
		case *parse.CallExpr:
			for _, a := range x.Args {
				if !a.Mutable {
					continue
				}
				if sym := c.rootSymbol(a.Value); sym != nil && in[sym] {
					report(a.Value, sym, "lends")
				}
			}
		}
	})
}

// rootSymbol is the symbol of the variable at the root of a target path
// (`xs`, `xs[i]`, `p.field`).
func (c *checker) rootSymbol(e parse.Expr) *Symbol {
	for {
		switch x := e.(type) {
		case *parse.IdentExpr:
			return c.cr.Refs[x]
		case *parse.MemberExpr:
			e = x.Object
		case *parse.IndexExpr:
			e = x.Array
		default:
			return nil
		}
	}
}
