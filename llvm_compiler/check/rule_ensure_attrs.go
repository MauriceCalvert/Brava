package check

import "bravac/parse"

// checkEnsureAttrs enforces the postcondition attribute rules (finding
// #435):
//   - R-11-ENSURE-2: `f'result` is legal only in the `ensure` clauses of
//     the function `f` itself; anywhere else, or naming another function,
//     it is E_ATTR.
//   - R-11-ENSURE-3: `p'old` is legal only in an `ensure` clause and only
//     on a `mutable` parameter of that function (E_ATTR otherwise).
//   - R-11-ENSURE-7: a yield function takes only `ensure none`
//     (E_FUNCTION_FORM).
func (c *checker) checkEnsureAttrs() {
	allowed := map[*parse.AttrExpr]bool{}
	parse.Walk(c.file, func(n parse.Node) {
		fd, ok := n.(*parse.FunctionDecl)
		if !ok {
			return
		}
		if fd.Yields && hasPostcondition(fd.Ensures) {
			c.errorf(fd.Name.Span, "E_FUNCTION_FORM",
				"yield function %q has a postcondition: a generator has no single return to check it at; write `ensure none` (R-11-ENSURE-7)",
				fd.Name.Name)
		}
		mutables := map[string]bool{}
		for _, p := range fd.Params {
			if p.Mutable {
				mutables[p.Name.Name] = true
			}
		}
		for _, e := range fd.Ensures {
			parse.Walk(e, func(m parse.Node) {
				a, ok := m.(*parse.AttrExpr)
				if !ok {
					return
				}
				id, ok := a.X.(*parse.IdentExpr)
				if !ok {
					return
				}
				switch a.Attr.Name {
				case "result":
					if id.Name.Name == fd.Name.Name {
						allowed[a] = true
					}
				case "old":
					if mutables[id.Name.Name] {
						allowed[a] = true
					}
				}
			})
		}
	})
	parse.Walk(c.file, func(n parse.Node) {
		a, ok := n.(*parse.AttrExpr)
		if !ok || allowed[a] {
			return
		}
		switch a.Attr.Name {
		case "result":
			c.errorf(parse.NodeSpan(a), "E_ATTR",
				"`'result` is legal only in the function's own `ensure` clause, as `f'result` with `f` that function's name (R-11-ENSURE-2)")
		case "old":
			c.errorf(parse.NodeSpan(a), "E_ATTR",
				"`'old` is legal only in an `ensure` clause, on a `mutable` parameter of that function (R-11-ENSURE-3)")
		}
	})
}

// hasPostcondition reports an `ensure` clause other than `ensure none`.
func hasPostcondition(ensures []parse.Expr) bool {
	for _, e := range ensures {
		if _, ok := e.(*parse.NoneLit); ok {
			continue
		}
		if id, ok := e.(*parse.IdentExpr); ok && id.Name.Name == "none" {
			continue
		}
		return true
	}
	return false
}
