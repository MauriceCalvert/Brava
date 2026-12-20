package check

import "bravac/parse"

// ruleComposeCollision enforces R-06-COMPOSE-2 / §6.3: a composed
// contract `Combined is A, B` is rejected when two base contracts
// declare the same function name and Combined does not provide a
// resolving implementation. The rule pairs with R-05-BARE-2 below
// for cross-decl bare-variant ambiguity.
func (c *checker) ruleComposeCollision(d *parse.ContractDecl) {
	if d == nil || len(d.Bases) < 2 {
		return
	}
	bases := contractBases(d, c.scope)
	if len(bases) < 2 {
		return
	}
	own := make(map[string]bool, len(d.Funcs))
	for _, fn := range d.Funcs {
		own[fn.Name.Name] = true
	}
	seen := make(map[string][]*TypeInfo)
	for _, b := range bases {
		for _, m := range c.cr.Contracts.Required[b] {
			seen[m.Name] = append(seen[m.Name], b)
		}
	}
	for name, srcs := range seen {
		if own[name] || len(dedupTypeInfo(srcs)) < 2 {
			continue
		}
		c.errorf(parse.NodeSpan(d.Bases[0]), "E_NAME_AMBIGUOUS", // the contract list (#620)
			"composed contract %q inherits %q from multiple bases without resolving it",
			d.Name.Name, name)
		return
	}
}

// ruleBareUnionVariant enforces R-05-BARE-2 / §5.2.1: when two
// union types both declare a variant with the same bare name, any
// unqualified reference to that name is ambiguous. The rule walks
// the file collecting variant-name → unions and then scans every
// identifier expression and attribute base for an ambiguous bare
// reference.
func (c *checker) ruleBareUnionVariant(f *parse.File) {
	if f == nil {
		return
	}
	homes := collectUnionVariants(f)
	if len(homes) == 0 {
		return
	}
	ambig := make(map[string]int, len(homes))
	for name, list := range homes {
		if len(list) > 1 {
			ambig[name] = len(list)
		}
	}
	if len(ambig) == 0 {
		return
	}
	w := &astWalker{exprPred: func(e parse.Expr) bool {
		switch x := e.(type) {
		case *parse.AttrExpr:
			if id, ok := x.X.(*parse.IdentExpr); ok {
				if _, bad := ambig[id.Name.Name]; bad {
					c.errorf(id.Name.Span, "E_NAME_AMBIGUOUS",
						"bare variant name %q is declared by multiple union types; qualify it",
						id.Name.Name)
				}
			}
		}
		return false
	}}
	for _, d := range f.Decls {
		if fd, ok := d.(*parse.FunctionDecl); ok && fd.Body != nil {
			w.walkBlock(fd.Body)
		}
	}
}

// collectUnionVariants builds a map of variant-name to the list of
// union types declaring it. Only top-level TypeDecls whose body is
// a variant list contribute.
func collectUnionVariants(f *parse.File) map[string][]string {
	out := make(map[string][]string)
	for _, d := range f.Decls {
		td, ok := d.(*parse.TypeDecl)
		if !ok {
			continue
		}
		ub, ok := td.Body.(*parse.UnionTypeBody)
		if !ok || !ub.VariantList {
			// A union of existing types declares no variant names.
			continue
		}
		for _, m := range ub.Members {
			out[m.Name.Name] = append(out[m.Name.Name], td.Name.Name)
		}
	}
	return out
}
