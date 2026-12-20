package check

import "bravac/parse"

// Group invariants of imported groups (R-04-INV-5, finding #1343 item 4).
//
// The parser states the clauses of R-04-INV-3 for the functions of the unit that declares the
// group (parse.expandGroupInvariants). A group of another package is known only after the `use`
// clauses are resolved, so the resolver states the same clauses for a function whose parameter or
// result type names an imported group: `require P.group_invariant_of_g(p)` (the predicate the
// group's own package generated, R-04-INV-2), and the matching `ensure`. A body then relies on the
// invariant of what it receives and proves it of what it returns; a caller proves it of each
// argument.

// importedInvariantFinder is the parse.GroupFinder of the groups visible from scope: it follows the
// type's name through the scope (a qualified `P.G` through the package P), and takes a group only
// when its generated predicate is the one visible next to it.
func importedInvariantFinder(scope *Scope) parse.GroupFinder {
	return func(t parse.TypeExpr) (*parse.GroupDecl, []parse.Ident) {
		n, ok := t.(*parse.NamedType)
		if !ok || n.Value != nil || len(n.Name) == 0 {
			return nil, nil
		}
		look := scope // where the predicate is looked up: next to the type
		cur := scope.Lookup(n.Name[0].Name)
		for i := 1; i < len(n.Name); i++ { // `P.G`, `A.B.G`: walk the package path
			if cur == nil || cur.Kind != SymPackage || cur.Members == nil {
				return nil, nil
			}
			look = cur.Members
			cur = look.Lookup(n.Name[i].Name)
		}
		if cur == nil || cur.Kind != SymType {
			return nil, nil
		}
		g, ok := cur.Decl.(*parse.GroupDecl)
		if !ok || len(g.Invariants) == 0 || len(g.Params) != 0 {
			return nil, nil
		}
		pred := look.Lookup(parse.GroupInvariantName(g.Name.Name))
		if pred == nil || pred.Kind != SymFunction {
			return nil, nil
		}
		if fd, ok := pred.Decl.(*parse.FunctionDecl); !ok || fd.InvariantOf != g.Name.Name {
			return nil, nil
		}
		if cur.Scope != nil && pred.Scope != nil && cur.Scope != pred.Scope {
			return nil, nil
		}
		return g, n.Name[:len(n.Name)-1]
	}
}
