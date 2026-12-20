package check

import "bravac/parse"

// ruleReleasableSet enforces §15.4.3 R-15-WITH-25 / E_RELEASABLE_SET: a
// Set's element type is never Releasable. A Set orders its elements and
// identifies equal ones (R-07-COLL-4); a handle is an owned resource,
// identified by itself, with no order. Every written `Set(T)` whose T is
// Releasable is rejected, and so is a `Set(…)` construction whose
// arguments are Releasable.
func (c *checker) ruleReleasableSet() {
	if c.file == nil {
		return
	}
	parse.Walk(c.file, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.UnionTypeBody:
			// R-15-WITH-26: a union holds no Releasable value.
			for _, m := range x.Members {
				rel := m.Type != nil && c.containsRelTypeIn(c.scope, m.Type)
				for _, f := range m.Fields {
					rel = rel || c.containsRelTypeIn(c.scope, f.Typ)
				}
				if rel {
					c.errorf(m.Span, "E_RELEASABLE_LEAK",
						"union member %q holds a Releasable value; a declared union is not an owner, and no `with` arm takes one apart (R-15-WITH-26, R-15-WITH-3)", m.Name.Name)
				}
			}
		case *parse.ParamType:
			if simpleTypeName(x.Base) != "Set" || len(x.Args) != 1 {
				return
			}
			if c.containsRelTypeIn(c.scope, x.Args[0]) {
				c.errorf(parse.NodeSpan(x), "E_RELEASABLE_SET",
					"a Set element type cannot be Releasable; a handle has no order (R-15-WITH-25, R-07-COLL-4)")
			}
		case *parse.CallExpr:
			id, ok := x.Func.(*parse.IdentExpr)
			if !ok || id.Name.Name != "Set" {
				return
			}
			if sym := c.cr.Refs[id]; sym == nil || sym.Kind != SymType {
				return
			}
			for _, a := range x.Args {
				if c.containsRelTI(c.cr.TypeOf[a.Value], map[*TypeInfo]bool{}) {
					c.errorf(x.Span, "E_RELEASABLE_SET",
						"a Set element cannot be Releasable; a handle has no order (R-15-WITH-25, R-07-COLL-4)")
					return
				}
			}
		}
	})
}

// isTakeCall reports whether e is a call of the Map operation `take`
// (R-17-MAP-10): `take(mutable m, k)` with m a Map.
func (c *checker) isTakeCall(e parse.Expr) bool {
	ce, ok := e.(*parse.CallExpr)
	if !ok || len(ce.Args) != 2 || !ce.Args[0].Mutable {
		return false
	}
	id, ok := ce.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "take" {
		return false
	}
	ti := c.cr.TypeOf[ce.Args[0].Value]
	return ti != nil && ti.Kind == TkCollection
}
