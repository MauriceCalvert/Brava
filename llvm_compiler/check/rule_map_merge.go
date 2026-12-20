package check

import "bravac/parse"

// ruleMapMergeResolver is R-17-MAP-12 (finding #2291, ruling R44): a merge
// of two Maps names its resolver, `merge(a, b, resolve = f)`; a key in
// both is decided by f, never by a side picked silently. A Core merge of
// Maps (bare, qualified `Collections.merge`, or the method form
// `a.merge(b)`) with no resolver is E_TYPE. A merge the program declares
// itself is its own function and is not concerned.
func (c *checker) ruleMapMergeResolver(x *parse.CallExpr) {
	var recv parse.Expr
	operands := len(x.Args)
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		if f.Name.Name != "merge" || len(x.Args) == 0 {
			return
		}
		sym := c.cr.Overload[x]
		if sym == nil {
			sym = c.cr.Refs[f]
		}
		if sym == nil || sym.Kind != SymFunction || (sym.Decl != nil && !InCorePackage(sym, "Collections")) {
			return
		}
		recv = x.Args[0].Value
	case *parse.MemberExpr:
		if f.Member.Name != "merge" {
			return
		}
		if obj, ok := f.Object.(*parse.IdentExpr); ok {
			if pkg := c.cr.Refs[obj]; pkg != nil && pkg.Kind == SymPackage {
				if pkg.Name != "Collections" || len(x.Args) == 0 {
					return
				}
				recv = x.Args[0].Value
				break
			}
		}
		if recv == nil {
			// the method form: the receiver is the first operand
			if sym := c.cr.MethodOverload[x]; sym != nil && sym.Decl != nil && !InCorePackage(sym, "Collections") {
				return
			}
			recv = f.Object
			operands++
		}
	default:
		return
	}
	at := LibraryCollectionView(c.cr.TypeOf[recv])
	if at == nil || at.Kind != TkCollection {
		return
	}
	for _, a := range x.Args {
		if a.Name.Name == "resolve" {
			return
		}
	}
	if operands >= 3 {
		return
	}
	c.errorf(x.Span, "E_TYPE",
		"a merge of two Maps names its resolver: merge(a, b, resolve = f), where f(key, value_in_a, value_in_b) gives the value of a key in both; no merge picks a side silently (R-17-MAP-12, R-17-MAP-4)")
}
