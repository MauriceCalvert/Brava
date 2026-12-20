package check

import "bravac/parse"

// queryOnlySteps are the names of Query's functions (§17.2) that no other
// package declares: the query chain's steps are Query's functions on any
// Iterable (R-09-QUERY-1, §9.6.5), so writing one — in method form
// `xs.where(...)` or free form — needs `use Query` (R-12-PRELUDE-3,
// finding #1265). `then_by_descending` is the chain's descending
// secondary key, a step of the same chain.
var queryOnlySteps = map[string]bool{
	"where": true, "distinct": true, "distinct_by": true, "at": true, "union": true,
	"select": true, "flat_map": true, "order_by": true, "order_by_descending": true,
	"then_by": true, "then_by_descending": true, "reverse": true, "sum": true,
	"average": true, "min_by": true, "max_by": true, "reduce": true, "any": true,
	"all": true, "first_or": true, "last_or": true, "single": true, "single_or": true,
	"skip": true, "take_while": true, "skip_while": true, "chunk": true,
	"group_by": true, "zip": true, "indexed": true, "pairs": true, "windows": true,
	"to_collection": true, "to_sequence": true,
}

// querySourceSteps are Query's functions whose names another package's
// operations share: Query's form is the one over a List or another
// Iterable source (`xs.take(3)`, `xs.min()`, `xs.to_set()`; a Set is an
// Iterable); Collections' `take` of a Map, `difference` / `intersect` of
// a Set, the two-value `min(a, b)` and a bounded collection's `to_list`
// (its unbounded counterpart, R-17-BOUNDED-2) are not Query's. This
// supersedes FX6's reading (#1161) that the aggregate `max(xs)` needs no
// `use Query`: it is Query's `max` (§17.2), R-12-PRELUDE-3.
var querySourceSteps = map[string]bool{
	"take": true, "min": true, "max": true, "difference": true, "intersect": true,
	"to_list": true, "to_set": true,
}

// ruleQueryUse rejects a call of a Query function in a unit that does not
// `use Query` (R-12-PRELUDE-3: every package but Core needs its `use`):
// E_UNRESOLVED_IDENTIFIER with the missing import named (R-12-RESOLVE-IDENT-1,
// R-12-SUGGEST-1). A name the unit itself declares, or that resolves to
// another package's function for these arguments, is not Query's.
func (c *checker) ruleQueryUse(call *parse.CallExpr) {
	if c.scope == nil || c.queryUseReported[call] {
		return
	}
	var name string
	var src parse.Expr
	nargs := len(call.Args)
	switch f := call.Func.(type) {
	case *parse.MemberExpr:
		if obj, ok := f.Object.(*parse.IdentExpr); ok {
			if s := c.cr.Refs[obj]; s == nil || s.Kind == SymPackage || s.Kind == SymType || s.Kind == SymGateway {
				return
			}
		}
		if tc, ok := f.Object.(*parse.CallExpr); ok {
			if id, ok := tc.Func.(*parse.IdentExpr); ok {
				if s := c.cr.Refs[id]; s == nil || s.Kind == SymType || s.Kind == SymTypeParam {
					return // a type's operation (`List(T).fill`)
				}
			}
		}
		name, src = f.Member.Name, f.Object
	case *parse.IdentExpr:
		if nargs == 0 || call.Args[0].Name.Name != "" {
			return
		}
		name, src = f.Name.Name, call.Args[0].Value
		nargs--
	default:
		return
	}
	only := queryOnlySteps[name]
	if !only && !querySourceSteps[name] {
		return
	}
	// resolved to a declaration that is not Query's (the unit's own, a
	// used package's, a field of the receiver): not this rule's
	for _, s := range []*Symbol{c.cr.MethodOverload[call], c.cr.Overload[call], c.cr.ForeignMethods[call], c.cr.CoreMethodOverload[call]} {
		if s != nil && s.Decl != nil && !InCorePackage(s, "Query", "Collections") {
			return
		}
	}
	if c.inPackage("Query") {
		return // Query's own functions, in Query
	}
	if c.fileUses("Query") {
		return // `use Query`: its functions, compiler-provided ones included
	}
	for _, s := range c.scope.LookupAll(name) {
		if s == nil {
			continue
		}
		if (s.Scope != nil && s.Scope.Kind == ScopeUniverse) || InCorePackage(s, "Collections") {
			continue
		}
		return // Query's (`use Query`, or Query itself), the unit's own or another package's function
	}
	recv := c.cr.TypeOf[src]
	if recv == nil || recv.Kind == TkBad {
		recv = c.cr.ExprTypes[src]
	}
	if recv != nil && recv.Kind == TkRef && recv.Elem != nil {
		recv = recv.Elem
	}
	for _, f := range fieldsOf(recv) {
		if f.Name == name {
			return
		}
	}
	if !only {
		if recv == nil || IsBounded(recv) {
			return
		}
		// a List, a Set, a range value or another Iterable (a Map's
		// entries for the conversions); a Set's `difference` /
		// `intersect` are Collections'
		source := recv.Kind == TkSequence || IsIterableContract(c.cr, recv) || IsRangeValue(recv)
		switch name {
		case "min", "max":
			source = (source || recv.Kind == TkSet) && nargs == 0
		case "take":
			source = source || recv.Kind == TkSet
		case "to_list", "to_set":
			source = source || recv.Kind == TkSet || recv.Kind == TkCollection
		}
		if !source {
			return
		}
	}
	if c.queryUseReported == nil {
		c.queryUseReported = map[*parse.CallExpr]bool{}
	}
	c.queryUseReported[call] = true
	span := parse.NodeSpan(call)
	if m, ok := call.Func.(*parse.MemberExpr); ok {
		span = m.Member.Span
	}
	c.errorf(span, "E_UNRESOLVED_IDENTIFIER",
		"unresolved identifier %q: this name is exported by package `Query`; add `use Query` to the imports of this file (R-12-PRELUDE-3)",
		name)
	c.diags[len(c.diags)-1].AddUse = "Query"
}

func fieldsOf(t *TypeInfo) []Field {
	if t == nil {
		return nil
	}
	return t.Fields
}

// inPackage reports whether the unit being checked is the package name.
func (c *checker) inPackage(name string) bool {
	if c.file == nil {
		return false
	}
	for _, d := range c.file.Decls {
		if pd, ok := d.(*parse.PackageDecl); ok && len(pd.Name) == 1 && pd.Name[0].Name == name {
			return true
		}
	}
	return false
}

// fileUses reports whether the unit says `use name` (at its head, or in
// its package or gateway body).
func (c *checker) fileUses(name string) bool {
	if c.file == nil {
		return false
	}
	var walk func(ds []parse.Node) bool
	walk = func(ds []parse.Node) bool {
		for _, d := range ds {
			switch x := d.(type) {
			case *parse.UseDecl:
				if len(x.Path) == 1 && x.Path[0].Name == name {
					return true
				}
			case *parse.PackageDecl:
				if walk(x.Decls) {
					return true
				}
			case *parse.GatewayDecl:
				if walk(x.Decls) {
					return true
				}
			}
		}
		return false
	}
	return walk(c.file.Decls)
}
