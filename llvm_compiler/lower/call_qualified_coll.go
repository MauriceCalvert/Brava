package lower

import (
	"strings"

	"bravac/check"
	"bravac/parse"
)

// collectionsQualifiedAsBare returns the bare form `f(args)` of a
// package-qualified call `Collections.f(args)` (R-05-BARE-*: the qualified
// and the bare spelling name the same function), or nil. The Collections
// operations are lowered by name from the bare call shape (is_empty,
// count, first, ...), so the qualified call reuses that path; the
// checker's per-call facts are copied to the synthetic call (finding
// #672: `Collections.is_empty(xs)` was an unknown function).
func (l *lowerer) collectionsQualifiedAsBare(x *parse.CallExpr) *parse.CallExpr {
	me, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return nil
	}
	obj, ok := me.Object.(*parse.IdentExpr)
	if !ok || obj.Name.Name != "Collections" {
		return nil
	}
	pkg := l.cr.Refs[obj]
	if pkg == nil || pkg.Kind != check.SymPackage {
		return nil
	}
	id := &parse.IdentExpr{Span: me.Span, Name: me.Member}
	if sym := l.cr.Overload[x]; sym != nil {
		l.cr.Refs[id] = sym
	} else if pkg.Members != nil {
		if ms := pkg.Members.Symbols[me.Member.Name]; len(ms) > 0 {
			l.cr.Refs[id] = ms[0]
		}
	}
	return l.bareCopy(x, id)
}

// methodQueryAsFree returns the free form `f(recv, args)` of a
// method-style call `recv.f(args)` of a bodied Query function
// (`xs.distinct()`, `gen().flat_map(twice)`): the method form names the
// same function (R-09-QUERY-1), and the free form is the one whose
// generic instance the lowerer builds (finding #672). Combinators the
// lowerer fuses inline (where, select, order_by, ...) keep their own
// path (lowerQueryDSLCall), so only the names it does not handle are
// rewritten.
func (l *lowerer) methodQueryAsFree(x *parse.CallExpr) *parse.CallExpr {
	me, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return nil
	}
	switch me.Member.Name {
	case "distinct", "first_or", "last_or", "single_or", "reduce", "skip":
	case "union", "intersect", "difference", "zip":
		// Query's over a List (finding #1265); a Set's intersect /
		// difference are Collections'
		if rt := libView(l.cr.TypeOf[me.Object]); rt == nil || rt.Kind != check.TkSequence {
			return nil
		}
	case "contains":
		// A stream's `gen().contains(e)` is Query's contains, as its free
		// form (FX8: no method lowering).
		if !isYieldCall(l.cr, me.Object) {
			return nil
		}
	default:
		return nil
	}
	if obj, ok := me.Object.(*parse.IdentExpr); ok {
		if s := l.cr.Refs[obj]; s != nil && (s.Kind == check.SymPackage || s.Kind == check.SymType) {
			return nil
		}
	}
	// The overload the checker picked by arity and argument types
	// (finding #1160); the arity lookup only serves a call the checker
	// left unresolved, and finds the overload of that arity or nothing.
	sym := l.cr.CoreMethodOverload[x]
	if sym == nil {
		sym = l.cr.MethodOverload[x]
	}
	if sym == nil {
		sym = l.cr.Overload[x]
	}
	if sym == nil {
		sym = l.cr.ForeignMethods[x] // (`a.union(b)`, finding #1265)
	}
	if sym == nil {
		sym = l.importedPackageFuncArity("Query", me.Member.Name, len(x.Args)+1)
	}
	if sym != nil {
		if _, ok := sym.Decl.(*parse.FunctionDecl); !ok || !check.IsPackageMember(sym, "Query") {
			return nil
		}
	} else if e, ok := l.knownFuncs[me.Member.Name]; !ok || e.overloadDecl == nil {
		// The checker types the DSL method form without a symbol; the
		// bare name's registration is the Query function.
		return nil
	}
	id := &parse.IdentExpr{Span: me.Span, Name: me.Member}
	if sym != nil {
		l.cr.Refs[id] = sym
	}
	nx := l.bareCopy(x, id)
	nx.Args = append([]parse.Argument{{Value: me.Object}}, x.Args...)
	if sym != nil && l.cr.Overload != nil {
		l.cr.Overload[nx] = sym
	}
	return nx
}

// importedPackageFuncArity returns the function symbol name of package pkg,
// imported by some scope of the program, restricted to the
// overload taking arity parameters (`xs.first_or()` is the one-parameter
// first_or, R-17-QUERY), or nil: an overload of another arity is never
// the callee (finding #1160: `xs.last_or()` against the predicate form
// called it with an uninitialised predicate).
func (l *lowerer) importedPackageFuncArity(pkg, name string, arity int) *check.Symbol {
	for _, s := range l.cr.Scopes {
		for ; s != nil; s = s.Parent {
			for _, imp := range s.Imports {
				for _, sym := range imp.Symbols[name] {
					if sym != nil && sym.Kind == check.SymFunction && check.IsPackageMember(sym, pkg) {
						if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && len(fd.Params) == arity {
							return sym
						}
					}
				}
			}
		}
	}
	return nil
}

// bareCopy is x with callee id, carrying the checker's per-call facts.
func (l *lowerer) bareCopy(x *parse.CallExpr, id *parse.IdentExpr) *parse.CallExpr {
	me := x.Func.(*parse.MemberExpr)
	nx := *x
	nx.Func = id
	if t, ok := l.cr.TypeOf[x]; ok {
		l.cr.TypeOf[&nx] = t
	}
	if t, ok := l.cr.TypeOf[me]; ok {
		l.cr.TypeOf[id] = t
	}
	if s, ok := l.cr.Overload[x]; ok {
		l.cr.Overload[&nx] = s
	}
	if s, ok := l.cr.MethodOverload[x]; ok {
		l.cr.MethodOverload[&nx] = s
	}
	return &nx
}

// freeAggregateAsMethod returns the method form `s.max()` of the free
// call `max(s)` of a List or Set s, or nil (finding #1161). Without
// `use Query` the name binds the universe min / max, whose lowering
// served only scalar pairs: `max(xs)` built a program that panicked
// "builtin 'max' not yet implemented". The free and the method form
// name the same aggregate (docs/spec/chain.md, R-17-QUERY-1), so the
// call lowers as the method form does.
func (l *lowerer) freeAggregateAsMethod(x *parse.CallExpr) *parse.CallExpr {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || len(x.Args) != 1 || x.Args[0].Name.Name != "" || x.Args[0].Mutable {
		return nil
	}
	switch id.Name.Name {
	case "min", "max":
	case "to_list":
		// `to_list(s)` of a List, Set or yield stream is `s.to_list()`
		// (R-17-QUERY-7, chain.md; FX8: the free form had no lowering).
		// A BoundedList's is its counterpart conversion
		// (lowerBoundedConversion).
		if t := l.cr.TypeOf[x.Args[0].Value]; check.IsBounded(t) && t.Kind == check.TkSequence {
			return nil
		}
	default:
		return nil
	}
	sym := l.cr.Overload[x]
	if sym == nil {
		sym = l.cr.Refs[id]
	}
	if sym == nil || sym.Kind != check.SymFunction || sym.Decl != nil && !check.InCorePackage(sym, "Query") {
		return nil // a user's min / max keeps its call
	}
	// Query's one-parameter min / max is the same aggregate: its erased
	// instance compared the slots signed (a Word64 past 2**63 read
	// negative, FX7 sweep), the method form compares by the element type.
	t := l.cr.TypeOf[x.Args[0].Value]
	if (t == nil || (t.Kind != check.TkSequence && t.Kind != check.TkSet)) && !isYieldCall(l.cr, x.Args[0].Value) {
		return nil
	}
	me := &parse.MemberExpr{Span: id.Span, Object: x.Args[0].Value, Member: id.Name}
	nx := *x
	nx.Func = me
	nx.Args = nil
	if rt, ok := l.cr.TypeOf[x]; ok {
		l.cr.TypeOf[&nx] = rt
	}
	return &nx
}

// argShapes names the argument types of x for a diagnostic.
func (l *lowerer) argShapes(x *parse.CallExpr) string {
	var out []string
	for _, a := range x.Args {
		out = append(out, check.DisplayName(l.cr, l.cr.TypeOf[a.Value]))
	}
	return strings.Join(out, ", ")
}
