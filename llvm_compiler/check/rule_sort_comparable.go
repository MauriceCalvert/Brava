package check

import "bravac/parse"

// ruleSortComparable enforces R-07-PARAM-3 (E_CONTRACT_MISSING) at a call
// of the library `sort(items: List(T: Comparable))` (§17.1.1,
// R-17-LIST-9): the element type must have an order. A group or class has
// one when it declares Comparable or has a user `function "<"(a: E, b:
// E)`; a Boolean or an enumeration not declared Comparable has none
// (R-02-ENUM-5). ruleGenericCallContract checks user generic functions;
// the library signature is bodyless, and its placeholder sits inside
// `List(T)`, so this rule supplies the check (finding #560).
func (c *checker) ruleSortComparable(call *parse.CallExpr) {
	if call == nil {
		return
	}
	var recv parse.Expr
	var name string
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		// The aggregates `min(xs)` / `max(xs)` and `to_set(xs)` need the
		// order too (R-17-QUERY-22/23/30; FX7 sweep: an `@T` element
		// reached the lowering and crashed the compiler).
		if !orderedCollOps[f.Name.Name] || len(call.Args) == 0 ||
			f.Name.Name != "sort" && len(call.Args) != 1 {
			return
		}
		recv, name = call.Args[0].Value, f.Name.Name
	case *parse.MemberExpr:
		if !orderedCollOps[f.Member.Name] || f.Member.Name != "sort" && len(call.Args) != 0 || c.isPackageObject(f.Object) {
			return
		}
		recv, name = f.Object, f.Member.Name
	default:
		return
	}
	if fd := c.calleeDecl(call); fd != nil && fd.Body != nil && !c.coreCallee(call) {
		return // a user `sort`: ruleGenericCallContract checks it
	}
	elem := c.collElemOf(recv)
	if elem == nil {
		elem = seqElementType(c.cr.TypeOf[recv])
	}
	if elem == nil && len(call.Args) > 0 {
		// An inline literal `sort(List(a, b))` carries the
		// unparameterised List type; its element is its first element's.
		if lit, ok := recv.(*parse.CallExpr); ok && len(lit.Args) > 0 {
			if id, ok := lit.Func.(*parse.IdentExpr); ok && id.Name.Name == "List" {
				elem = c.cr.TypeOf[lit.Args[0].Value]
			}
		}
	}
	if elem == nil {
		return
	}
	switch elem.Kind {
	case TkGroup, TkClass:
		if typeDeclaresContract(c.cr, elem, "Comparable") || c.hasUserLess(elem) {
			return
		}
	case TkBoolean:
	case TkRef:
		// An optional `@T` satisfies no ordering contract (§6.4 table;
		// finding #1005).
	case TkEnum:
		if elem.EnumComparable {
			return
		}
		if elem.EnumCyclic {
			c.errorf(parse.NodeSpan(recv), "E_MODULAR_ORDER",
				"%s orders its elements, and %q is a cyclic enumeration, which has no order: sort by its position, `T'ordinal`, if the cut is what is meant (R-02-CYCLIC-1, R-02-MOD-5)",
				name, DisplayName(c.cr, elem))
			return
		}
	default:
		if modularOf(elem) != nil {
			c.errorf(parse.NodeSpan(recv), "E_MODULAR_ORDER",
				"%s orders its elements, and %q is a type on a modular scale, a circle, which has no order; sort by residue, `p / S`, if the cut is what is meant (R-02-MOD-5)",
				name, DisplayName(c.cr, elem))
		}
		return
	}
	c.errorf(parse.NodeSpan(recv), "E_CONTRACT_MISSING",
		"%s requires the element type to satisfy Comparable; %q does not and has no `<` (R-07-PARAM-3, R-17-LIST-9)",
		name, DisplayName(c.cr, elem))
}

// orderedCollOps names the collection operations whose element type must
// be Comparable.
var orderedCollOps = map[string]bool{"sort": true, "min": true, "max": true, "to_set": true}

// hasUserLess reports whether a user operator function `"<"(a: E, b: E)`
// is visible for the group or class E.
func (c *checker) hasUserLess(elem *TypeInfo) bool {
	want := DisplayName(c.cr, elem)
	match := func(sym *Symbol) bool {
		for _, s := range append([]*Symbol{sym}, sym.Overloads...) {
			if s == nil || s.Kind != SymFunction || s.Type == nil || len(s.Type.Params) != 2 {
				continue
			}
			if p := s.Type.Params[0]; p == elem || DisplayName(c.cr, p) == want {
				return true
			}
		}
		return false
	}
	for cur := c.scope; cur != nil; cur = cur.Parent {
		for _, sym := range cur.Symbols["<"] {
			if sym != nil && match(sym) {
				return true
			}
		}
		for _, imp := range cur.Imports {
			for _, sym := range imp.Symbols["<"] {
				if sym != nil && sym.Visibility == Public && match(sym) {
					return true
				}
			}
		}
	}
	return false
}

// coreCallee reports whether call resolves to a function of Query or
// Collections (a bodied Core function the generic check does not see).
func (c *checker) coreCallee(call *parse.CallExpr) bool {
	var sym *Symbol
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		if sym = c.cr.Overload[call]; sym == nil {
			sym = c.cr.Refs[f]
		}
	default:
		if sym = c.cr.CoreMethodOverload[call]; sym == nil {
			sym = c.cr.MethodOverload[call]
		}
	}
	return InCorePackage(sym, "Query", "Collections")
}

// equatableCollOps names the Core operations whose element type must be
// Equatable (R-17-LIST-8, R-17-QUERY-18/-26): the number of arguments of
// their free form, the receiver included.
var equatableCollOps = map[string]int{"contains": 2, "index_of": 2, "distinct": 1}

// ruleCollEquatable enforces R-07-PARAM-3 (E_CONTRACT_MISSING) at a Core
// `contains` / `index_of` / `distinct` over a sequence: its element must
// be Equatable. An optional `@T` is not (R-08-CHECK-5: `==` does not test
// a reference; R-06-BUILTIN-4 defines `==` and `contains` over a List(@T)
// by presence and value, so `contains` is the exception), nor an
// approximate real (R-02-FLOAT-3), nor a group or class that does not
// declare it (FX8: `index_of` / `distinct` over a List(@T) compared the
// boxes).
func (c *checker) ruleCollEquatable(call *parse.CallExpr) {
	var recv parse.Expr
	var name string
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		n, ok := equatableCollOps[f.Name.Name]
		if !ok || len(call.Args) != n || call.Args[0].Name.Name != "" {
			return
		}
		recv, name = call.Args[0].Value, f.Name.Name
	case *parse.MemberExpr:
		n, ok := equatableCollOps[f.Member.Name]
		if !ok || len(call.Args) != n-1 || c.isPackageObject(f.Object) {
			return
		}
		recv, name = f.Object, f.Member.Name
	default:
		return
	}
	if fd := c.calleeDecl(call); fd != nil && fd.Body != nil && !c.coreCallee(call) {
		return // a user function of that name
	}
	if sym := c.cr.MethodOverload[call]; sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return
	}
	if rt := LibraryCollectionView(c.cr.TypeOf[recv]); rt != nil && (rt.Kind == TkCollection || rt.Kind == TkSet) {
		return // a Map's membership is by key; a Set's elements are keys (R-07-COLL-KEY-1)
	}
	elem := c.collElemOf(recv)
	if elem == nil {
		return
	}
	switch elem.Kind {
	case TkRef:
		if name == "contains" {
			return // R-06-BUILTIN-4: `contains` over a List(@T) compares by presence and value
		}
	case TkReal:
		if !IsApproximate(elem) {
			return
		}
	case TkGroup, TkClass:
		if c.cr.DeclForType(elem) == nil || typeDeclaresContract(c.cr, elem, "Equatable") {
			return // (a type of another unit is judged where it is declared)
		}
	default:
		return
	}
	c.errorf(parse.NodeSpan(recv), "E_CONTRACT_MISSING",
		"%s requires the element type to satisfy Equatable; %q does not (R-07-PARAM-3, R-17-LIST-8)",
		name, DisplayName(c.cr, elem))
}

// ruleIsEmptyReceiver: `is_empty` is an operation of List, Set, Map and
// PriorityQueue (§17.1; a String and the bounded types have their
// counterpart's), not of Query (§17.2 lists `count`, not `is_empty`). On
// another Iterable — a range value, an Iterable class object, a yield
// stream — it is E_TYPE; `count(s) == 0` is the Query test (FX8: the
// checker took an Iterable class for a List and the lowering of a stream
// had no form).
func (c *checker) ruleIsEmptyReceiver(call *parse.CallExpr) {
	var recv parse.Expr
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		if f.Name.Name != "is_empty" || len(call.Args) != 1 || call.Args[0].Name.Name != "" {
			return
		}
		recv = call.Args[0].Value
	case *parse.MemberExpr:
		if f.Member.Name != "is_empty" || len(call.Args) != 0 || c.isPackageObject(f.Object) {
			return
		}
		recv = f.Object
	default:
		return
	}
	if fd := c.calleeDecl(call); fd != nil && fd.Body != nil && !c.coreCallee(call) {
		return // a user function of that name
	}
	if sym := c.cr.MethodOverload[call]; sym != nil && sym.Decl != nil && !InCorePackage(sym, "Query", "Collections") {
		return // a user class's own is_empty
	}
	t := LibraryCollectionView(c.cr.TypeOf[recv])
	if t == nil || t.Kind == TkBad || t.Kind == TkTypeParam || t.Kind == TkContract {
		return
	}
	stream := c.isYieldCall(recv)
	switch {
	case stream:
	case IsRangeValue(t):
	case t.Kind == TkClass && !c.isPriorityQueueType(t) && c.classIterElem(t) != nil:
	default:
		return
	}
	c.errorf(parse.NodeSpan(call), "E_TYPE",
		"is_empty is an operation of List, Set, Map and PriorityQueue (§17.1), not of %s; for any Iterable, `count(s) == 0` (R-17-QUERY-21)",
		map[bool]string{true: "a yield stream", false: c.bindTypeName(t)}[stream])
}
