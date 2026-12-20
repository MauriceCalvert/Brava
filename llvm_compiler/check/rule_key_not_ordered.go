package check

import "bravac/parse"

// ruleKeyNotOrdered enforces R-07-COLL-KEY-1 (operator ruling R5, reopened
// 2026-12-19, finding #2680): a Set element type and a Map key type must
// be Equatable and have a storage order, so that Set and Map iterate in
// that order: `<` for a Comparable type, declaration order for every
// enumeration, Comparable or not.
//
// The rule fires on every type expression of a declaration (variable,
// field, parameter, return) whose type is, or contains as a type
// argument, `Set(T)` or `Map(K, V)` with a T / K that is not both
// Equatable and Comparable (finding #931): Boolean (Equatable only), an
// (an enumeration is a key whatever its contracts, #2680), a group
// that does not list both `Equatable` and `Comparable(...)`
// (R-06-HASH-2), and a class that does not list both (R-06-HASH-3/4: a
// class listing only `Comparable` has `<` but no `==`). Approximate
// types are reported by ruleApproxMapKey (E_MAP_KEY_NOT_EQUATABLE /
// E_FLOAT_AS_KEY) and are skipped here. A type parameter is judged by
// its contract where the generic is instantiated. A union key (Equatable
// by derivation, never Comparable) needs an explicitly defined `<`, which
// ruleHashFieldsUseSite checks (R-05-CONTRACT-2; finding #1691).
func (c *checker) ruleKeyNotOrdered(typ parse.TypeExpr, span parse.Span) {
	if typ == nil {
		return
	}
	pt, ok := typ.(*parse.ParamType)
	if !ok || len(pt.Args) == 0 {
		return
	}
	for _, a := range pt.Args {
		c.ruleKeyNotOrdered(a, span)
	}
	base := simpleTypeName(pt.Base)
	// A bounded Set or Map has its counterpart's element rule
	// (R-17-BOUNDED-2; FX7 sweep: a BoundedMap(@Count, …) compiled and
	// crashed).
	switch base {
	case "BoundedSet":
		base = "Set"
	case "BoundedMap":
		base = "Map"
	}
	if base != "Map" && base != "Set" {
		return
	}
	what := "a Set element"
	if base == "Map" {
		what = "a Map key"
	}
	if rt, ok := pt.Args[0].(*parse.RefType); ok {
		// An optional `@T` is neither Equatable nor Comparable (§6.4
		// table, R-08-CHECK-5; finding #1005).
		c.errorf(span, "E_KEY_NOT_ORDERED",
			"type %q cannot be used as %s; an optional `@T` is neither Equatable nor Comparable, and Set elements and Map keys must satisfy both (R-07-COLL-KEY-1)",
			"@"+typeExprText(rt.Elem), what)
		return
	}
	if kp, ok := pt.Args[0].(*parse.ParamType); ok && simpleTypeName(kp.Base) == "Range" && len(kp.Args) == 1 && c.scope.Lookup("Range") == nil {
		// A range value is Equatable but has no order (R-06-BUILTIN-1,
		// findings #1075, #1085).
		c.errorf(span, "E_KEY_NOT_ORDERED",
			"type %q cannot be used as %s; a range value is not Comparable, and Set elements and Map keys must be Equatable and Comparable (R-07-COLL-KEY-1)",
			"Range("+typeExprText(kp.Args[0])+")", what)
		return
	}
	keyTI := c.resolveTypeName(pt.Args[0])
	if keyTI == nil || isApprox(keyTI) || c.typeIsKey(keyTI) {
		return
	}
	c.errorf(span, "E_KEY_NOT_ORDERED",
		"type %q cannot be used as %s; Set elements and Map keys must satisfy Equatable and Comparable (R-07-COLL-KEY-1)",
		c.typeName(keyTI), what)
}

// typeIsKey reports whether ti satisfies both Equatable and Comparable
// as R-07-COLL-KEY-1 asks of a key type. A group and a class satisfy a
// contract only by listing it (R-06-HASH-2..4).
func (c *checker) typeIsKey(ti *TypeInfo) bool {
	if ti != nil && ti.Kind == TkEnum {
		// Every enumeration has a storage order, its declaration order
		// (R-07-COLL-KEY-1, R-02-ENUM-5; finding #2680).
		return true
	}
	if !typeIsComparable(ti) {
		return false
	}
	switch ti.Kind {
	case TkGroup:
		return c.groupTypeDerives(ti, "Equatable") && c.groupTypeDerives(ti, "Comparable")
	case TkClass:
		return c.classTypeListsContract(ti, "Equatable") && c.classTypeListsContract(ti, "Comparable")
	}
	return true
}
