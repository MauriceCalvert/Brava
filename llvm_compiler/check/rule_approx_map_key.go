package check

import "bravac/parse"

// ruleApproxMapKey enforces R-02-FLOAT-3 / §2.4.2 (post-2026-05
// decimal/i128 rename; was R-02-APPROX-3): an IEEE-float real type
// cannot be used as a Map key (or as a Set element). Without canonical
// equality, key lookup is undefined. The rule fires on a typed
// variable declaration whose declared type is `Map(K, V)` or `Set(T)`
// and whose K or T resolves to a float-real type.
func (c *checker) ruleApproxMapKey(typ parse.TypeExpr, span parse.Span) {
	if typ == nil {
		return
	}
	pt, ok := typ.(*parse.ParamType)
	if !ok || len(pt.Args) == 0 {
		return
	}
	base := simpleTypeName(pt.Base)
	if base != "Map" && base != "Set" {
		return
	}
	keyTI := c.resolveTypeName(pt.Args[0])
	if !isApprox(keyTI) {
		return
	}
	if base == "Map" {
		// R-07-COLL-MAP-KEY-EQUATABLE: Map keys must satisfy
		// Equatable. Approximate types are the canonical
		// non-Equatable case (§6.4 — no canonical equality).
		c.errorf(span, "E_MAP_KEY_NOT_EQUATABLE",
			"approximate type %q cannot be used as a Map key; Map(K, V) requires K to satisfy Equatable (R-07-COLL-MAP-KEY-EQUATABLE)",
			c.typeName(keyTI))
		return
	}
	// Set element case keeps the float-specific code per
	// R-02-FLOAT-3 (post-2026-05 decimal/i128 rename; was R-02-APPROX-3).
	c.errorf(span, "E_FLOAT_AS_KEY",
		"float type %q cannot be used as a Set element; IEEE-float values have no canonical equality",
		c.typeName(keyTI))
}
