package check

import "bravac/parse"

// ruleLazyIndexAssign enforces R-09-IDX-8: an Iterable(T) expression —
// a query pipeline, an `.at(...)` selection, or a slice of a non-String
// collection — is assignment-compatible with a concrete-collection
// target, never with a scalar T. Binding one to a scalar variable is
// E_TYPE; take one element with `.first()` / `.first_or()`.
//
// String slices are exempt: `slice(name, a..b)` is a substring. The
// rule fires from the variable-declaration path; only a declared scalar
// (a non-parameterised named type other than String) is checked; a name
// declaring a collection (`type Buf is BoundedList(Small, 8)`) is a
// concrete-collection target, the collect checked against its capacity
// (R-17-BOUNDED-3, finding #554).
func (c *checker) ruleLazyIndexAssign(typ parse.TypeExpr, init parse.Expr, declared *TypeInfo) {
	if init == nil {
		return
	}
	iterable := isPipelineExpr(init)
	if idx, ok := init.(*parse.IndexExpr); ok && !iterable {
		if _, isRange := idx.Index.(*parse.RangeExpr); isRange {
			target := c.cr.TypeOf[idx.Array]
			iterable = target == nil || !IsText(target)
		}
	}
	if !iterable {
		return
	}
	if _, scalar := typ.(*parse.NamedType); !scalar || isStringTypeExpr(typ) {
		return
	}
	if declared != nil && isCollectionKind(declared.Kind) {
		return
	}
	c.errorf(parse.NodeSpan(init), "E_TYPE",
		"this expression yields an Iterable, not a single value; take one element with .first() or .first_or() (R-09-IDX-8)")
}

// isStringTypeExpr reports whether t names the built-in String type.
func isStringTypeExpr(t parse.TypeExpr) bool {
	nt, ok := t.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return false
	}
	return nt.Name[len(nt.Name)-1].Name == "String"
}

// isSequenceTypeExpr reports whether the type expression names a
// sequence-shaped container. We accept any parameterised type whose
// base name is List, Set, Iterable, or Iterator — those are the
// element-yielding containers from chapter 7.
func isSequenceTypeExpr(t parse.TypeExpr) bool {
	pt, ok := t.(*parse.ParamType)
	if !ok {
		return false
	}
	nt, ok := pt.Base.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return false
	}
	switch nt.Name[len(nt.Name)-1].Name {
	case "List", "Set", "Iterable", "Iterator":
		return true
	}
	return false
}
