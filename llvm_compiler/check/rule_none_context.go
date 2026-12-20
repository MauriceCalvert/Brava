package check

import "bravac/parse"

// ruleNoneContext enforces R-08-NONE-2: a NONE literal may appear only
// where the expected type is `@T`. Initialising a plain (non-reference)
// binding with NONE is rejected with E_NONE_CONTEXT; passing NONE as
// an element of a `List(T)` / `Set(T)` literal whose element type T is
// plain is the same kind of error.
//
// The predicate fires on TypedVarDecl / MutableVarDecl / ConstDecl
// whose declared type is not a `@T` form and whose Init is NONE
// (either as the `NoneLit` AST node, or as an `IdentExpr` named
// "NONE" — the scanner only treats lowercase `none` as a keyword).
func (c *checker) ruleNoneContext(typ parse.TypeExpr, init parse.Expr) {
	if init == nil {
		return
	}
	if isNoneRef(init) {
		if _, isRef := typ.(*parse.RefType); isRef {
			return
		}
		c.errorf(parse.NodeSpan(init), "E_NONE_CONTEXT",
			"NONE may appear only where the expected type is @T")
		return
	}
	c.ruleNoneInContainerLiteral(typ, init)
}

// ruleNoneInContainerLiteral reports NONE arguments inside a
// `List(...)` / `Set(...)` literal whose element type is plain.
// The declared type must be a parameterised List/Set whose element
// type-expression is not a RefType.
func (c *checker) ruleNoneInContainerLiteral(typ parse.TypeExpr, init parse.Expr) {
	call, ok := init.(*parse.CallExpr)
	if !ok {
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	switch id.Name.Name {
	case "List", "Set":
	default:
		return
	}
	elem, ok := containerElemType(typ)
	if !ok {
		return
	}
	if _, isRef := elem.(*parse.RefType); isRef {
		return
	}
	for _, a := range call.Args {
		if a.Value != nil && isNoneRef(a.Value) {
			c.errorf(parse.NodeSpan(a.Value), "E_NONE_CONTEXT",
				"NONE in %s(...) literal: element type is not @T",
				id.Name.Name)
		}
	}
}

// containerElemType returns the single element type-expression of a
// parameterised List(E) / Set(E) declaration, or ok=false if the type
// is not a sequence container.
func containerElemType(t parse.TypeExpr) (parse.TypeExpr, bool) {
	pt, ok := t.(*parse.ParamType)
	if !ok || len(pt.Args) != 1 {
		return nil, false
	}
	nt, ok := pt.Base.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return nil, false
	}
	switch nt.Name[len(nt.Name)-1].Name {
	case "List", "Set":
		return pt.Args[0], true
	}
	return nil, false
}

// isNoneRef reports whether an expression denotes the NONE literal,
// covering both the NoneLit AST node and the IdentExpr("NONE") form
// the scanner produces for uppercase usage.
func isNoneRef(e parse.Expr) bool {
	if _, ok := e.(*parse.NoneLit); ok {
		return true
	}
	if id, ok := e.(*parse.IdentExpr); ok && id.Name.Name == "NONE" {
		return true
	}
	return false
}
