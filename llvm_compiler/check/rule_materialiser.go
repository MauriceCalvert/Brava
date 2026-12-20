package check

import "bravac/parse"

// isTerminalMaterialiser reports whether name is a Query / Iterable
// terminal collect operator (§9.6.5 / §17.2). Materialisation into a
// concrete collection is directed solely by the target type (§9.6,
// amended R-09-IDX-8), so an explicit terminal call into such a slot is
// redundant.
func isTerminalMaterialiser(name string) bool {
	switch name {
	case "to_list", "to_set", "to_sequence", "to_collection":
		return true
	}
	return false
}

// isConcreteCollectionTypeExpr reports whether t names a concrete
// collection container — List / Set / Sequence / Collection — as
// opposed to the lazy Iterable / Iterator contracts. Materialisation is
// requested by annotating one of these concrete types; the lazy stream
// is requested by annotating Iterable(E).
func isConcreteCollectionTypeExpr(t parse.TypeExpr) bool {
	pt, ok := t.(*parse.ParamType)
	if !ok {
		return false
	}
	nt, ok := pt.Base.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return false
	}
	switch nt.Name[len(nt.Name)-1].Name {
	case "List", "Set", "Sequence", "Collection":
		return true
	}
	return false
}

// ruleRedundantMaterialiser enforces the amended R-09-IDX-8 (§9.6):
// materialisation into a concrete collection (List/Set/Sequence/
// Collection) is directed by the target type, so an explicit terminal
// `.to_list()` / `.to_set()` / `.to_sequence()` / `.to_collection()`
// whose result flows into such a slot is redundant and rejected. The
// lazy form is requested by annotating Iterable(E) instead. Fires from
// the variable-declaration path: a concrete-collection-typed binding
// whose initialiser is exactly a zero-argument terminal-materialiser
// call.
func (c *checker) ruleRedundantMaterialiser(typ parse.TypeExpr, init parse.Expr) {
	if init == nil || !isConcreteCollectionTypeExpr(typ) {
		return
	}
	call, ok := init.(*parse.CallExpr)
	if !ok || len(call.Args) != 0 {
		return
	}
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || !isTerminalMaterialiser(mem.Member.Name) {
		return
	}
	c.errorf(parse.NodeSpan(call), "E_REDUNDANT_MATERIALISER",
		"explicit `.%s()` is redundant: materialisation into a concrete "+
			"collection is directed by the target type; drop the terminal "+
			"call (annotate Iterable(E) for the lazy form)",
		mem.Member.Name)
}
