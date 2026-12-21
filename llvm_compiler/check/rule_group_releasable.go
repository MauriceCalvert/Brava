package check

import "bravac/parse"

// ruleGroupReleasableMember enforces §15.4.2 R-15-WITH-6 / E_TYPE:
// a group declaration may not contain a member whose type satisfies
// the Releasable contract. Groups have no `release` operation, so a
// Releasable member would leak the resource at end-of-scope. The
// matching positive rule is R-15-WITH-7 — classes are permitted to
// hold Releasable members as long as the class itself implements
// Releasable and forwards `release` to each member.
//
// Finding #43 M5.
//
// Direct class-typed fields and collection-typed fields whose
// element (List/Set) or value (Map) is Releasable — auto-Releasable
// per §15.4.3 R-15-WITH-10 — are both rejected (finding #274). The
// retroactive `extends X with Releasable` form named in the finding
// is not a language feature (the grammar has no such production), so
// there is nothing to recognise for it.
func (c *checker) ruleGroupReleasableMember(d *parse.GroupDecl) {
	if d == nil {
		return
	}
	for _, f := range d.Fields {
		if !c.typeExprIsReleasable(f.Typ) {
			continue
		}
		c.errorf(f.Name.Span, "E_TYPE",
			"group %q field %q has a Releasable type; groups cannot contain Releasable members (§15.4.2 R-15-WITH-6)",
			d.Name.Name, f.Name.Name)
	}
}

// typeExprIsReleasable reports whether a field's type expression
// denotes a Releasable type: a class declared `is Releasable`, or a
// collection that is auto-Releasable because its element (List/Set)
// or value (Map) is (§15.4.3 R-15-WITH-10). The recursion walks the
// TypeExpr's own arguments rather than the resolved TypeInfo because
// lookupTypeExprName collapses a ParamType to its base (dropping the
// element type). Nested forms (`List(List(R))`, `Map(K, List(R))`,
// `ref R`) are covered by the recursion. Finding #274.
func (c *checker) typeExprIsReleasable(t parse.TypeExpr) bool {
	switch x := t.(type) {
	case *parse.NamedType:
		return typeImplementsReleasable(c.cr, c.lookupTypeExprName(x))
	case *parse.RefType:
		return c.typeExprIsReleasable(x.Elem)
	case *parse.ParamType:
		switch simpleTypeName(x.Base) {
		case "List", "Set":
			if len(x.Args) >= 1 {
				return c.typeExprIsReleasable(x.Args[0])
			}
		case "Map":
			// Map(K, V) is auto-Releasable when V is (§15.4.3).
			if len(x.Args) >= 2 {
				return c.typeExprIsReleasable(x.Args[1])
			}
		}
	}
	return false
}

// typeImplementsReleasable reports whether ti is a class declared
// with `is Releasable` in its `impls` list. The collection
// auto-Releasable cases (§15.4.3) are handled by typeExprIsReleasable
// against the field's TypeExpr, which still carries the element /
// value arguments (the resolved TypeInfo from lookupTypeExprName does
// not). The retroactive `extends X with Releasable` form is not a
// language feature, so there is no path to recognise for it.
func typeImplementsReleasable(cr *CheckResult, ti *TypeInfo) bool {
	if cr == nil || ti == nil || ti.Kind != TkClass {
		return false
	}
	cd := classDeclForType(cr, ti)
	if cd == nil {
		return contractsReleasable(ti)
	}
	for _, ie := range cd.Impls {
		if simpleTypeName(ie) == "Releasable" {
			return true
		}
	}
	return false
}

// classDeclForType returns the class declaration that produced ti.
// DeclForType returns whichever symbol carrying ti the map iteration
// meets first — a class's constructor symbol shares its TypeInfo — so
// the answer varied from run to run; this scan returns the ClassDecl
// deterministically.
func classDeclForType(cr *CheckResult, ti *TypeInfo) *parse.ClassDecl {
	if sym := classSymbolForType(cr, ti); sym != nil {
		return sym.Decl.(*parse.ClassDecl)
	}
	return nil
}

func classSymbolForType(cr *CheckResult, ti *TypeInfo) *Symbol {
	if cr == nil || ti == nil {
		return nil
	}
	for _, sym := range cr.Symbols {
		if sym != nil && sym.Type == ti {
			if cd, ok := sym.Decl.(*parse.ClassDecl); ok && cd != nil {
				return sym
			}
		}
	}
	return nil
}

// groupDeclForType is classDeclForType for groups.
func groupDeclForType(cr *CheckResult, ti *TypeInfo) *parse.GroupDecl {
	if cr == nil || ti == nil {
		return nil
	}
	for _, sym := range cr.Symbols {
		if sym != nil && sym.Type == ti {
			if gd, ok := sym.Decl.(*parse.GroupDecl); ok && gd != nil {
				return gd
			}
		}
	}
	return nil
}

// TypeImplementsReleasable reports whether ti is a class declared
// `is Releasable` (for the lowerer's reference counts, finding #746).
func TypeImplementsReleasable(cr *CheckResult, ti *TypeInfo) bool {
	return typeImplementsReleasable(cr, ti)
}

// IsReleasableType reports whether values of ti are Releasable: a class
// declared `is Releasable` (found from scope sc and its imports, the
// universe's SinkHandle included), or a List / Set / Map of a Releasable
// element or value (R-15-WITH-10). It is the checker's own predicate, for
// the ownership IR's Linear representation (docs/implement/rc_migration_plan.md 1.3).
func IsReleasableType(cr *CheckResult, sc *Scope, ti *TypeInfo) bool {
	return (&checker{cr: cr, scope: sc}).relTI(ti)
}

// contractsReleasable reads Releasable from the contracts a class's
// TypeInfo carries (ContractNames, the `is` list closed over composed
// contracts): the answer for a class whose declaration is not in the
// checking unit, such as a generic instance's type argument (an in-place
// copy of the class's TypeInfo, lowerGenericInstanceBody) or a class of
// another package (finding #2986: `T: ByteReader` over a PipeWire was
// Counted, so a callee's panic exit dropped the lent Releasable without
// running its release function). One predicate for both
// `typeImplementsReleasable` and `relTI`. An instantiation of a generic
// class keeps its base's answer.
func contractsReleasable(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkClass || len(ti.Params) > 0 {
		return false
	}
	for _, n := range ti.ContractNames {
		if n == "Releasable" {
			return true
		}
	}
	return false
}
