package check

import "bravac/parse"

// ruleHashFieldsUseSite rejects a union as a Set element or Map key:
// unions do not derive Equatable (§5.7). A class key needs only its
// key projection (R-06-HASH-1/3/4); no hashing is written. The site is a typed variable whose declared type is
// `Set(T)` or `Map(K, V)` where T or K is the offending class.
func (c *checker) ruleHashFieldsUseSite(typ parse.TypeExpr, span parse.Span) {
	pt, ok := typ.(*parse.ParamType)
	if !ok {
		return
	}
	baseName := simpleTypeName(pt.Base)
	if baseName != "Set" && baseName != "Map" {
		return
	}
	if len(pt.Args) == 0 {
		return
	}
	keyTI := c.resolveTypeName(pt.Args[0])
	if keyTI == nil {
		return
	}
	switch keyTI.Kind {
	case TkUnion:
		// A union is Equatable when its members are (R-05-CONTRACT-3) but
		// never Comparable by derivation (R-05-CONTRACT-1): a Set element
		// or Map key of a union needs an explicitly defined `<`
		// (R-07-COLL-KEY-1, R-05-CONTRACT-2; finding #1691).
		if why := c.unionEqUnsupported(keyTI, map[*TypeInfo]bool{}); why != "" {
			c.errorf(parse.NodeSpan(pt.Args[0]), "E_CONTRACT_MISSING",
				"%s element/key %q is a union that is not Equatable: %s (R-05-CONTRACT-3)",
				baseName, c.typeName(keyTI), why)
		} else if !c.unionDefinesLess(keyTI) {
			c.errorf(parse.NodeSpan(pt.Args[0]), "E_CONTRACT_MISSING", // the type argument (#620)
				"%s element/key %q is a union; unions do not derive Comparable — define `<` explicitly (R-05-CONTRACT-2, R-07-COLL-KEY-1)",
				baseName, c.typeName(keyTI))
		}
	}
}

// unionDefinesLess reports whether a function `"<"(a: U, b: U)` over the
// union type ti is visible from the current scope (declared in this
// package or public in an import).
func (c *checker) unionDefinesLess(ti *TypeInfo) bool {
	match := func(sym *Symbol) bool {
		for _, s := range append([]*Symbol{sym}, sym.Overloads...) {
			if s == nil || s.Kind != SymFunction || s.Type == nil || len(s.Type.Params) != 2 {
				continue
			}
			if s.Type.Params[0] == ti && s.Type.Params[1] == ti {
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

// simpleTypeName returns the bare name of a TypeExpr if it is a
// single-segment NamedType.
func simpleTypeName(te parse.TypeExpr) string {
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return ""
	}
	return nt.Name[0].Name
}

// classHasMethod reports whether a class declares (anywhere in
// Public or Private) a function with the given name.
func classHasMethod(d *parse.ClassDecl, name string) bool {
	for _, m := range d.Public {
		if fd, ok := m.(*parse.FunctionDecl); ok && fd.Name.Name == name {
			return true
		}
	}
	for _, m := range d.Private {
		if fd, ok := m.(*parse.FunctionDecl); ok && fd.Name.Name == name {
			return true
		}
	}
	return false
}

// resolveTypeName looks up a NamedType through the package scopes
// stored on CheckResult.
func (c *checker) resolveTypeName(te parse.TypeExpr) *TypeInfo {
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return nil
	}
	name := nt.Name[len(nt.Name)-1].Name
	if sym := c.scope.Lookup(name); sym != nil {
		return sym.Type
	}
	return nil
}
