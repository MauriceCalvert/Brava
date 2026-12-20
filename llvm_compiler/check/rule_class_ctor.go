package check

import "bravac/parse"

// Class construction rules checked on calls and class declarations
// (§7.4, finding #434). The structural constructor rules are the
// parser's (parse/parse_ctor.go); binding a class-name call to the
// constructors, and rejecting the field-list form (R-07-CTOR-1), is the
// resolver's (ctor_bind.go).

// ruleClassInternalCtor is retained as the call-site hook: a template
// constructor call's `from` argument must be of the class's own type
// (R-07-TEMPLATE-2).
//
// The class is the type of the template constructor's `from` parameter
// (parse.desugarConstructor makes it the class's own type, `Box(T)` for
// a generic class), not a symbol found for the argument's type: a class
// declared in another package has its type symbol in that unit, so a
// lookup here answered the argument's variable and rejected every
// cross-package `Name(from x, …)` (finding #2282). An instance of a
// generic class (`Box(Score)`) is a clone with no Symbol of its own and
// is compared through its generic base (finding #2269; #461 for groups).
func (c *checker) ruleClassInternalCtor(call *parse.CallExpr) {
	if call == nil || !call.CtorTemplate || len(call.Args) == 0 {
		return
	}
	tt := c.cr.TypeOf[call.Args[0].Value]
	if tt == nil || tt.Kind == TkBad {
		return
	}
	if tt.Kind == TkClass {
		own := c.templateOwnType(call)
		if own != nil && tt == own {
			return
		}
		if own == nil {
			// No resolved callee: fall back to the declaration by name.
			if cd, ok := c.cr.DeclForType(tt).(*parse.ClassDecl); ok && cd.Name.Name == call.CtorClass {
				return
			}
		}
		if base := c.cr.GenericBase(tt); base != nil && own != nil &&
			(base == own || base == c.cr.GenericBase(own)) {
			// The class's own type is the instance the call builds:
			// `Box(from text_box)` building a Box(Score) from a
			// Box(String) would carry String fields into a Box(Score).
			built := c.cr.TypeOf[call]
			// Inside the generic class's own body both name its type
			// parameter, under TypeInfos that display apart.
			if built == nil || built == tt || built.Kind == TkBad ||
				mentionsTypeParam(built) || mentionsTypeParam(tt) ||
				c.bindTypeName(built) == c.bindTypeName(tt) {
				return
			}
			c.errorf(call.Span, "E_TYPE",
				"the `from` argument of %s(from …) is a %s, the instance the call builds, not %s (R-07-TEMPLATE-2)",
				call.CtorClass, c.bindTypeName(built), c.bindTypeName(tt))
			return
		}
	}
	c.errorf(call.Span, "E_TYPE",
		"the `from` argument of %s(from …) is a %s, of the class's own type, not %s (R-07-TEMPLATE-2)",
		call.CtorClass, call.CtorClass, c.bindTypeName(tt))
}

// templateOwnType is the type of the `from` parameter of the template
// constructor a call resolved to, or nil when the callee is unresolved.
func (c *checker) templateOwnType(call *parse.CallExpr) *TypeInfo {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.cr.Refs[id]
	}
	if sym == nil || sym.Type == nil || sym.Type.Kind != TkFunc || len(sym.Type.Params) == 0 {
		return nil
	}
	if p := sym.Type.Params[0]; p != nil && p.Kind != TkBad {
		return p
	}
	return nil
}

// hasNamedArg reports whether any of call's arguments uses the
// `name = expr` form.
func hasNamedArg(call *parse.CallExpr) bool {
	for _, a := range call.Args {
		if a.Name.Name != "" {
			return true
		}
	}
	return false
}

// callerNamedArgs returns the set of named-argument names a call
// supplies. Positional arguments contribute nothing.
func callerNamedArgs(call *parse.CallExpr) map[string]bool {
	out := make(map[string]bool, len(call.Args))
	for _, a := range call.Args {
		if a.Name.Name != "" {
			out[a.Name.Name] = true
		}
	}
	return out
}

// classFieldName extracts the field name from a TypedVarDecl or
// MutableVarDecl class member, or "" for non-field members.
func classFieldName(n parse.Node) string {
	switch f := n.(type) {
	case *parse.TypedVarDecl:
		return f.Name.Name
	case *parse.MutableVarDecl:
		return f.Name.Name
	}
	return ""
}

// lookupClassDecl resolves a bare type name in the current scope to
// a ClassDecl, or nil if the name does not refer to a class.
func (c *checker) lookupClassDecl(name string) *parse.ClassDecl {
	sym := c.scope.Lookup(name)
	if sym == nil || sym.Decl == nil {
		return nil
	}
	cd, _ := sym.Decl.(*parse.ClassDecl)
	return cd
}

// ruleClassConstructors checks a class declaration's constructor set:
//
//   - R-07-CTOR-5 (E_FUNCTION_FORM): a class with fields declares at
//     least one constructor. Collection classes and `String`, whose
//     storage is compiler-provided, declare none (an `is external`
//     class, or a standard-library collection).
//   - R-07-TEMPLATE-3 (E_RELEASABLE_MOVED): a class with a Releasable
//     field declares no template constructor.
func (c *checker) ruleClassConstructors(cd *parse.ClassDecl) {
	plain, tmpl := classCtorKinds(cd)
	if !plain && !tmpl && classHasFieldDecls(cd) && !cd.External && !compilerStorageClass(cd.Name.Name) {
		c.errorf(cd.Name.Span, "E_FUNCTION_FORM",
			"class %q has fields and no constructor; declare `constructor %s(…)` (R-07-CTOR-5)",
			cd.Name.Name, cd.Name.Name)
	}
	if !tmpl {
		return
	}
	inner := c.cr.Scopes[cd]
	if inner == nil {
		inner = c.scope
	}
	for _, zone := range [][]parse.Node{cd.Public, cd.Private} {
		for _, m := range zone {
			tv, ok := m.(*parse.TypedVarDecl)
			if !ok || !c.relTypeIn(inner, tv.Typ) {
				continue
			}
			for _, z := range [][]parse.Node{cd.Public, cd.Private} {
				for _, mm := range z {
					if fd, ok := mm.(*parse.FunctionDecl); ok && fd.Ctor != nil && fd.Ctor.Template {
						c.errorf(fd.Ctor.Class.Span, "E_RELEASABLE_MOVED",
							"class %q has the Releasable field %q and so no template constructor: copying would give the unchanged resource two owners (R-07-TEMPLATE-3)",
							cd.Name.Name, tv.Name.Name)
					}
				}
			}
			return
		}
	}
}

// compilerStorageClass names the classes whose storage the compiler
// provides (R-07-CTOR-5, R-07-LIT-14).
func compilerStorageClass(name string) bool {
	switch name {
	case "List", "Set", "Map", "String":
		return true
	}
	return false
}

// ruleClassPrivateShadow enforces R-07-STRUCT-9: a function in a
// class's `private` zone overloads with the package functions visible
// at the class, and one with the same name and parameter types as a
// visible function is E_SHADOW (R-11-SHADOW-1). Private functions of
// different classes never collide: each lives in its class's scope.
func (c *checker) ruleClassPrivateShadow(cd *parse.ClassDecl) {
	inner := c.cr.Scopes[cd]
	if inner == nil || inner.Parent == nil || c.inRuntimeUnit() {
		return
	}
	for _, m := range cd.Private {
		fd, ok := m.(*parse.FunctionDecl)
		if !ok || fd.Ctor != nil {
			continue
		}
		sig := paramSignature(fd)
		for _, sym := range inner.Parent.LookupAll(fd.Name.Name) {
			if sym == nil || sym.Kind != SymFunction {
				continue
			}
			other, ok := sym.Decl.(*parse.FunctionDecl)
			if !ok || other == fd || paramSignature(other) != sig {
				continue
			}
			c.errorf(fd.Name.Span, "E_SHADOW",
				"private function %q of class %q has the name and parameter types %s of a visible function; rename it (R-07-STRUCT-9, R-11-SHADOW-1)",
				fd.Name.Name, cd.Name.Name, sig)
			break
		}
	}
}

// ruleClassPublicData is R-07-STRUCT-10 (E_FUNCTION_FORM, finding
// #1006): a class's data is its private zone (§7.3); a field declared in
// the public zone, or before any zone keyword (which opens the public
// zone), is rejected, never silently left out of the type.
func (c *checker) ruleClassPublicData(cd *parse.ClassDecl) {
	for _, m := range cd.Public {
		var name parse.Ident
		var span parse.Span
		switch f := m.(type) {
		case *parse.TypedVarDecl:
			name, span = f.Name, f.Span
		case *parse.MutableVarDecl:
			name, span = f.Name, f.Span
		default:
			continue
		}
		c.errorf(span, "E_FUNCTION_FORM",
			"field %q of class %q is declared in the public zone; a class's data belongs to its `private` zone (R-07-STRUCT-10)",
			name.Name, cd.Name.Name)
	}
}
