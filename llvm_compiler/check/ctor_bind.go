package check

import "bravac/parse"

// ctor_bind.go — binding a call `Name(...)` on a class to the class's
// constructors (§7.4, finding #434).
//
// The parser desugars each `constructor Name(...)` into a function named
// parse.CtorFuncName(Name, template) — `new_Name` for an ordinary
// constructor, `copy_Name` for a template one. A call by the class name
// selects among them by overload resolution (R-07-CTOR-10); a call whose
// first argument is written `from t` selects a template constructor
// (R-07-TEMPLATE-2). bindCtorCall renames the call's callee to the
// internal name before the callee is resolved, so the rest of the
// pipeline (overloads, purity, compile-time evaluation, lowering) sees an
// ordinary function call. CallExpr.CtorClass keeps the class name.

// classCtorKinds reports whether cd declares ordinary and template
// constructors.
func classCtorKinds(cd *parse.ClassDecl) (plain, template bool) {
	for _, zone := range [][]parse.Node{cd.Public, cd.Private} {
		for _, m := range zone {
			if fd, ok := m.(*parse.FunctionDecl); ok && fd.Ctor != nil {
				if fd.Ctor.Template {
					template = true
				} else {
					plain = true
				}
			}
		}
	}
	return plain, template
}

// classHasFieldDecls reports whether cd declares any field.
func classHasFieldDecls(cd *parse.ClassDecl) bool {
	return len(classFieldNames(cd)) > 0
}

// classFieldNames lists cd's fields in declaration order.
func classFieldNames(cd *parse.ClassDecl) []string {
	var out []string
	for _, zone := range [][]parse.Node{cd.Public, cd.Private} {
		for _, m := range zone {
			if tv, ok := m.(*parse.TypedVarDecl); ok {
				out = append(out, tv.Name.Name)
			}
		}
	}
	return out
}

// ctorParamNamed reports whether some constructor of cd has a parameter
// called name.
func ctorParamNamed(cd *parse.ClassDecl, name string) bool {
	for _, zone := range [][]parse.Node{cd.Public, cd.Private} {
		for _, m := range zone {
			if fd, ok := m.(*parse.FunctionDecl); ok && fd.Ctor != nil {
				for _, p := range fd.Params {
					if p.Name.Name == name {
						return true
					}
				}
			}
		}
	}
	return false
}

// typeSymNamed returns the type symbol a scope chain binds to name, or
// nil.
func typeSymNamed(s *Scope, name string) *Symbol {
	if sym := s.Lookup(name); sym != nil && sym.Kind == SymType {
		return sym
	}
	for _, sym := range s.LookupAll(name) {
		if sym != nil && sym.Kind == SymType {
			return sym
		}
	}
	return nil
}

// bindCtorCall binds a class-name call to the class's constructors.
func (r *resolver) bindCtorCall(x *parse.CallExpr) {
	if x.Synthetic || x.CtorClass != "" {
		return
	}
	var (
		name   *parse.Ident
		sym    *Symbol
		hasCtr func(string) bool
	)
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		sym = typeSymNamed(r.scope, f.Name.Name)
		name = &f.Name
		hasCtr = func(n string) bool { return r.scope.Lookup(n) != nil }
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok {
			return
		}
		ps := r.scope.Lookup(obj.Name.Name)
		if ps == nil || ps.Kind != SymPackage || ps.Members == nil {
			return
		}
		for _, s := range ps.Members.Symbols[f.Member.Name] {
			if s != nil && s.Kind == SymType {
				sym = s
				break
			}
		}
		name = &f.Member
		members := ps.Members
		hasCtr = func(n string) bool {
			for _, s := range members.Symbols[n] {
				if s != nil && s.Visibility == Public {
					return true
				}
			}
			return false
		}
	default:
		return
	}
	if sym == nil {
		return
	}
	cd, ok := sym.Decl.(*parse.ClassDecl)
	if !ok || cd == nil {
		return
	}
	span := parse.NodeSpan(x)
	plain, tmpl := classCtorKinds(cd)
	// R-07-CTOR-1: there is no internal field-list form. A named argument
	// that names a field (and no constructor parameter) is that form.
	if classHasFieldDecls(cd) {
		fields := map[string]bool{}
		for _, f := range classFieldNames(cd) {
			fields[f] = true
		}
		for _, a := range x.Args {
			if a.Name.Name != "" && fields[a.Name.Name] && !ctorParamNamed(cd, a.Name.Name) {
				r.errorf(span, "E_FUNCTION_FORM",
					"class %q is built only by a constructor; there is no field-list form `%s(%s = …)` (R-07-CTOR-1)",
					cd.Name.Name, cd.Name.Name, a.Name.Name)
				return
			}
		}
	}
	if !plain && !tmpl {
		return // a class with no fields and no constructor: `Name()`
	}
	template := len(x.Args) > 0 && x.Args[0].From
	if template && !tmpl {
		r.errorf(span, "E_TYPE",
			"class %q declares no template constructor; `%s(from t, …)` needs a `constructor %s(from old: %s, …)` (R-07-TEMPLATE-2)",
			cd.Name.Name, cd.Name.Name, cd.Name.Name, cd.Name.Name)
		return
	}
	if !template && !plain {
		r.errorf(span, "E_TYPE",
			"class %q declares only template constructors; call one as `%s(from t, …)` (R-07-TEMPLATE-2)",
			cd.Name.Name, cd.Name.Name)
		return
	}
	fn := parse.CtorFuncName(cd.Name.Name, template)
	if !hasCtr(fn) {
		r.errorf(span, "E_CLASS_PRIVATE",
			"the constructors of class %q are private to its body (R-07-CTOR-1, R-07-HIDE-1)",
			cd.Name.Name)
		return
	}
	if len(x.TypeArgs) > 0 {
		r.errorf(span, "E_TYPE",
			"a constructor call takes no type arguments; the annotation supplies them (`v: %s(T) = %s(…)`, R-07-CTOR-10)",
			cd.Name.Name, cd.Name.Name)
	}
	x.CtorClass = cd.Name.Name
	name.Name = fn
	if template {
		x.Args[0].From = false
		x.CtorTemplate = true
	}
}

// ctorFieldRead reports (and diagnoses) a read, inside a constructor
// body, of a field the body has not yet assigned (R-07-CTOR-8): the
// name resolves past the body's locals to the class's own field
// declaration.
func (r *resolver) ctorFieldRead(x *parse.IdentExpr, sym *Symbol) bool {
	if !r.inCtor {
		return false
	}
	if _, ok := sym.Decl.(*parse.TypedVarDecl); !ok {
		return false
	}
	for cur := r.scope; cur != nil; cur = cur.Parent {
		for _, s := range cur.Symbols[x.Name.Name] {
			if s != sym {
				continue
			}
			if cur.Kind != ScopeClass {
				return false
			}
			r.errorf(parse.NodeSpan(x), "E_UNRESOLVED_IDENTIFIER",
				"field %q is read before the statement that assigns it; in a constructor body a field may be read only after its assignment (R-07-CTOR-8)",
				x.Name.Name)
			return true
		}
	}
	return false
}

// rejectClassQualifiedCall enforces R-07-STRUCT-8's call form: class
// functions are called by name alone; there is no `Class.function`
// call (`Thermometer.reading(t, raw)` is rejected — write
// `reading(t, raw)`). Across packages the package qualifies the
// function (`Thermometry.reading`, R-12-COLL-1).
func (r *resolver) rejectClassQualifiedCall(x *parse.CallExpr) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok {
		return
	}
	if first := r.scope.Lookup(obj.Name.Name); first == nil || first.Kind != SymType {
		return // a package (`Task.start`) or a value
	}
	sym := typeSymNamed(r.scope, obj.Name.Name)
	if sym == nil {
		return
	}
	cd, ok := sym.Decl.(*parse.ClassDecl)
	if !ok || cd == nil || cd.External || compilerStorageClass(cd.Name.Name) {
		return
	}
	r.errorf(parse.NodeSpan(mem), "E_UNRESOLVED_QUALIFIED_NAME",
		"class functions are called by name alone: write `%s(…)`, not `%s.%s(…)` (R-07-STRUCT-8)",
		mem.Member.Name, cd.Name.Name, mem.Member.Name)
}
