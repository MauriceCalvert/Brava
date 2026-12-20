package check

import (
	"bravac/parse"
)

// Unions of existing types (§5.1). `type X is A | B | ...` combines
// types already declared: every member names a visible type
// (R-05-SYNTAX-1, E_UNRESOLVED_IDENTIFIER), and no member is an
// ancestor or descendant of another in a subtype chain, nor Integral
// (R-05-DISJOINT-1, E_UNION_OVERLAP). A variant list `( ... )` declares
// new names only (R-05-INLINE-6, E_TYPE).

// resolveUnionMemberNow resolves a `|` member type when it is already
// bound; nil means "declared later (or not at all)" and leaves the
// member to finishUnions.
func (r *resolver) resolveUnionMemberNow(te parse.TypeExpr) *TypeInfo {
	if nt, ok := te.(*parse.NamedType); ok && len(nt.Name) == 1 {
		sym := r.scope.Lookup(nt.Name[0].Name)
		if sym == nil || sym.Kind != SymType || sym.Type == nil {
			return nil
		}
	}
	ti := r.resolveTypeExpr(te)
	if ti == nil || ti.Kind == TkBad {
		return nil
	}
	return ti
}

// finishUnions binds every `|` member left unresolved by the resolve
// pass, reports members that name no type, and checks disjointness.
func (r *resolver) finishUnions() {
	saved := r.scope
	defer func() { r.scope = saved }()
	for _, pu := range r.unions {
		r.scope = pu.scope
		for i, m := range pu.body.Members {
			if i >= len(pu.ti.Cases) || m.Type == nil {
				continue
			}
			uc := &pu.ti.Cases[i]
			if uc.Type == nil {
				uc.Type = r.bindUnionMember(m)
			}
		}
		r.checkUnionDisjoint(pu)
	}
}

// bindUnionMember resolves one `|` member after every declaration has
// been seen, reporting a name that is not a visible type.
func (r *resolver) bindUnionMember(m parse.UnionMember) *TypeInfo {
	span := parse.NodeSpan(m.Type)
	if nt, ok := m.Type.(*parse.NamedType); ok && len(nt.Name) == 1 {
		name := nt.Name[0].Name
		sym := r.scope.Lookup(name)
		if sym == nil {
			if !r.unresolvedBuiltinName(name, span) {
				r.errorf(span, "E_UNRESOLVED_IDENTIFIER",
					"union member %q is not a declared type: every name around `|` must name an existing type; new variants go in a variant list, `type T is (%s, ...)` (R-05-SYNTAX-1)",
					name, name)
			}
			return BadType
		}
		if sym.Kind != SymType {
			r.errorf(span, "E_UNRESOLVED_IDENTIFIER",
				"union member %q is not a type: every name around `|` must name an existing type (R-05-SYNTAX-1)",
				name)
			return BadType
		}
	}
	ti := r.resolveTypeExpr(m.Type)
	if ti == nil {
		return BadType
	}
	return ti
}

// checkUnionDisjoint reports two members of one union where one is the
// other or an ancestor of it in a subtype chain (§2.3.1), and a member
// that is Integral, the ancestor of every range type (R-05-DISJOINT-1).
func (r *resolver) checkUnionDisjoint(pu pendingUnion) {
	cases := pu.ti.Cases
	for i, uc := range cases {
		if uc.Type == nil || uc.Type.Kind == TkBad {
			continue
		}
		if uc.Type.Kind == TkIntegral {
			r.errorf(pu.body.Members[i].Span, "E_UNION_OVERLAP",
				"union member %q is Integral, the ancestor of every integer type, so every integer value would fit it and another member; name a declared range type (R-05-DISJOINT-1)",
				uc.Name)
			continue
		}
		for j := 0; j < i; j++ {
			other := cases[j]
			if other.Type == nil || other.Type.Kind == TkBad {
				continue
			}
			if inSubtypeChain(uc.Type, other.Type) || inSubtypeChain(other.Type, uc.Type) {
				r.errorf(pu.body.Members[i].Span, "E_UNION_OVERLAP",
					"union members %q and %q overlap: one is the other or its ancestor in a subtype chain, so a value of the narrower type would fit both and its tag would be ambiguous (R-05-DISJOINT-1)",
					other.Name, uc.Name)
				break
			}
		}
	}
}

// inSubtypeChain reports whether anc is ti itself or one of its
// declared ancestors (TypeInfo.Parent).
func inSubtypeChain(ti, anc *TypeInfo) bool {
	for t := ti; t != nil; t = t.Parent {
		if t == anc {
			return true
		}
	}
	return false
}

// checkVariantNamesNew reports a variant of a variant list whose name is
// a type declared in the same scope: inside `( ... )` every name is new
// (R-05-INLINE-6). A union that needs an existing type combines it with
// `|` instead.
func (r *resolver) checkVariantNamesNew(d *parse.TypeDecl, scope *Scope) {
	var names []parse.Ident
	switch b := d.Body.(type) {
	case *parse.UnionTypeBody:
		if !b.VariantList {
			return
		}
		for _, m := range b.Members {
			names = append(names, m.Name)
		}
	case *parse.EnumType:
		names = b.Variants
	default:
		return
	}
	for _, n := range names {
		for _, s := range scope.Symbols[n.Name] {
			if s != nil && s.Kind == SymType && s.Decl != parse.Node(d) {
				r.errorf(n.Span, "E_TYPE",
					"variant %q of %q has the name of an existing type: a variant list declares new names only; to include the type %q, combine it with `|` (R-05-INLINE-6)",
					n.Name, d.Name.Name, n.Name)
				break
			}
		}
	}
}
