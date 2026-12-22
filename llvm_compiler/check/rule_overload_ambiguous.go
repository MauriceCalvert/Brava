package check

import (
	"sort"
	"strings"

	"bravac/parse"
)

// checkOverloadSignatures enforces R-11-OVERLOAD-2 (finding #435): two
// overloads of one name in one scope whose parameter types are the same
// (so they differ only in return type, or not at all) are ambiguous, and
// rejected with E_NAME_AMBIGUOUS at the later declaration. The runtime
// package is exempt.
func (c *checker) checkOverloadSignatures() {
	if c.inRuntimeUnit() {
		return
	}
	scopes := make([]*Scope, 0, len(c.cr.Scopes))
	for _, s := range c.cr.Scopes {
		if s != nil && s.Kind != ScopeUniverse {
			scopes = append(scopes, s)
		}
	}
	sort.Slice(scopes, func(i, j int) bool { return scopeStart(scopes[i]) < scopeStart(scopes[j]) })
	seen := map[*parse.FunctionDecl]bool{}
	for _, s := range scopes {
		names := make([]string, 0, len(s.Symbols))
		for n := range s.Symbols {
			names = append(names, n)
		}
		sort.Strings(names)
		for _, n := range names {
			var fns []*parse.FunctionDecl
			var syms []*Symbol
			var sigs []string
			for _, sym := range s.Symbols[n] {
				fd, ok := sym.Decl.(*parse.FunctionDecl)
				if !ok || sym.Kind != SymFunction || sym.Type == nil || seen[fd] {
					continue
				}
				dup := false
				for _, f := range fns {
					if f == fd {
						dup = true
					}
				}
				if dup {
					continue
				}
				fns = append(fns, fd)
				syms = append(syms, sym)
				sigs = append(sigs, paramSignature(fd))
			}
			for j := 1; j < len(fns); j++ {
				for i := 0; i < j; i++ {
					if sigs[i] != sigs[j] || strings.Contains(sigs[i], "<bad>") || fileScopedApart(syms[i], syms[j]) {
						continue
					}
					seen[fns[j]] = true
					c.errorf(fns[j].Name.Span, "E_NAME_AMBIGUOUS",
						"function %q is declared twice with the same parameter types (%s); overloads that differ only in return type are ambiguous (R-11-OVERLOAD-2)",
						n, sigs[j])
					break
				}
			}
			c.checkContractOverlaps(n, fns, syms, seen) // R-11-OVERLOAD-3
		}
	}
}

// fileScopedApart reports whether two functions of one package can never
// both be candidates for a call: both are private, in different files
// (R-12-MULTIFILE-11, finding #2595). A private function beside a public or
// internal one of the same spelling is E_SHADOW (R-12-MULTIFILE-12).
func fileScopedApart(a, b *Symbol) bool {
	return a.Visibility == Private && b.Visibility == Private &&
		a.File != nil && b.File != nil && a.File != b.File
}

// paramSignature renders a function's parameter list as written — each
// parameter's mode (`mutable`) and type expression, constraints included —
// so `f(s: List(T))` and `f(mutable s: List(T))` are distinct overloads.
func paramSignature(fd *parse.FunctionDecl) string {
	parts := make([]string, len(fd.Params))
	for i, p := range fd.Params {
		t := renderTypeExpr(p.Typ)
		if p.TypeParam != nil { // `to: type U: Approximate`: the contract tells overloads apart
			t = "type " + p.TypeParam.Name.Name + ": " + constraintName(p.TypeParam.Constraint)
		}
		if p.Mutable {
			t = "mutable " + t
		}
		parts[i] = t
	}
	return "(" + strings.Join(parts, ", ") + ")"
}

func renderTypeExpr(t parse.TypeExpr) string {
	switch x := t.(type) {
	case nil:
		return "?"
	case *parse.NamedType:
		ns := make([]string, len(x.Name))
		for i, n := range x.Name {
			ns[i] = n.Name
		}
		return strings.Join(ns, ".")
	case *parse.RefType:
		return "@" + renderTypeExpr(x.Elem)
	case *parse.ParamType:
		as := make([]string, len(x.Args))
		for i, a := range x.Args {
			as[i] = renderTypeExpr(a)
		}
		return renderTypeExpr(x.Base) + "(" + strings.Join(as, ", ") + ")"
	case *parse.ConstrainedType:
		return x.Name.Name + ": " + renderTypeExpr(x.Constraint)
	case *parse.FuncType:
		ps := make([]string, len(x.Params))
		for i, a := range x.Params {
			ps[i] = renderTypeExpr(a)
		}
		rs := make([]string, len(x.Returns))
		for i, a := range x.Returns {
			rs[i] = renderTypeExpr(a)
		}
		return "function(" + strings.Join(ps, ", ") + ") return " + strings.Join(rs, ", ") +
			parse.RenderFuncEffects(x, renderTypeExpr)
	}
	return "<bad>" // an unrendered shape is never reported as a clash
}
