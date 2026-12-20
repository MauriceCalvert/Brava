package check

import (
	"sort"
	"strings"

	"bravac/parse"
)

// nameSkeleton is R-01-SKELETON-1: a name's letters and digits,
// lowercased, with underscores removed (`half_way` and `halfway` share
// `halfway`).
func nameSkeleton(n string) string {
	return strings.ToLower(strings.ReplaceAll(n, "_", ""))
}

// checkSkeletons enforces R-01-SKELETON-2 (finding #430): two different
// names of the same category (lowercase, MixedCase, UPPERCASE)
// whose skeletons are equal may not both be visible in one scope. Each
// scope's own declarations are compared with each other and with those of
// its enclosing scopes in this compilation unit. Enumeration and union
// variants are compared only within their own type (a variant sharing a
// skeleton with an unrelated name is not checked here), names imported
// from used packages are not compared, and the compiler-private runtime
// package is exempt.
func (c *checker) checkSkeletons() {
	if c.inRuntimeUnit() {
		return
	}
	reported := map[[2]*Symbol]bool{}
	// Deterministic order: sort scopes by their owner's position.
	scopes := make([]*Scope, 0, len(c.cr.Scopes))
	for _, s := range c.cr.Scopes {
		if s != nil && s.Kind != ScopeUniverse {
			scopes = append(scopes, s)
		}
	}
	sort.Slice(scopes, func(i, j int) bool {
		return scopeStart(scopes[i]) < scopeStart(scopes[j])
	})
	// Each scope's candidates grouped by category and skeleton (in name
	// order), built once: comparing every pair was quadratic in a scope.
	type skelKey struct {
		class int
		skel  string
	}
	groups := map[*Scope]map[skelKey][]*Symbol{}
	groupsOf := func(p *Scope) map[skelKey][]*Symbol {
		if g, ok := groups[p]; ok {
			return g
		}
		g := map[skelKey][]*Symbol{}
		for _, b := range skeletonCandidates(p) {
			k := skelKey{classifyIdent(b.Name), nameSkeleton(b.Name)}
			g[k] = append(g[k], b)
		}
		groups[p] = g
		return g
	}
	for _, s := range scopes {
		own := skeletonCandidates(s)
		for _, a := range own {
			ka := skelKey{classifyIdent(a.Name), nameSkeleton(a.Name)}
			// Compare with later own names, then with every enclosing scope.
			for p := s; p != nil && p.Kind != ScopeUniverse; p = p.Parent {
				for _, b := range groupsOf(p)[ka] {
					if a == b || a.Name == b.Name {
						continue
					}
					key := [2]*Symbol{a, b}
					if a.Name > b.Name {
						key = [2]*Symbol{b, a}
					}
					if reported[key] {
						continue
					}
					reported[key] = true
					c.errorf(parse.NodeSpan(a.Decl), "E_NAME_SKELETON",
						"names %q and %q share the skeleton %q in one scope; rename one (R-01-SKELETON-2)",
						a.Name, b.Name, nameSkeleton(a.Name))
				}
			}
		}
	}
}

// skeletonCandidates returns a scope's own declared names that take part
// in the skeleton check: named symbols with a declaration in this unit,
// excluding the `_` discard, enumeration and union variants, and
// packages.
func skeletonCandidates(s *Scope) []*Symbol {
	var out []*Symbol
	names := make([]string, 0, len(s.Symbols))
	for n := range s.Symbols {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		syms := s.Symbols[n]
		if len(syms) == 0 || n == "_" || !isIdentLike(n) {
			continue
		}
		sym := syms[0]
		if sym == nil || sym.Decl == nil || sym.Kind == SymPackage {
			continue
		}
		if sym.Kind == SymConstant {
			if _, isTypeDecl := sym.Decl.(*parse.TypeDecl); isTypeDecl {
				continue // an enumeration or union variant
			}
		}
		out = append(out, sym)
	}
	return out
}

func scopeStart(s *Scope) int {
	if s.Owner == nil {
		return -1
	}
	return parse.NodeSpan(s.Owner).Start
}
