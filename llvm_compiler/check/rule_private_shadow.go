package check

import (
	"sort"

	"bravac/parse"
)

// checkPrivateShadow enforces R-12-MULTIFILE-12 (finding #435): a
// `private` package-level name may not reuse the spelling of a `public`
// or `internal` name of the same package, whichever file declares it —
// otherwise the same reference would mean different things in different
// files. The private declaration is rejected with E_SHADOW. The runtime
// package is exempt.
func (c *checker) checkPrivateShadow() {
	if c.inRuntimeUnit() {
		return
	}
	for _, s := range c.cr.Scopes {
		if s == nil || s.Kind != ScopePackage {
			continue
		}
		names := make([]string, 0, len(s.Symbols))
		for n := range s.Symbols {
			names = append(names, n)
		}
		sort.Strings(names)
		for _, n := range names {
			var shown, hidden *Symbol
			for _, sym := range s.Symbols[n] {
				if sym == nil || sym.Decl == nil {
					continue
				}
				if sym.Visibility == Private {
					if hidden == nil {
						hidden = sym
					}
				} else if shown == nil {
					shown = sym
				}
			}
			if shown == nil || hidden == nil {
				continue
			}
			c.errorf(parse.NodeSpan(hidden.Decl), "E_SHADOW",
				"private %q reuses the name of a public or internal declaration of this package; rename one (R-12-MULTIFILE-12)",
				n)
		}
	}
}
