package check

import "bravac/parse"

// libraryRealNames are the standard library's spellings of an
// approximate value of any digits type: its kernels write `Real64` where
// the specification writes `T: Approximate` (§17.4), as they write
// `UniversalInteger` for Integral (R-02-COUNT-14).
var libraryRealNames = map[string]bool{"Real": true, "Real32": true, "Real64": true}

// checkLibraryRealNames rejects `Real`, `Real32` and `Real64` outside the
// standard library and the runtime (R-02-FLOAT-REAL-1, finding #596). They
// carry no range, and every IEEE-float type a program stores declares one
// (R-02-FLOAT-RANGE); there is no run-time "any real" (R-06-STD-3). A
// program declares `type X is digits N a..b`; a gateway exchanging raw
// IEEE values uses Hardware.Float32 / Float64.
func (c *checker) checkLibraryRealNames() {
	if c.isStdlib || c.file == nil || c.inRuntimeUnit() {
		return
	}
	parse.Walk(c.file, func(n parse.Node) {
		var name string
		var span parse.Span
		switch x := n.(type) {
		case *parse.NamedType:
			if len(x.Name) != 1 {
				return
			}
			if sym := c.cr.TypeRefs[x]; sym != nil && sym.Type != typeReal {
				// the name the resolver bound: a program's own type of
				// that name, in any scope (finding #2442)
				return
			}
			name, span = x.Name[0].Name, x.Span
		case *parse.IdentExpr:
			sym := c.cr.Refs[x]
			if sym == nil || sym.Kind != SymType || sym.Type != typeReal {
				return
			}
			name, span = x.Name.Name, x.Name.Span
		default:
			return
		}
		if !libraryRealNames[name] {
			return
		}
		if sym := c.scope.Lookup(name); sym == nil || sym.Type != typeReal {
			return // a program's own declaration of that name
		}
		c.errorf(span, "E_FLOAT_NO_RANGE",
			"`%s` is the standard library's spelling of an approximate value of any digits type; "+
				"declare `type X is digits N a..b` (R-02-FLOAT-REAL-1, R-02-FLOAT-RANGE)", name)
	})
}
