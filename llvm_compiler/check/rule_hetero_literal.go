package check

import "bravac/parse"

// ruleHeteroListLiteral enforces R-09-IDX-10: `List("fred", 42)` is
// a compile error — the element type must be uniform. Brava has no
// anonymous tuple. The rule fires when a List literal has at least
// two arguments whose resolved types disagree on Kind.
//
// Conservative: only fires when every argument has a non-Bad
// resolved type and at least two of them have different Kinds.
// Bare integer / count literals with `BadType` are skipped so the
// rule doesn't trip on unresolvable elements.
func (c *checker) ruleHeteroListLiteral(call *parse.CallExpr) {
	if call == nil || len(call.Args) < 2 {
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	if id.Name.Name != "List" && id.Name.Name != "Set" {
		return
	}
	var firstKind TypeKind
	have := false
	for _, a := range call.Args {
		if a.KeyExpr != nil {
			return // map-style usage — different validation path
		}
		t := c.cr.TypeOf[a.Value]
		if t == nil || t.Kind == TkBad {
			return
		}
		if !have {
			firstKind = t.Kind
			have = true
			continue
		}
		if t.Kind != firstKind {
			c.errorf(call.Span, "E_TYPE",
				"heterogeneous %s literal: element types disagree", id.Name.Name)
			return
		}
	}
}
