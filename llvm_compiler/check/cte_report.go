package check

import (
	"strings"

	"bravac/diag"
	"bravac/parse"
)

// reportUnevaluatedConsts is the compile error E_CTE_UNSUPPORTED
// (R-12-CONST-11, finding #1672): every package constant of the unit has a
// value the compiler evaluated and holds as static data, so a constant the
// evaluator could not evaluate, or whose value has no static form, is
// refused where it is declared. It runs once every constant of the unit has
// been folded, so the static value of one that names another is settled.
func (c *checker) reportUnevaluatedConsts() {
	for _, d := range c.diags {
		if d.Severity == diag.Error {
			return // the unit already has an error; a constant it left unevaluated is a consequence
		}
	}
	each := func(cd *parse.ConstDecl) {
		if cd == nil || cd.Init == nil {
			return
		}
		sym := c.cr.Symbols[cd]
		if sym == nil || sym.Type == nil || sym.Type.Kind == TkBad {
			return
		}
		if isManifestConst(c.cr, sym) {
			return // the build manifest is read by the driver, not built into the program
		}
		if err := c.cr.cteFailed[cd]; err != nil {
			if cteSecondaryFailure(err) {
				return // the root cause is reported at its own constant, a cycle or an impurity by their own rules
			}
			c.errorf(parse.NodeSpan(cd.Init), "E_CTE_UNSUPPORTED",
				"the initialiser of the constant %q is outside what the compile-time evaluator models: %s (R-12-CONST-11)",
				cd.Name.Name, strings.TrimPrefix(err.msg, "cte: "))
			return
		}
		if _, folded := c.cr.cteFolded[cd]; !folded {
			return // a step limit, a panic or an allocation limit: reported by its own code
		}
		if StaticConst(c.cr, cd) == nil {
			c.errorf(parse.NodeSpan(cd.Init), "E_CTE_UNSUPPORTED",
				"the value of the constant %q of type %s has no static data form (R-12-CONST-11)",
				cd.Name.Name, DisplayName(c.cr, sym.Type))
		}
	}
	for _, d := range c.file.Decls {
		switch n := d.(type) {
		case *parse.PackageDecl:
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					each(cd)
				}
			}
		case *parse.GatewayDecl:
			for _, m := range n.Decls {
				if cd, ok := m.(*parse.ConstDecl); ok {
					each(cd)
				}
			}
		case *parse.ConstDecl:
			each(n)
		}
	}
}

// isManifestConst: the constant is the build manifest's `MANIFEST:
// BuildManifest` (§14.3).
func isManifestConst(cr *CheckResult, sym *Symbol) bool {
	return sym.Name == "MANIFEST"
}

// cteSecondaryFailure: a failure that is not the root cause of a constant's
// being unevaluated: the failure of another constant it names, a cycle
// (E_RECURSION), an impure function (the purity rules' diagnostics).
func cteSecondaryFailure(err *cteError) bool {
	return strings.HasPrefix(err.msg, "cte: constant ") ||
		strings.Contains(err.msg, "is recursive") ||
		strings.Contains(err.msg, "impure function")
}
