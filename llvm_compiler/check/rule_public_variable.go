package check

import "bravac/parse"

// checkPublicVariable enforces R-12-PUBCONT-2 / §12.3: a package's
// public and internal zones may not contain variables. R-12-PUBCONT-1
// enumerates the permitted member kinds: "types, groups, contracts,
// classes, constants (UPPERCASE names), and function declarations".
// The lowercase-snake name `name: Type = init` shape is a variable;
// the parser stores both constants and variables as
// *parse.ConstDecl at package-body level (parse_decl.go:1103-1106
// triggers on `IDENT COLON` regardless of casing), so the constant /
// variable distinction is made here by name-case classification:
// UPPERCASE_SNAKE = constant; anything else = variable.
//
// Function-local TypedVarDecl / MutableVarDecl appear inside
// FunctionDecl bodies, not as direct PackageDecl members, and are
// out of scope. Program-unit inputs (no PackageDecl wrapper) are also
// out of scope: §12.3 R-12-PUBCONT-2 is scoped to packages, and the
// top-level slots of a program-unit file play a different role.
//
// Brief 54 sub-task: closes the second Stage 4 dormant-diagnostic
// activation of the v2.5 drain (brief 52 activated E_RECURSION). The
// diagnostic surfaces R-12-PUBCONT-2 from `surface-only` (gated on
// E_PUBLIC_VARIABLE) to `tested`.
func (c *checker) checkPublicVariable() {
	for _, d := range c.file.Decls {
		pd, ok := d.(*parse.PackageDecl)
		if !ok {
			continue
		}
		for i, m := range pd.Decls {
			var vis parse.Visibility
			if i < len(pd.Visibilities) {
				vis = pd.Visibilities[i]
			}
			if vis == parse.VisPrivate {
				continue
			}
			c.maybeEmitPublicVariable(m, vis)
		}
	}
}

// maybeEmitPublicVariable fires E_PUBLIC_VARIABLE when the member is
// either:
//
//   - a *parse.ConstDecl whose name is not UPPERCASE_SNAKE (per
//     R-12-PUBCONT-1's "(UPPERCASE names)" carve-out — a lowercase
//     or MixedCase name in a package zone names a variable,
//     not a constant); or
//   - a *parse.TypedVarDecl or *parse.MutableVarDecl. The parser
//     does not currently produce these at direct PackageDecl level
//     (parse_decl.go:1083's parsePackageMember accepts only the
//     ConstDecl shape for `name: Type = init`), but the pass covers
//     them for forward-compatibility — were a future parser change
//     to admit explicit `mutable` at package level, the rule would
//     fire without further wiring.
//
// The visibility argument is the already-classified zone (caller
// guarantees vis != VisPrivate) and is used in the diagnostic
// message so the user sees which zone the offending declaration
// sits in.
func (c *checker) maybeEmitPublicVariable(m parse.Node, vis parse.Visibility) {
	switch v := m.(type) {
	case *parse.ConstDecl:
		// Package-level "name: Type = init" parses as ConstDecl
		// regardless of casing. Only UPPERCASE_SNAKE names are
		// constants per Brava convention; lowercase / MixedCase
		// names are variables and forbidden by R-12-PUBCONT-2 in
		// public / internal zones.
		if classifyIdent(v.Name.Name) == classUpper {
			return
		}
		c.errorf(parse.NodeSpan(v), "E_PUBLIC_VARIABLE",
			"package %s zone may not contain variable %q; constants must be UPPERCASE_SNAKE (§12.3 R-12-PUBCONT-2)",
			vis.String(), v.Name.Name)
	case *parse.TypedVarDecl:
		c.errorf(parse.NodeSpan(v), "E_PUBLIC_VARIABLE",
			"package %s zone may not contain variable %q (§12.3 R-12-PUBCONT-2)",
			vis.String(), v.Name.Name)
	case *parse.MutableVarDecl:
		c.errorf(parse.NodeSpan(v), "E_PUBLIC_VARIABLE",
			"package %s zone may not contain mutable variable %q (§12.3 R-12-PUBCONT-2)",
			vis.String(), v.Name.Name)
	}
}
