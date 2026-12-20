package check

import "bravac/parse"

// ruleApproxConversion enforces R-02-FLOAT-4 / §2.4.2 (post-2026-05
// decimal/i128 rename; was R-02-APPROX-4): assigning between an
// IEEE-float type and a delta-fixed-point type without an explicit
// conversion is rejected with E_CONVERSION. The rule fires when the
// declared variable type and the initialiser expression's type
// disagree on the approximate/exact flavour flag.
func (c *checker) ruleApproxConversion(typ parse.TypeExpr, init parse.Expr, span parse.Span) {
	if typ == nil || init == nil {
		return
	}
	declared := c.resolveTypeName(typ)
	if !isNamedRealType(declared) {
		return
	}
	actual := c.cr.TypeOf[init]
	if !isNamedRealType(actual) {
		return
	}
	if IsApproximate(declared) == IsApproximate(actual) {
		return
	}
	c.errorf(exprAnchor(init, span), "E_CONVERSION",
		"cannot assign between approximate and exact real types without an explicit conversion")
}

// isNamedRealType reports whether ti is a named real type: either a
// `digits N a..b` IEEE-float (TkReal) or a `delta D a..b` fixed-point
// (TkDecimal). The literal-real singleton typeReal is excluded so
// untyped literals (e.g. `100.00` flowing into a Currency-declared
// variable) keep flowing across the approx/exact boundary without an
// explicit conversion. Post-2026-05 finding #68: the Approximate/Exact
// bool flags are gone; IsApproximate already excludes typeReal, but we
// also need to admit TkDecimal here.
func isNamedRealType(ti *TypeInfo) bool {
	if ti == nil || ti == typeReal {
		return false
	}
	return ti.Kind == TkReal || ti.Kind == TkDecimal
}

// exprAnchor is the span a diagnostic about expression e reports: e's
// own span, or fallback when e has none. Rules that judge one operand
// of a statement anchor there rather than at the statement start
// (finding #607).
func exprAnchor(e parse.Expr, fallback parse.Span) parse.Span {
	if e == nil {
		return fallback
	}
	if sp := parse.NodeSpan(e); sp != (parse.Span{}) {
		return sp
	}
	return fallback
}
