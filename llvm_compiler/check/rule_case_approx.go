package check

import "bravac/parse"

// ruleCaseApprox enforces R-02-FLOAT-3 / §2.4.2 (post-2026-05
// decimal/i128 rename; was R-02-APPROX-3): IEEE-float real types are
// not Equatable and therefore cannot be the subject of a case/when
// value dispatch. The check fires when the case subject's resolved
// type is a float-real.
func (c *checker) ruleCaseApprox(st *parse.CaseStmt) {
	if st == nil {
		return
	}
	ti := c.cr.TypeOf[st.Subject]
	if ti != nil && (ti.Kind == TkDecimal || IsRangeValue(ti)) {
		// A delta value and a range value are no discrete values: a case
		// dispatches on discrete values and unions only (R-10-CASE-1, FX14).
		c.errorf(exprAnchor(st.Subject, st.Span), "E_TYPE",
			"a case subject is a discrete value or a union (R-10-CASE-1); %q is not discrete: compare it in an `if`",
			c.typeName(ti))
		return
	}
	if !isApprox(ti) {
		return
	}
	c.errorf(exprAnchor(st.Subject, st.Span), "E_TYPE",
		"case dispatch requires Equatable; approximate type %q has no canonical equality",
		c.typeName(ti))
}

// ruleCaseOptional rejects a `case` whose subject is an optional `@T`
// (finding #1146). A case operates on discrete values and union types
// (R-10-CASE-1); `@T` is neither — NONE is a literal, not a type
// (R-08-NONE-4), so `when NONE` names no member — and the `?` guard is
// the only test for NONE (R-08-CHECK-5, R-08-ONE-1). The subject is
// guarded first: `if x? … case x is …`.
func (c *checker) ruleCaseOptional(st *parse.CaseStmt) {
	if st == nil {
		return
	}
	ti := c.cr.TypeOf[st.Subject]
	if ti == nil || ti.Kind != TkRef {
		return
	}
	c.errorf(exprAnchor(st.Subject, st.Span), "E_TYPE",
		"a case subject is a discrete value or a union (R-10-CASE-1); an optional %q is tested with `?`, the only test for NONE (R-08-CHECK-5): guard it, then case on the narrowed value",
		c.typeName(ti))
}
