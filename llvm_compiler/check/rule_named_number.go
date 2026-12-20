package check

import "bravac/parse"

// isNamedNumberNumeric reports whether a kind lies on the numeric tower a
// universal named number may span (finding #232): Count, Integral, Byte,
// range subtypes, `digits` (Real) and `delta` (Decimal). Char, Boolean,
// String, enum and aggregate kinds are excluded — universality is a
// numeric-only mechanism.
func isNamedNumberNumeric(k TypeKind) bool {
	switch k {
	case TkIntegral, TkCountable, TkReal, TkRange, TkByte, TkDecimal:
		return true
	}
	return false
}

// ruleNamedNumberNumeric enforces the agreed scope line for finding #232:
// a named number — a typeless package/top-level constant written without a
// type mark (`NAME = <static numeric expr>`) — is NUMERIC ONLY. A
// non-numeric untyped binding (`DESIGNER = "Maurice"`, `READY = TRUE`) is
// rejected with E_NAMED_NUMBER_NON_NUMERIC and pointed at the typed form.
// Universality spans only the numeric tower; a non-numeric constant wants
// *inference*, a separate mechanism, not *universality*.
func (c *checker) ruleNamedNumberNumeric(cd *parse.ConstDecl) {
	if cd == nil || cd.Typ != nil || cd.Init == nil {
		return // typed constants keep their existing rules; named numbers only
	}
	ti := c.cr.TypeOf[cd.Init]
	if ti != nil && isNamedNumberNumeric(ti.Kind) {
		return
	}
	c.errorf(parse.NodeSpan(cd), "E_NAMED_NUMBER_NON_NUMERIC",
		"named number %q must have a numeric initialiser (universal numbers span only the numeric tower — Count, Integral, Byte, range, digits, delta); declare a non-numeric constant with an explicit type instead (e.g. `%s: String = ...`)",
		cd.Name.Name, cd.Name.Name)
}
