package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleCompoundDivide enforces R-01-OP_COMPOUND-3 / §1.5: the compound
// divide-assign operator `/=` is not defined on integer or range
// operands — there is no integer compound divide. The rule fires on a
// CompoundAssignStmt whose op is SLASH_EQ and whose LHS has an
// integral kind (Integral, Countable, or a range subtype). The fix is
// to call Math.quotient(a, b) and assign the result.
func (c *checker) ruleCompoundDivide(st *parse.CompoundAssignStmt) {
	if st == nil || st.Op != scan.SLASH_EQ {
		return
	}
	lt := c.cr.TypeOf[st.LHS]
	if isIntegralKind(lt) {
		c.errorf(st.Span, "E_TYPE",
			"integer `/=` is not defined; use Math.quotient(a, b) and assign the result")
	}
}
