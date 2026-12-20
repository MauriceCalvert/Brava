package check

import (
	"bravac/parse"
)

// ruleCompareChain enforces R-01-OP_CHAIN-1 / §1.5: comparison
// operators are non-chaining. `a < b < c` is rejected with
// E_COMPARE_CHAIN; write `a < b and b < c` instead. The rule fires
// when a comparison BinaryExpr has a non-parenthesised comparison
// BinaryExpr as either operand.
func (c *checker) ruleCompareChain(bin *parse.BinaryExpr) {
	if bin == nil || !isComparisonOp(bin.Op) {
		return
	}
	if hasNestedComparison(bin.Left) || hasNestedComparison(bin.Right) {
		c.errorf(bin.Span, "E_COMPARE_CHAIN",
			"comparison operators are non-chaining; write `a OP b and b OP c` instead")
	}
}

// hasNestedComparison reports whether e is itself a non-parenthesised
// comparison BinaryExpr — the signal for an illegal compare chain.
// Parenthesising the inner comparison (`(a < b) < c`) acknowledges the
// boolean intent and is permitted.
func hasNestedComparison(e parse.Expr) bool {
	bin, ok := e.(*parse.BinaryExpr)
	if !ok {
		return false
	}
	if bin.Parenthesised {
		return false
	}
	return isComparisonOp(bin.Op)
}
