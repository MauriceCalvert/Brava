package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleRealLiteralContext enforces R-01-NUMLIT_TYPE-3 / §1.5: a real
// literal compared against an integer literal has no context that
// fixes its target type and is a compile error. The check fires only
// on direct (RealLiteral, IntLiteral) operand pairs in a comparison;
// pairs where one side is a typed binding (variable, constant) are
// already typed by their declaration and do not need the check.
func (c *checker) ruleRealLiteralContext(e *parse.BinaryExpr) {
	if e == nil || !isComparisonOp(e.Op) {
		return
	}
	if isRealVsIntLiteral(e.Left, e.Right) || isRealVsIntLiteral(e.Right, e.Left) {
		c.errorf(e.Span, "E_TYPE",
			"real literal has no target type in this comparison; bind it through a typed declaration first")
	}
}

func isComparisonOp(op scan.TokenKind) bool {
	switch op {
	case scan.LT, scan.GT, scan.LTEQ, scan.GTEQ, scan.EQEQ, scan.SLASHEQ:
		return true
	}
	return false
}

func isRealVsIntLiteral(a, b parse.Expr) bool {
	_, aReal := a.(*parse.RealLiteral)
	bLit, bInt := b.(*parse.IntLiteral)
	return aReal && bInt && !bLit.UnitOne // the quantity one adopts its context (R-02-UNIT-5)
}
