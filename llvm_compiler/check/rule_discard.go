package check

import "bravac/parse"

// ruleDiscardRead rejects any read of the discard sink `_` per
// R-01-DISCARD-5 / §1.1.1. The scanner emits `_` as IDENT, so the
// AST carries it as an IdentExpr; we reject every occurrence except
// the LHS of an assignment (the dispatcher routes assignment targets
// through ruleExprLHS, which skips the discard check).
func (c *checker) ruleDiscardRead(e parse.Expr) {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return
	}
	if id.Name.Name != "_" {
		return
	}
	c.errorf(id.Span, "E_LEX_RESERVED",
		"reading `_` is not allowed; `_` is the discard sink, never a readable binding")
}
