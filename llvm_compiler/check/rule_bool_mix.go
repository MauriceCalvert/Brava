package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleBoolMix enforces the spec's single boolean-precedence tier (§9):
// mixing two of {and, or, xor} in one expression requires explicit
// parentheses on the tighter sub-expression, and a leading `not` cannot
// be directly combined with a following binary boolean operator
// without parens.
//
// Three rules share this predicate:
//
//   - R-01-OP_BOOL-2 — surfaced under the lexical chapter.
//   - R-09-MIX-1     — `a and b or c` rejected; `(a and b) or c` accepted.
//   - R-09-MIX-2     — `not a and b` rejected; `(not a) and b` accepted.
//
// The parser records a Parenthesised bit on BinaryExpr and UnaryExpr
// whenever the source wrapped the expression in `(...)`. The rule fires
// when an unparenthesised LEFT child uses a different boolean-tier
// operator from its parent. RHS `not` does not fire (`a and not b` is
// permitted; nothing follows the `not` to create ambiguity).
func (c *checker) ruleBoolMix(bin *parse.BinaryExpr) {
	if !isBinaryBool(bin.Op) {
		return
	}
	if bin.Implies {
		// `a implies b` (R-09-IMPLIES-2): the written left operand sits
		// under the synthesised, parenthesised `not`. Mixing with
		// another boolean operator needs parentheses like and/or/xor,
		// and implication does not chain (`a implies b implies c` has
		// no reading the language blesses).
		c.checkImpliesOperand(impliesOperand(bin), bin.Right)
		return
	}
	c.checkBoolLeftChild(bin.Left, bin.Op)
	c.checkBoolRightChild(bin.Right, bin.Op)
}

// ruleBoolOperands enforces strict typing of the boolean operators
// (R-01-OP_BOOL-4, R-09-IMPLIES-3): the operands of `not`, `and`, `or`,
// `xor` and `implies` are Boolean. A number, character, string,
// enumeration or type-parameter operand has no truthiness; it is E_TYPE (a comparison
// states the intent). For an implication the synthesised `not` is
// skipped and the written left operand is checked.
func (c *checker) ruleBoolOperands(op scan.TokenKind, implies bool, operands ...parse.Expr) {
	if op != scan.KW_NOT && !isBinaryBool(op) {
		return
	}
	for k, e := range operands {
		if implies && k == 0 {
			e = impliesOperand(&parse.BinaryExpr{Left: e})
		}
		ti := c.cr.TypeOf[e]
		if ti == nil {
			continue
		}
		if isClearlyNotBoolean(ti) {
			word := tokenSymbol(op)
			if implies {
				word = "implies"
			}
			c.errorf(parse.NodeSpan(e), "E_TYPE",
				"the operands of `%s` are Boolean, got %s: write a comparison (R-09-IMPLIES-3)",
				word, DisplayName(c.cr, ti))
		}
	}
}

// isClearlyNotBoolean reports a type that is certainly not Boolean: a
// number, character, string, enumeration, or a declared type parameter.
// A generic body is checked once, for the parameter itself
// (R-11-TYPEPARAM-4): no contract a parameter can carry makes every
// admitted type Boolean (Discrete admits the integers), so a parameter
// has no truthiness. Only a parameter the program declares is judged
// (ParamName set); a nameless TkTypeParam is the checker's own
// "unresolved" kind and stays unjudged, as do unions and TkBad.
func isClearlyNotBoolean(ti *TypeInfo) bool {
	switch ti.Kind {
	case TkIntegral, TkCountable, TkRange, TkReal, TkDecimal, TkByte,
		TkChar, TkEnum, TkString:
		return true
	case TkTypeParam:
		return ti.ParamName != ""
	}
	return false
}

// impliesOperand returns the written left operand of an implication.
func impliesOperand(bin *parse.BinaryExpr) parse.Expr {
	if u, ok := bin.Left.(*parse.UnaryExpr); ok {
		return u.X
	}
	return bin.Left
}

// checkImpliesOperand rejects an unparenthesised boolean-tier operand of
// `implies` (R-09-IMPLIES-2) and a bare `not name` on the left, the same
// guard R-09-MIX-2 applies to the other operators.
func (c *checker) checkImpliesOperand(l, r parse.Expr) {
	for _, child := range []parse.Expr{l, r} {
		switch e := child.(type) {
		case *parse.BinaryExpr:
			if !e.Parenthesised && isBinaryBool(e.Op) {
				c.errorf(e.Span, "E_TYPE",
					"%s and implies require parentheses: an `implies` operand that is itself a boolean operator is written in parentheses (R-09-IMPLIES-2)",
					boolOpWord(e))
			}
		case *parse.UnaryExpr:
			if child == l && !e.Parenthesised && e.Op == scan.KW_NOT && isPlainIdent(e.X) {
				c.errorf(e.Span, "E_TYPE",
					"`not` combined with implies requires parentheses (R-09-IMPLIES-2)")
			}
		}
	}
}

// boolOpWord names the source operator of a boolean binary, `implies`
// for the desugared implication.
func boolOpWord(b *parse.BinaryExpr) string {
	if b.Implies {
		return "implies"
	}
	return tokenSymbol(b.Op)
}

// checkBoolLeftChild fires the mix rule for either an unparenthesised
// different-op binary boolean or a leading `not` followed by a binary
// boolean parent.
func (c *checker) checkBoolLeftChild(child parse.Expr, parentOp scan.TokenKind) {
	switch e := child.(type) {
	case *parse.BinaryExpr:
		if e.Parenthesised {
			return
		}
		if isBinaryBool(e.Op) && (e.Op != parentOp || e.Implies) {
			c.errorf(e.Span, "E_TYPE",
				"mixed boolean operators %s and %s require parentheses",
				boolOpWord(e), tokenSymbol(parentOp))
		}
	case *parse.UnaryExpr:
		if e.Parenthesised {
			return
		}
		// `not` combined with a binary boolean op needs parens ONLY
		// when its operand is a bare value where the user might read
		// `not a and b` as `not (a and b)`. With a postfix operand
		// (`a?`, `m.field`, `f(x)`) precedence is visually clear and
		// the spec test corpus accepts the form without parens.
		if e.Op == scan.KW_NOT && isPlainIdent(e.X) {
			c.errorf(e.Span, "E_TYPE",
				"`not` combined with %s requires parentheses",
				tokenSymbol(parentOp))
		}
	}
}

// isPlainIdent reports whether e is a bare identifier (no postfix:
// no `?`, no `.`, no call, no index). Used by the `not` mixing rule
// to allow `not ref? and not other?` while still rejecting
// `not a and b` where `a` is a plain Boolean.
func isPlainIdent(e parse.Expr) bool {
	_, ok := e.(*parse.IdentExpr)
	return ok
}

// checkBoolRightChild handles the right operand of a binary boolean.
// Different-op binary boolean still requires parens (`a or b and c`
// rejected for the same reason as `a and b or c`). A trailing `not`
// is not flagged here.
func (c *checker) checkBoolRightChild(child parse.Expr, parentOp scan.TokenKind) {
	bin, ok := child.(*parse.BinaryExpr)
	if !ok || bin.Parenthesised {
		return
	}
	if isBinaryBool(bin.Op) && (bin.Op != parentOp || bin.Implies) {
		c.errorf(bin.Span, "E_TYPE",
			"mixed boolean operators %s and %s require parentheses",
			tokenSymbol(parentOp), boolOpWord(bin))
	}
}

// isBinaryBool reports whether k is one of the binary boolean
// operators that share a single precedence tier.
func isBinaryBool(k scan.TokenKind) bool {
	return k == scan.KW_AND || k == scan.KW_OR || k == scan.KW_XOR
}

// tokenSymbol returns the human-readable spelling of a boolean
// operator token, for use in diagnostic messages.
func tokenSymbol(k scan.TokenKind) string {
	switch k {
	case scan.KW_AND:
		return "and"
	case scan.KW_OR:
		return "or"
	case scan.KW_XOR:
		return "xor"
	case scan.KW_NOT:
		return "not"
	}
	return k.String()
}
