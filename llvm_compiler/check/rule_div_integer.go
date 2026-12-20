package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleIntegerDivision enforces R-09-DIV-5 / §9.7: real `/` is not
// defined on integer or range operands. Programs that need integer
// quotient / remainder must call `Math.quotient(a, b)` /
// `Math.remainder(a, b)`.
//
// The runtime package `rt` is the carve-out: the runtime IS the
// integer primitives. The c.inRuntimeUnit() guard preserves
// integer `/` for runtime use — do not "fix" by removing.
func (c *checker) ruleIntegerDivision(bin *parse.BinaryExpr) {
	if bin == nil || bin.Op != scan.SLASH {
		return
	}
	if c.inRuntimeUnit() {
		return
	}
	lt := c.cr.TypeOf[bin.Left]
	rt := c.cr.TypeOf[bin.Right]
	if isIntegralKind(lt) && isIntegralKind(rt) {
		c.errorf(bin.Span, "E_TYPE",
			"integer `/` is not defined; use Math.quotient(a, b) for floor division")
	}
}

// isIntegralKind reports whether the type is an integer flavour
// (signed Count, Countable, Integral, a range subtype, or the
// built-in Byte — finding #330: Byte was omitted, so `a / b` on Byte
// operands compiled silently while the equivalent `0..255` subtype
// was rejected; `/=` shared the hole through ruleCompoundDivide).
func isIntegralKind(t *TypeInfo) bool {
	if t == nil {
		return false
	}
	switch t.Kind {
	case TkIntegral, TkCountable, TkRange, TkByte:
		return true
	}
	return false
}

// ruleStringArithmetic enforces R-02-ARITH-2 / §1.5.2: the arithmetic
// operators are defined on integer and real operands only. A String
// operand under `+` `-` `*` `/` `**` is a type error — finding #328:
// `a - b` on two Strings was accepted and lowered to integer
// subtraction over the string HEADERS, producing a corrupt "String"
// holding pointer-arithmetic garbage. (`&` is the concatenation
// operator and parses as a ConcatExpr, so it never reaches here.)
func (c *checker) ruleStringArithmetic(bin *parse.BinaryExpr) {
	if bin == nil {
		return
	}
	switch bin.Op {
	case scan.PLUS, scan.MINUS, scan.STAR, scan.SLASH, scan.STARSTAR:
	default:
		return
	}
	lt := c.cr.TypeOf[bin.Left]
	rt := c.cr.TypeOf[bin.Right]
	if (lt != nil && IsText(lt)) || (rt != nil && IsText(rt)) {
		c.errorf(bin.Span, "E_TYPE",
			"arithmetic operators are not defined on String operands; use `&` for concatenation")
	}
}
