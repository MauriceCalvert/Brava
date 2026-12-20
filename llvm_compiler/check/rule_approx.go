package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleApproxEquality enforces R-02-FLOAT-2 (post-2026-05 decimal/i128
// rename; was R-02-APPROX-2): `==` and `<>` on IEEE-float real types
// (`digits N`) are compile errors. Floating-point equality is not
// meaningful in a verifiable language; programmers must compare via
// an explicit tolerance.
//
// The predicate fires when either operand of an equality operator
// resolves to a float-typed value. The diagnostic code retains the
// surface meaning under its renamed identifier E_FLOAT_EQUALITY.
func (c *checker) ruleApproxEquality(bin *parse.BinaryExpr) {
	if bin == nil {
		return
	}
	if bin.Op != scan.EQEQ && bin.Op != scan.SLASHEQ {
		return
	}
	if c.isApproxType(bin.Left) || c.isApproxType(bin.Right) {
		c.errorf(bin.Span, "E_FLOAT_EQUALITY",
			"equality on IEEE-float real types is a compile error; compare via an explicit tolerance")
	}
}

// isApproxType reports whether e resolves to an approximate-real type.
func (c *checker) isApproxType(e parse.Expr) bool {
	return IsApproximate(c.cr.TypeOf[e])
}
