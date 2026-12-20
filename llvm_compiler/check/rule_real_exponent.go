package check

import (
	"math"
	"math/big"
	"strconv"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// deltaPowExponentCap bounds the literal exponent of an exact-decimal
// (`delta`) `**` so the lowerer's unrolled repeated multiplication stays
// finite. Real exponents far above this overflow the i128 storage long
// before the cap, so the cap only guards against pathological IR size,
// not against a reachable correct result.
const deltaPowExponentCap = 1024

// ruleRealExponent enforces the operator decision for finding #224 on
// `**` over an exact-decimal (`delta`) base. Real `**` is now defined on
// all three numeric families (§0.6 / R-00-SEM_ARITH-1):
//
//   - integer / range base: unchanged (brava_rt_int_power);
//   - approximate (`digits`) base: lowered via llvm.pow.f64, so any
//     numeric exponent is admissible — no rule fires here;
//   - exact-decimal (`delta`) base: INTEGER EXPONENT ONLY. `delta ** n`
//     is exact repeated multiplication and stays in the decimal-rational
//     domain; a fractional/`digits`/`delta` exponent has no exact decimal
//     result (e.g. Money(2.00) ** Money(0.50) = sqrt(2), irrational) and
//     is rejected here with E_DECIMAL_FRACTIONAL_EXPONENT.
//
// The exponent must additionally be a non-negative integer LITERAL: the
// lowerer unrolls it into repeated emitDeltaMulDiv, so a negative or
// non-constant exponent (which would need a reciprocal or a runtime loop)
// is rejected by the same diagnostic. The message names the concrete
// reason.
func (c *checker) ruleRealExponent(bin *parse.BinaryExpr) {
	if bin == nil || bin.Op != scan.STARSTAR {
		return
	}
	lt := c.cr.TypeOf[bin.Left]
	if !IsExact(lt) {
		// Only an exact-decimal base is restricted. Integer and
		// approximate bases are handled in lowering without a rule.
		return
	}
	lit, ok := bin.Right.(*parse.IntLiteral)
	if !ok {
		c.errorf(bin.Span, "E_DECIMAL_FRACTIONAL_EXPONENT",
			"`**` on a `delta` (exact-decimal) base requires a non-negative integer-literal exponent; a fractional, negative, or non-constant exponent has no exact decimal result (use a `digits` type for approximate exponentiation)")
		return
	}
	n, perr := strconv.ParseInt(strings.ReplaceAll(lit.Text, "_", ""), 0, 64)
	if perr != nil || n < 0 {
		c.errorf(bin.Span, "E_DECIMAL_FRACTIONAL_EXPONENT",
			"`**` on a `delta` (exact-decimal) base requires a non-negative integer-literal exponent")
		return
	}
	if c.deltaPowTooWide(lt, n) {
		c.errorf(bin.Span, "E_INTEGER_CEILING",
			"`** %d` on this `delta` base needs more than 255 bits to evaluate exactly (worst case (max |base| * 10^K) ** %d over the declared bounds); narrow the base type or split the power into rounded factors (R-00-REALPOW-1, R-02-INT_RANGE-5)", n, n)
		return
	}
	if n > deltaPowExponentCap {
		c.errorf(bin.Span, "E_DECIMAL_FRACTIONAL_EXPONENT",
			"`delta` exponent %d exceeds the maximum supported exact-decimal exponent %d", n, deltaPowExponentCap)
		return
	}
}

// deltaPowTooWide reports whether the exact power of a delta base of type
// bt needs more than 255 bits: (max |bound| * 10^K) ** n >= 2^255
// (R-00-REALPOW-1, the evaluation width of exact delta products).
func (c *checker) deltaPowTooWide(bt *TypeInfo, n int64) bool {
	if bt == nil || !bt.HasRealBounds || n < 2 {
		return false
	}
	m := math.Max(math.Abs(bt.RealLow), math.Abs(bt.RealHigh))
	units := new(big.Float).SetFloat64(m)
	units.Mul(units, new(big.Float).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(bt.DecScale)), nil)))
	u, _ := units.Int(nil)
	u.Add(u, big.NewInt(1)) // a bound's float rounding: stay on the safe side
	// bits(u^n) <= n * bits(u); exact when that bound is at the limit
	if int64(u.BitLen())*n <= 255 {
		return false
	}
	if n > 4096 {
		return true
	}
	return new(big.Int).Exp(u, big.NewInt(n), nil).BitLen() > 255
}
