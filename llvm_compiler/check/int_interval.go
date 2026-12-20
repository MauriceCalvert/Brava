package check

import (
	"math/big"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// Worst-case integer ranges (R-02-INT_RANGE-3/-5/-6, finding #453).
//
// The worst-case range of an integer sub-expression is computed from its
// operands' declared ranges: a literal is its own value, a value of a
// bounded integer type (a range type, Byte) spans its bounds, and
// `+ - * **` and unary minus combine those intervals exactly. Anything
// else — an unbounded Integral, a call result of unbounded type, a
// division — makes the interval unknown (ok = false), and the analysis
// claims nothing about it.

// intervalCapBits bounds the size of tracked bounds so `2 ** n` over a
// huge n cannot build astronomically large integers: past it the interval
// is saturated, which is already far beyond the 128-bit ceiling.
const intervalCapBits = 1024

var intervalCap = new(big.Int).Lsh(big.NewInt(1), intervalCapBits)

// IntInterval is an inclusive integer interval, with a flag recording
// whether any operand is a run-time value (a static expression over
// literals is folded exactly and is exempt from the ceiling).
type IntInterval struct {
	Lo, Hi  *big.Int
	Runtime bool
}

// Bits is the width the interval needs: the unsigned bit length of its
// magnitude, plus a sign bit when it reaches below zero. `2 ** 100`
// needs 101 bits (R-02-INT_RANGE-6).
func (iv IntInterval) Bits() int {
	b := iv.Hi.BitLen()
	if iv.Lo.Sign() < 0 {
		// Two's complement: -(2 ** (n - 1)) <= lo needs n - 1 >= the bit
		// length of -lo - 1 (R-02-ATTR-13), so -128 needs 8 bits and the
		// signed 128-bit range exactly 128 (FX14: -lo's own length counted
		// the power of two once more, 129, and an operand of that range
		// hid the ceiling of the expression above it).
		m := new(big.Int).Neg(iv.Lo)
		m.Sub(m, big.NewInt(1))
		if n := m.BitLen(); n > b {
			b = n
		}
		b++
	}
	return b
}

var (
	minI64 = big.NewInt(-1 << 63)
	maxI64 = big.NewInt(1<<63 - 1)
)

// FitsI64 reports whether every value of the interval is a signed 64-bit
// integer, so i64 arithmetic producing it cannot wrap.
func (iv IntInterval) FitsI64() bool {
	return iv.Lo.Cmp(minI64) >= 0 && iv.Hi.Cmp(maxI64) <= 0
}

func saturate(x *big.Int) *big.Int {
	if x.Cmp(intervalCap) > 0 {
		return new(big.Int).Set(intervalCap)
	}
	if n := new(big.Int).Neg(intervalCap); x.Cmp(n) < 0 {
		return n
	}
	return x
}

func minMax(vals ...*big.Int) (*big.Int, *big.Int) {
	lo, hi := vals[0], vals[0]
	for _, v := range vals[1:] {
		if v.Cmp(lo) < 0 {
			lo = v
		}
		if v.Cmp(hi) > 0 {
			hi = v
		}
	}
	return new(big.Int).Set(lo), new(big.Int).Set(hi)
}

// IsIntArith reports whether e is `a + b`, `a - b` or `a * b` — the
// operators the wide (128-bit) lowering evaluates.
func IsIntArith(e parse.Expr) (*parse.BinaryExpr, bool) {
	b, ok := e.(*parse.BinaryExpr)
	if !ok {
		return nil, false
	}
	switch b.Op {
	case scan.PLUS, scan.MINUS, scan.STAR, scan.STARSTAR:
		return b, true
	}
	return nil, false
}

// IntIntervalOf returns the worst-case interval of e, or ok = false when
// it is not an integer expression the analysis covers.
func IntIntervalOf(cr *CheckResult, e parse.Expr) (IntInterval, bool) {
	switch x := e.(type) {
	case *parse.IntLiteral:
		v, ok := new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0)
		if !ok {
			return IntInterval{}, false
		}
		return IntInterval{Lo: v, Hi: new(big.Int).Set(v)}, true
	case *parse.UnaryExpr:
		if x.Op != scan.MINUS {
			return IntInterval{}, false
		}
		a, ok := IntIntervalOf(cr, x.X)
		if !ok {
			return IntInterval{}, false
		}
		return IntInterval{Lo: new(big.Int).Neg(a.Hi), Hi: new(big.Int).Neg(a.Lo), Runtime: a.Runtime}, true
	case *parse.BinaryExpr:
		if cv := ExactConversionOf(cr, x); cv != nil && cv.Kind == ExactBind {
			// `x to U` bound to an integer slot: the stored integers of x
			// times K, plus C between scales (R-02-UNIT-10, R-02-SCALE-4)
			if cv.Target == nil || cv.Target.Kind == TkDecimal {
				return IntInterval{}, false
			}
			lo, hi := storedBounds(cv.Src)
			lo, hi = new(big.Int).Mul(lo, cv.K), new(big.Int).Mul(hi, cv.K)
			return IntInterval{Lo: lo.Add(lo, cv.Offset()), Hi: hi.Add(hi, cv.Offset()), Runtime: true}, true
		}
		switch x.Op {
		case scan.PLUS, scan.MINUS, scan.STAR, scan.STARSTAR:
		default:
			return IntInterval{}, false
		}
		if ti := cr.TypeOf[x]; ti != nil && ((ti.HwBits != 0 && !IsWord(ti) && !IsWide(ti)) || ti.Kind == TkDecimal || ti.Kind == TkReal) {
			return IntInterval{}, false
		}
		a, ok := IntIntervalOf(cr, x.Left)
		if !ok {
			return IntInterval{}, false
		}
		b, ok := IntIntervalOf(cr, x.Right)
		if !ok {
			return IntInterval{}, false
		}
		rt := a.Runtime || b.Runtime
		var lo, hi *big.Int
		switch x.Op {
		case scan.PLUS:
			lo, hi = new(big.Int).Add(a.Lo, b.Lo), new(big.Int).Add(a.Hi, b.Hi)
		case scan.MINUS:
			lo, hi = new(big.Int).Sub(a.Lo, b.Hi), new(big.Int).Sub(a.Hi, b.Lo)
		case scan.STAR:
			lo, hi = minMax(
				new(big.Int).Mul(a.Lo, b.Lo), new(big.Int).Mul(a.Lo, b.Hi),
				new(big.Int).Mul(a.Hi, b.Lo), new(big.Int).Mul(a.Hi, b.Hi))
		case scan.STARSTAR:
			if b.Lo.Sign() < 0 {
				return IntInterval{}, false
			}
			lo, hi = powInterval(a, b)
			if a.Lo.Cmp(a.Hi) == 0 && b.Lo.Cmp(b.Hi) == 0 && hi.Cmp(intervalCap) < 0 {
				// A static power (`2 ** 64`) is its exact value (#506).
				lo = new(big.Int).Set(hi)
				if a.Lo.Sign() == 0 && b.Lo.Sign() > 0 {
					lo, hi = big.NewInt(0), big.NewInt(0)
				} else if a.Lo.Sign() < 0 && b.Lo.Bit(0) == 1 {
					lo.Neg(lo)
					hi = new(big.Int).Set(lo)
				}
			}
		}
		return IntInterval{Lo: saturate(lo), Hi: saturate(hi), Runtime: rt}, true
	}
	ti := cr.TypeOf[e]
	if ti == nil {
		return IntInterval{}, false
	}
	// `T'first` / `T'last` of an integer type is a compile-time constant
	// (R-02-ATTR-11): its exact value, exempt from the ceiling like any
	// static expression (FX14: `Huge'last - 1` of the signed 128-bit range).
	if at, ok := e.(*parse.AttrExpr); ok && (at.Attr.Name == "first" || at.Attr.Name == "last") {
		if tt := cr.TypeOf[at.X]; tt != nil {
			ti = tt
		}
		var lo, hi *big.Int
		switch {
		case ti.Kind == TkByte:
			lo, hi = big.NewInt(0), big.NewInt(255)
		case ti.Kind == TkRange && ti.Named && !ti.BoundsUnresolved():
			lo, hi = big.NewInt(ti.Low), big.NewInt(ti.High)
		default:
			if l, h, ok := ExactBounds(ti); ok && !IsIntegralCourier(ti) {
				lo, hi = l, h
			}
		}
		if lo != nil {
			v := lo
			if at.Attr.Name == "last" {
				v = hi
			}
			return IntInterval{Lo: new(big.Int).Set(v), Hi: new(big.Int).Set(v)}, true
		}
	}
	// A conversion T(x) yields x's value, within T's bounds: `Number(3)`
	// is the static 3, not the whole of Number (R-02-INT_RANGE-5 exempts
	// static expressions over literals).
	if call, ok := e.(*parse.CallExpr); ok && len(call.Args) == 1 {
		if id, ok := call.Func.(*parse.IdentExpr); ok {
			if sym := cr.Refs[id]; sym != nil && sym.Kind == SymType {
				if a, ok := IntIntervalOf(cr, call.Args[0].Value); ok {
					if ti.Kind == TkRange && !ti.BoundsUnresolved() {
						if lo := big.NewInt(ti.Low); a.Lo.Cmp(lo) < 0 {
							a.Lo = lo
						}
						if hi := big.NewInt(ti.High); a.Hi.Cmp(hi) > 0 {
							a.Hi = hi
						}
					}
					if ti.Kind == TkByte {
						if lo := big.NewInt(0); a.Lo.Cmp(lo) < 0 {
							a.Lo = lo
						}
						if hi := big.NewInt(255); a.Hi.Cmp(hi) > 0 {
							a.Hi = hi
						}
					}
					if lo, hi, ok := ExactBounds(ti); ok {
						if a.Lo.Cmp(lo) < 0 {
							a.Lo = lo
						}
						if a.Hi.Cmp(hi) > 0 {
							a.Hi = hi
						}
					}
					if a.Lo.Cmp(a.Hi) <= 0 {
						return a, true
					}
				}
			}
		}
	}
	switch ti.Kind {
	case TkRange:
		if ti.BoundsUnresolved() {
			return IntInterval{}, false // unresolved bounds sentinel
		}
		return IntInterval{Lo: big.NewInt(ti.Low), Hi: big.NewInt(ti.High), Runtime: true}, true
	case TkByte:
		return IntInterval{Lo: big.NewInt(0), Hi: big.NewInt(255), Runtime: true}, true
	}
	if lo, hi, ok := ExactBounds(ti); ok {
		// An unsigned 64-bit word type (finding #506) or a wide range
		// (finding #514) spans its exact bounds, so arithmetic on it is
		// evaluated wide and exactly.
		return IntInterval{Lo: lo, Hi: hi, Runtime: true}, true
	}
	return IntInterval{}, false
}

// powInterval bounds a ** n for a in [a.Lo, a.Hi] and n in [b.Lo, b.Hi],
// b.Lo >= 0. The magnitude is at most max(|a|) ** b.Hi; the result is
// negative only when a can be.
func powInterval(a, b IntInterval) (*big.Int, *big.Int) {
	if lo, hi, ok := powIntervalExact(a, b); ok {
		return lo, hi
	}
	maxAbs := new(big.Int).Abs(a.Lo)
	if h := new(big.Int).Abs(a.Hi); h.Cmp(maxAbs) > 0 {
		maxAbs = h
	}
	var mag *big.Int
	switch {
	case maxAbs.Cmp(big.NewInt(1)) <= 0:
		mag = big.NewInt(1)
	case !b.Hi.IsInt64() || int64(maxAbs.BitLen()-1)*b.Hi.Int64() > intervalCapBits:
		mag = new(big.Int).Set(intervalCap)
	default:
		mag = new(big.Int).Exp(maxAbs, b.Hi, nil)
	}
	lo := big.NewInt(0)
	if a.Lo.Sign() < 0 {
		lo = new(big.Int).Neg(mag)
	}
	return lo, new(big.Int).Set(mag)
}

// ruleIntegerCeiling enforces R-02-INT_RANGE-5/-6: a run-time integer
// sub-expression whose worst-case range needs more than 128 bits is
// rejected with E_INTEGER_CEILING. Only the smallest such sub-expression
// is reported (its operands still fit).
func (c *checker) ruleIntegerCeiling(bin *parse.BinaryExpr) {
	iv, ok := IntIntervalOf(c.cr, bin)
	if !ok || !iv.Runtime || iv.Bits() <= 128 {
		return
	}
	if c.hasCourierLeaf(bin) {
		return
	}
	for _, sub := range []parse.Expr{bin.Left, bin.Right} {
		if s, ok := IntIntervalOf(c.cr, sub); ok && s.Runtime && s.Bits() > 128 {
			return // reported at the inner sub-expression
		}
	}
	c.errorf(bin.Span, "E_INTEGER_CEILING",
		"integer expression needs more than 128 bits in the worst case, computed from its operands' declared ranges (R-02-INT_RANGE-5); bind an intermediate to a named range type to re-establish a bound")
}

// ruleIntegerCeilingUnary applies R-02-INT_RANGE-5 to a negation: `-a` of
// the signed 128-bit range needs 129 bits (2 ** 127), of the unsigned
// 128-bit range more still (FX14).
func (c *checker) ruleIntegerCeilingUnary(u *parse.UnaryExpr) {
	if u.Op != scan.MINUS {
		return
	}
	iv, ok := IntIntervalOf(c.cr, u)
	if !ok || !iv.Runtime || iv.Bits() <= 128 {
		return
	}
	if s, ok := IntIntervalOf(c.cr, u.X); ok && s.Runtime && s.Bits() > 128 {
		return // reported at the inner sub-expression
	}
	if c.hasCourierLeaf(u) {
		return
	}
	c.errorf(u.Span, "E_INTEGER_CEILING",
		"integer expression needs more than 128 bits in the worst case, computed from its operands' declared ranges (R-02-INT_RANGE-5); bind an intermediate to a named range type to re-establish a bound")
}

// powIntervalExact is the exact worst case of a ** n over a in [a.Lo, a.Hi]
// and n in [b.Lo, b.Hi] (b.Lo >= 0) when the magnitudes stay within the
// tracked cap (R-02-INT_RANGE-6: "computed from the declared ranges"): for a
// fixed n, x ** n takes its extremes at the ends of a's range or at 0, and
// over n at the two smallest and the two largest exponents (one of each
// parity). FX14: the bound |a| ** n on both sides made `a ** 1` of the
// signed 128-bit range need 129 bits.
func powIntervalExact(a, b IntInterval) (*big.Int, *big.Int, bool) {
	if !b.Hi.IsInt64() || b.Lo.Sign() < 0 {
		return nil, nil, false
	}
	nlo, nhi := b.Lo.Int64(), b.Hi.Int64()
	bits := int64(a.Lo.BitLen())
	if hb := int64(a.Hi.BitLen()); hb > bits {
		bits = hb
	}
	if bits*nhi > intervalCapBits {
		return nil, nil, false
	}
	var cands []*big.Int
	for _, n := range []int64{nlo, nlo + 1, nhi - 1, nhi} {
		if n < nlo || n > nhi {
			continue
		}
		e := big.NewInt(n)
		cands = append(cands, new(big.Int).Exp(a.Lo, e, nil), new(big.Int).Exp(a.Hi, e, nil))
	}
	if a.Lo.Sign() <= 0 && a.Hi.Sign() >= 0 && nhi >= 1 {
		cands = append(cands, big.NewInt(0))
	}
	lo, hi := cands[0], cands[0]
	for _, c := range cands[1:] {
		if c.Cmp(lo) < 0 {
			lo = c
		}
		if c.Cmp(hi) > 0 {
			hi = c
		}
	}
	return new(big.Int).Set(lo), new(big.Int).Set(hi), true
}

// hasCourierLeaf reports whether e's arithmetic reaches a value typed by
// the `Integral` courier (an `Integral` parameter, a generic result bound
// to it): that value has no declared bounds (R-02-COUNT-16) — the 128-bit
// storage the analysis reads for it is no declared range — so the ceiling,
// computed from declared ranges, does not judge the expression; its
// arithmetic is carried at 128 bits and checked where it is bound.
func (c *checker) hasCourierLeaf(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.BinaryExpr:
		return c.hasCourierLeaf(x.Left) || c.hasCourierLeaf(x.Right)
	case *parse.UnaryExpr:
		return c.hasCourierLeaf(x.X)
	}
	return IsIntegralCourier(c.cr.TypeOf[e])
}
