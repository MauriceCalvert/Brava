package check

import (
	"math"
	"math/big"
)

// realPowPrec is the working precision, in bits, of a fractional real
// power: far past the 2^-140 the run-time power guarantees
// (R-00-REALPOW-1), so the single rounding to binary64 below picks the
// value the run-time power rounds to.
const realPowPrec = 320

// realFracPow is base ** exp for a positive finite base and a fractional
// exponent, rounded once to binary64 from a value within 2^-300 of the
// exact power: exp(exp * ln(base)) evaluated in realPowPrec-bit arithmetic.
// ok is false when the result leaves the finite non-zero binary64 range.
func realFracPow(base, exp float64) (float64, bool) {
	if !(base > 0) || math.IsInf(base, 0) || math.IsNaN(exp) || math.IsInf(exp, 0) {
		return 0, false
	}
	x := new(big.Float).SetPrec(realPowPrec).SetFloat64(base)
	y := new(big.Float).SetPrec(realPowPrec).SetFloat64(exp)
	t := new(big.Float).SetPrec(realPowPrec).Mul(y, bigLn(x))
	if tf, _ := t.Float64(); math.Abs(tf) > 800 {
		return 0, false // outside the binary64 range
	}
	r := bigExp(t)
	f, _ := r.Float64()
	if math.IsInf(f, 0) || f == 0 {
		return 0, false
	}
	return f, true
}

func bigConst(v int64) *big.Float { return new(big.Float).SetPrec(realPowPrec).SetInt64(v) }

// bigAtanhSeries is atanh(z) = z + z^3/3 + z^5/5 + ... for |z| <= 1/3.
func bigAtanhSeries(z *big.Float) *big.Float {
	sum := new(big.Float).SetPrec(realPowPrec).Set(z)
	z2 := new(big.Float).SetPrec(realPowPrec).Mul(z, z)
	term := new(big.Float).SetPrec(realPowPrec).Set(z)
	stop := new(big.Float).SetPrec(realPowPrec).SetMantExp(bigConst(1), -realPowPrec-8)
	for k := int64(3); k < 4000; k += 2 {
		term.Mul(term, z2)
		part := new(big.Float).SetPrec(realPowPrec).Quo(term, bigConst(k))
		sum.Add(sum, part)
		if new(big.Float).Abs(part).Cmp(stop) < 0 {
			break
		}
	}
	return sum
}

// bigLn is the natural logarithm of a positive x: x = m * 2^e with m in
// [1/2, 1), ln x = e ln 2 + 2 atanh((m-1)/(m+1)).
func bigLn(x *big.Float) *big.Float {
	m := new(big.Float).SetPrec(realPowPrec)
	e := x.MantExp(m)
	one := bigConst(1)
	num := new(big.Float).SetPrec(realPowPrec).Sub(m, one)
	den := new(big.Float).SetPrec(realPowPrec).Add(m, one)
	z := new(big.Float).SetPrec(realPowPrec).Quo(num, den)
	lnm := bigAtanhSeries(z)
	lnm.Mul(lnm, bigConst(2))
	ln2 := bigLn2()
	ln2.Mul(ln2, bigConst(int64(e)))
	return lnm.Add(lnm, ln2)
}

// bigLn2 is ln 2 = 2 atanh(1/3).
func bigLn2() *big.Float {
	z := new(big.Float).SetPrec(realPowPrec).Quo(bigConst(1), bigConst(3))
	r := bigAtanhSeries(z)
	return r.Mul(r, bigConst(2))
}

// bigExp is e ** t: t = k ln 2 + r with |r| <= ln 2 / 2, exp(r) by its
// Taylor series, scaled by 2^k.
func bigExp(t *big.Float) *big.Float {
	ln2 := bigLn2()
	q := new(big.Float).SetPrec(realPowPrec).Quo(t, ln2)
	kf, _ := q.Float64()
	k := int(math.Round(kf))
	r := new(big.Float).SetPrec(realPowPrec).Sub(t, new(big.Float).SetPrec(realPowPrec).Mul(ln2, bigConst(int64(k))))
	sum := bigConst(1)
	term := bigConst(1)
	stop := new(big.Float).SetPrec(realPowPrec).SetMantExp(bigConst(1), -realPowPrec-8)
	for n := int64(1); n < 4000; n++ {
		term.Mul(term, r)
		term.Quo(term, bigConst(n))
		sum.Add(sum, term)
		if new(big.Float).Abs(term).Cmp(stop) < 0 {
			break
		}
	}
	return sum.SetMantExp(sum, k)
}
