package check

import (
	"math/big"
	"strconv"

	"bravac/parse"
)

// roundWideResult types `round(x, mode)` of a delta whose whole part can
// pass the signed 64-bit word (finding #1760, R-02-INT_RANGE-3): the
// Integral it returns is evaluated at the width its worst case needs, here
// the wide range [floor(lo), ceil(hi)] of the delta's declared bounds, so
// the exact rounded value is kept at 128 bits and the arithmetic around
// it is evaluated at that width (the way Math.quotient of a wide operand
// is). nil when the call is not that form or the whole part fits the word.
func (c *checker) roundWideResult(call *parse.CallExpr) *TypeInfo {
	if len(call.Args) != 2 || !c.isMathRound(call) || roundToArg(call) != nil {
		return nil
	}
	val := call.Args[0].Value
	for _, a := range call.Args {
		if a.Name.Name == "x" {
			val = a.Value
		}
	}
	src := c.cr.TypeOf[val]
	if src == nil || src.Kind != TkDecimal {
		return nil
	}
	lo, hi, ok := deltaWholeBounds(src)
	if !ok {
		return nil
	}
	word := new(big.Int).Lsh(big.NewInt(1), 63)
	if lo.Cmp(new(big.Int).Neg(word)) >= 0 && hi.Cmp(new(big.Int).Sub(word, big.NewInt(1))) <= 0 {
		return nil
	}
	return &TypeInfo{Kind: TkIntegral, HwBits: 128, HwSigned: true, WideLow: lo, WideHigh: hi}
}

// deltaWholeBounds is [floor(lo), ceil(hi)] of a delta type's declared
// bounds, exactly (the decimal text of the bound, as the lowerer scales
// it); a delta with no resolved bounds spans its whole i128 storage.
func deltaWholeBounds(ti *TypeInfo) (lo, hi *big.Int, ok bool) {
	pow := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(ti.DecScale)), nil)
	if !ti.HasRealBounds {
		min := new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 127))
		max := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1))
		return floorDiv(min, pow), ceilDiv(max, pow), true
	}
	rat := func(f float64) *big.Rat {
		r, ok := new(big.Rat).SetString(strconv.FormatFloat(f, 'f', -1, 64))
		if !ok {
			return nil
		}
		return r
	}
	rl, rh := rat(ti.RealLow), rat(ti.RealHigh)
	if rl == nil || rh == nil {
		return nil, nil, false
	}
	return floorDiv(rl.Num(), rl.Denom()), ceilDiv(rh.Num(), rh.Denom()), true
}
