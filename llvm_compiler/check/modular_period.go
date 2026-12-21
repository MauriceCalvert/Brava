package check

import "math/big"

// PeriodSteps is the period of the modular scale sc as a whole number of
// steps of 10^-places of the scale's unit (the grid of an integer type, at
// places 0, or of a `delta 10^-places` type), and ok false where the period
// is not that many steps (an irrational period, or one off the grid). The
// proof layer reduces a constant point into the residues with it
// (#2635 item 3).
func PeriodSteps(sc *Scale, places int) (*big.Int, bool) {
	if !sc.Modular() {
		return nil, false
	}
	q, ok := periodIn(sc).Rat()
	if !ok {
		return nil, false
	}
	steps := new(big.Rat).Mul(q, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(places)), nil)))
	if !steps.IsInt() || steps.Sign() <= 0 {
		return nil, false
	}
	return new(big.Int).Set(steps.Num()), true
}

// modularReduces: the operation reduces its value into the residues of a
// circle (R-02-MOD-3, R-02-MOD-6), so the plain value the erased program
// holds says nothing of the value bound.
func modularReduces(k ModularOpKind) bool {
	return k == ModReduce || k == ModAdd || k == ModSub || k == ModConvert
}
