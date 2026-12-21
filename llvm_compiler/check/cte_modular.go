package check

import (
	"math"
	"math/big"

	"bravac/parse"
	"bravac/scan"
)

// Modular scales in the compile-time evaluator (#2635, finding #2880,
// R-02-MOD-3, R-12-CONST-8).
//
// The evaluator reads the erased program, in which `n * S` is `n` and
// `p + d` a plain sum; the checker records each operation that wraps in
// CheckResult.ModularOps (unit_modular.go) and the prover and the lowerer
// reduce there. The evaluator reduces there too: a constant, or a
// function run at compile time, holds the residue the program means, as the
// same expressions in a function body do at run time. Reducing at the
// node (and not only where a value is bound to a type) matters where the
// reading is taken out of the circle: `(LATE + 3 * Hour) / ClockHour` is 2,
// not 26.
//
// The reductions are those of the lowerer (lower/modular.go): an integer or
// a `delta` count of steps is reduced by the Euclidean remainder of the
// period in steps, and a `centred` circle moves a residue past +P/2 down by
// P; a `digits` value takes the one sequence of design section 7.8, the
// exact remainder, a conditional add of P (a result that rounds up to P is
// the cut), and for `centred` the compare and subtract. Each step is
// rounded to binary32 where the type is.
//
// `ahead`, `nearest` and `within` in a constant are not evaluated here:
// the call does not resolve to a declaration and the constant is refused
// (E_CTE_UNSUPPORTED, never a wrong value).

// cteModular reduces the value v of the node x into the residues of its
// circle where the checker recorded a reduction there.
func (e *cteEnv) cteModular(x parse.Expr, v cteValue) (cteValue, *cteError) {
	op := e.cr.ModularOps[x]
	if op == nil || op.Enum != nil || !modularReduces(op.Kind) {
		return v, nil
	}
	if op.Scale == nil {
		return v, cteErr(cteUnsupported, "cte: a reduction on the circle of a type parameter")
	}
	return cteReduceOnCircle(op.Scale, IsSingle(e.cr.TypeOf[x]), v)
}

// cteModularSlot reduces the value v stored into a slot of type ti by `x
// += d` or `x -= d` (R-02-MOD-3: `x = x + d`, reduced).
func cteModularSlot(ti *TypeInfo, op scan.TokenKind, v cteValue) (cteValue, *cteError) {
	if op != scan.PLUS && op != scan.MINUS {
		return v, nil
	}
	sc := ModularScaleOf(unwrapRef(ti))
	if sc == nil {
		return v, nil
	}
	return cteReduceOnCircle(sc, IsSingle(unwrapRef(ti)), v)
}

// cteReduceOnCircle is v reduced into the residues of the circle sc.
func cteReduceOnCircle(sc *Scale, single bool, v cteValue) (cteValue, *cteError) {
	switch v.kind {
	case cvInt:
		n, ok := PeriodSteps(sc, 0)
		if !ok {
			return v, cteErr(cteUnsupported, "cte: the period of %s is not a whole number of steps", sc.Text())
		}
		return cteBigInt(cteResidueSteps(v.bigVal(), n, sc.Centred)), nil
	case cvDec:
		n, ok := PeriodSteps(sc, v.dscale)
		if !ok {
			return v, cteErr(cteUnsupported, "cte: the period of %s is not a whole number of steps", sc.Text())
		}
		return cteDec(cteResidueSteps(v.dec, n, sc.Centred), v.dscale), nil
	case cvReal:
		return cteReal(cteResidueReal(v.f, ModularPeriodReal(sc, single), sc.Centred, single)), nil
	}
	return v, cteErr(cteUnsupported, "cte: a reduction of a value that is no number")
}

// cteResidueSteps is x reduced into [0, n), or into (-n/2, n/2] where
// centred (residueSteps).
func cteResidueSteps(x, n *big.Int, centred bool) *big.Int {
	r := new(big.Int).Mod(x, n)
	if centred && r.Cmp(new(big.Int).Rsh(n, 1)) > 0 {
		r.Sub(r, n)
	}
	return r
}

// cteResidueReal is the IEEE sum s reduced into the residues of a circle
// of period p, in the sequence of lower.mreduceReal.
func cteResidueReal(s, p float64, centred, single bool) float64 {
	round := func(f float64) float64 {
		if single {
			return float64(float32(f))
		}
		return f
	}
	if math.IsNaN(s) || math.IsInf(s, 0) {
		return s
	}
	r := math.Mod(s, p) // exact, with the sign of s
	if r < 0 {
		r = round(r + p)
	}
	if r >= p {
		r = 0 // a sum that rounds up to P is the cut
	}
	if centred && r > p/2 {
		r = round(r - p)
	}
	return r
}
