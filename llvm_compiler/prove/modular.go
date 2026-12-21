package prove

import "math/big"

// Modular scales (docs/spec/design/modular_scales_design.md §7.15, finding
// #2635 item 3).
//
// `+` on a point of a circle is not monotone: `d > 0` does not make `p + d`
// larger than p, and the range of the sum is not the sum of the ranges. The
// core translation (core/modular.go) therefore hides the plain sum of a
// circle's arithmetic inside a `modreduce` opaque term, whose one argument is
// the exact value (an integer or `delta` quantity in the units of the type)
// and whose type is the circle's residues. The relational layer reads no
// linear form through it.
//
// The reduction is read as follows (bounded analysis, not omniscient):
//
//   - the argument's interval inside the residues: the reduction is the
//     identity, and the value is known by the interval of the sum (this
//     proves `m: Morning = h + 1 * Hour` from h in 6..10);
//   - the argument's interval inside one period of the cut (every value
//     shifted by the same number of periods): the interval shifted;
//   - otherwise the residues of the type, whole.
//
// What the analysis does not know: the relation between the reduced value and
// its operands (`p + d` against `p`), beyond what core/modular.go's defining
// facts rewrite before the proof. The run-time outcome is the reduction: the
// result is always a residue, so a binding to the circle's own type can never
// fail, and a binding to a narrower arc is proven or reported as E_UNPROVEN.
// The Lean reference reads these terms as typed opaques (the residues of the
// type, whole): the Go reading is the same or narrower, and nothing the Lean
// core proves is lost.
const (
	modReduceWhy  = "modreduce"
	modAheadWhy   = "modahead"
	modNearestWhy = "modnearest"
	modWithinWhy  = "modwithin"
)

// isModularWhy: the opaque is an operation on a circle.
func isModularWhy(w string) bool {
	return w == modReduceWhy || w == modAheadWhy || w == modNearestWhy || w == modWithinWhy
}

// reduceItv is the interval of the reduction of a value in a into the
// residues lo..hi.
func reduceItv(a Itv, lo, hi *big.Int) Itv {
	res := rng(lo, hi)
	if a.Lo == nil || a.Hi == nil {
		return res
	}
	if a.subset(res) {
		return a
	}
	n := new(big.Int).Sub(hi, lo)
	n.Add(n, bi(1))
	// the period each end lies in: floor((x - lo) / n)
	kl := floorDivBig(new(big.Int).Sub(a.Lo, lo), n)
	kh := floorDivBig(new(big.Int).Sub(a.Hi, lo), n)
	if kl.Cmp(kh) != 0 {
		return res
	}
	shift := new(big.Int).Mul(kl, n)
	return Itv{new(big.Int).Sub(a.Lo, shift), new(big.Int).Sub(a.Hi, shift)}
}

func floorDivBig(a, n *big.Int) *big.Int {
	q, m := new(big.Int).DivMod(a, n, new(big.Int)) // Euclidean: m >= 0 for n > 0
	_ = m
	return q
}

// modReduceA: the value of a `modreduce` term.
func modReduceA(fc *pcx, st AState, e *Expr) (*AVal, *Unproven) {
	vs, err := aargs(fc, st, e.Args)
	if err != nil {
		return nil, err
	}
	if e.Ty == nil || (e.Ty.K != TRange && e.Ty.K != TDecimal) || e.Scale != 1 || len(vs) != 1 ||
		e.Ty.Lo == nil || e.Ty.Hi == nil {
		return topOf(e.Ty), nil
	}
	switch vs[0].K {
	case ANum:
		return anum(reduceItv(vs[0].I, e.Ty.Lo, e.Ty.Hi)), nil
	case AOfTy:
		if vs[0].Ty != nil && (vs[0].Ty.K == TRange || vs[0].Ty.K == TDecimal) && vs[0].Ty.Lo != nil && vs[0].Ty.Hi != nil {
			return anum(reduceItv(rng(vs[0].Ty.Lo, vs[0].Ty.Hi), e.Ty.Lo, e.Ty.Hi)), nil
		}
	}
	return topOf(e.Ty), nil
}
