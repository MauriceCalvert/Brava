package prove

import "testing"

// Task S4h: proof rules added while emptying verification/prove_pending.txt.

// TestHalvedPower (#996): 2 ** (w - 1) of an atom w is the atom w.#pow2m1, and
// a condition that evaluated it gives 2 ** w = 2 * 2 ** (w - 1) (powRels), so
// a sign extension `raw - 2 ** w` under `raw >= 2 ** (w - 1)` stays within
// -(2 ** (w - 1)) and its ensure proves (Lean S4hEx.halfProg). A condition one
// below the half leaves the ensure unproven.
func TestHalvedPower(t *testing.T) {
	w := rangeTy("W", 1, 32)
	u := rangeTy("U", 0, 4294967295)
	sf := rangeTy("S", -2147483648, 2147483647)
	pw := func(e *Expr) *Expr { return pr("ipow", lit(2), e) }
	half := pw(pr("sub", v("w"), lit(1)))
	mk := func(slack int64) *Program {
		limit := half
		if slack != 0 {
			limit = pr("sub", half, lit(slack))
		}
		f := &Fn{Name: "signed", Params: []Param{{Name: "raw", Ty: u}, {Name: "w", Ty: w}}, Result: sf,
			Require: []*Expr{pr("lt", v("raw"), pw(v("w")))},
			Ensure:  []*Expr{pr("not", pr("lt", v("result"), pr("neg", half)))},
			Body: block(
				cond(pr("not", pr("lt", v("raw"), limit)), block(ret(pr("sub", v("raw"), pw(v("w"))))), nil),
				ret(v("raw")))}
		return &Program{Fns: []*Fn{f}}
	}
	wantProven(t, mk(0))
	wantUnproven(t, mk(1), "")
}
