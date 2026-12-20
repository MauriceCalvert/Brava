package prove

import "testing"

// Task S4i: proof rules added for the computed shifts of the Math kernels
// (finding #991).

// TestMaskedShift (#991): a product atom renames factor by factor through a
// call (renAtom), and the facts over a factor are multiplied by the other
// where it is at least 0 (mulScale), so the masked shift
// shl(band(x, sr(ones, n)), n) proves from sr's `result * 2 ** n <= a` and
// band's `result <= m` (Lean S4iEx.maskProg). Masking with all ones instead
// leaves the shift's require unproven.
func TestMaskedShift(t *testing.T) {
	w := rangeTy("W", 0, 4294967295)
	sh := rangeTy("Sh", 0, 31)
	pw := func(e *Expr) *Expr { return pr("ipow", lit(2), e) }
	sr := &Fn{Name: "sr", Params: []Param{{Name: "a", Ty: w}, {Name: "n", Ty: intTy()}}, Result: w,
		Ensure: []*Expr{pr("le", pr("mul", v("result"), pw(v("n"))), v("a"))}, External: true}
	band := &Fn{Name: "band", Params: []Param{{Name: "a", Ty: w}, {Name: "b", Ty: w}}, Result: w,
		Ensure: []*Expr{pr("le", v("result"), v("b"))}, External: true}
	shl := &Fn{Name: "shl", Params: []Param{{Name: "a", Ty: w}, {Name: "n", Ty: intTy()}}, Result: w,
		Require: []*Expr{pr("le", pr("mul", v("a"), pw(v("n"))), lit(4294967295))}, External: true}
	mk := func(masked bool) *Program {
		m := v("mask")
		if !masked {
			m = v("ones")
		}
		f := &Fn{Name: "low", Params: []Param{{Name: "x", Ty: w}, {Name: "n", Ty: sh}}, Result: w,
			Body: block(
				decl("ones", w, lit(4294967295)),
				decl("mask", w, call("sr", v("ones"), v("n"))),
				decl("part", w, call("band", v("x"), m)),
				ret(call("shl", v("part"), v("n"))))}
		return &Program{Fns: []*Fn{sr, band, shl, f}}
	}
	wantProven(t, mk(true))
	wantUnproven(t, mk(false), "require")
}
