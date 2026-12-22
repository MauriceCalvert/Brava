package prove

import "testing"

// TestDisjunctiveEnsuresBothReachCaller (#2260): a callee's ensure clauses
// hold together, in either order: `a < 0 or 0 <= result <= a` and
// `b < 0 or 0 <= result <= b` with b = 255 bound the result to 0..255 whichever
// clause comes first.
func TestDisjunctiveEnsuresBothReachCaller(t *testing.T) {
	byteTy := rangeTy("Byte", 0, 255)
	clause := func(x string) *Expr {
		return pr("or", pr("lt", v(x), lit(0)),
			pr("and", pr("le", lit(0), v("result")), pr("le", v("result"), v(x))))
	}
	for _, order := range [][]string{{"a", "b"}, {"b", "a"}} {
		probe := &Fn{Name: "and_probe", External: true,
			Params:  []Param{{Name: "a", Ty: intTy()}, {Name: "b", Ty: intTy()}},
			Result:  intTy(),
			Ensure:  []*Expr{clause(order[0]), clause(order[1])}}
		caller := &Fn{Name: "caller", Params: []Param{{Name: "x", Ty: intTy()}}, Result: byteTy,
			Body: block(
				decl("masked", intTy(), call("and_probe", v("x"), lit(255))),
				ret(v("masked")))}
		t.Run(order[0]+"_first", func(t *testing.T) {
			wantProven(t, &Program{Fns: []*Fn{probe, caller}})
		})
	}
}
