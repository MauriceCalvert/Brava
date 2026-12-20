package prove

import "testing"

// Task S4e: proof rules added while emptying verification/prove_pending.txt.
// Each rule proves its case, and a variant past its reach is still rejected.

// TestQuotientFacts (#909): x = quotient(y, c) by a positive literal gives
// c·x <= y <= c·x + c - 1, and a sum of facts whose coefficients share the
// first one's magnitude is tightened (8·q - 8·n + 1 <= 0 gives q - n + 1 <= 0),
// so data[quotient(offset, 8) + 1] is proven under offset < count(data) * 8.
func TestQuotientFacts(t *testing.T) {
	off := rangeTy("Offset", 0, 34359738368)
	byteTy := rangeTy("Byte", 0, 255)
	mk := func(req *Expr) *Program {
		f := &Fn{Name: "bit_at", Params: []Param{{Name: "data", Ty: listTy(byteTy)}, {Name: "offset", Ty: off}},
			Result:  byteTy,
			Require: []*Expr{req},
			Body: block(decl("q", off, pr("quot", v("offset"), lit(8))),
				ret(pr("index", v("data"), pr("add", v("q"), lit(1)))))}
		return &Program{Fns: []*Fn{f}}
	}
	wantProven(t, mk(pr("lt", v("offset"), pr("mul", pr("count", v("data")), lit(8)))))
	// a bound one bit past the end leaves the last byte's index unproven
	wantUnproven(t, mk(pr("le", v("offset"), pr("mul", pr("count", v("data")), lit(8)))), "IndexOutOfRange")
}

// TestTightenFacts (#909): 2·i <= 2·n - 1 gives i <= n - 1 on integers.
func TestTightenFacts(t *testing.T) {
	f := &Fn{Name: "f", Params: []Param{{Name: "xs", Ty: listTy(small)}, {Name: "i", Ty: small}},
		Result:  small,
		Require: []*Expr{pr("lt", pr("mul", lit(2), v("i")), pr("mul", lit(2), pr("count", v("xs"))))},
		Body:    block(ret(pr("index", v("xs"), pr("add", v("i"), lit(1)))))}
	wantProven(t, &Program{Fns: []*Fn{f}})
	f2 := *f
	f2.Require = []*Expr{pr("le", pr("mul", lit(2), v("i")), pr("mul", lit(2), pr("count", v("xs"))))}
	wantUnproven(t, &Program{Fns: []*Fn{&f2}}, "IndexOutOfRange")
}
