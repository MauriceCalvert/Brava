package prove

import "testing"

// Task S4g: proof rules added while emptying verification/prove_pending.txt.

// TestEnumRelational (#995): a returned record's field equals the parameter it
// was built from (retFactsRec, eqSplit on ordinals), a disjunctive ensure is
// proven operand by operand (provenF), and at a call with literal arguments
// the ensure narrows the result's fields to the literals (refineBoolEq on a
// field, ordLess), so the caller's require on them holds (Lean S4gEx.pairProg).
func TestEnumRelational(t *testing.T) {
	cur := &Ty{K: TEnum, Name: "Cur", Lits: []string{"A", "B", "C"}}
	pair := &Ty{K: TRecord, Name: "Pair", Fields: []NamedTy{{"base", cur}, {"quote", cur}}}
	elit := func(o int) *Expr { return &Expr{K: EVal, V: &Val{K: VLit, Enum: "Cur", Ord: o}} }
	fld := func(e *Expr, f string) *Expr { return &Expr{K: EField, E: e, X: f} }
	rec := func(b, q string) *Expr {
		return &Expr{K: ERecord, Name: "Pair", Fields: []NamedExpr{{"base", v(b)}, {"quote", v(q)}}}
	}
	ens := pr("or",
		pr("and", pr("lt", v("s"), v("t")),
			pr("and", pr("eq", fld(v("result"), "base"), v("s")), pr("eq", fld(v("result"), "quote"), v("t")))),
		pr("and", pr("not", pr("lt", v("s"), v("t"))),
			pr("and", pr("eq", fld(v("result"), "base"), v("t")), pr("eq", fld(v("result"), "quote"), v("s")))))
	mk := func(swap bool) *Program {
		last := rec("t", "s")
		if swap {
			last = rec("s", "t")
		}
		pf := &Fn{Name: "pair", Params: []Param{{Name: "s", Ty: cur}, {Name: "t", Ty: cur}}, Result: pair,
			Ensure: []*Expr{ens},
			Body:   block(cond(pr("lt", v("s"), v("t")), block(ret(rec("s", "t"))), nil), ret(last))}
		uf := &Fn{Name: "use", Params: []Param{{Name: "p", Ty: pair}}, Result: cur,
			Require: []*Expr{pr("eq", fld(v("p"), "base"), elit(0))},
			Body:    block(ret(fld(v("p"), "quote")))}
		m := &Fn{Name: "main", Result: cur,
			Body: block(decl("x", pair, call("pair", elit(2), elit(0))), ret(call("use", v("x"))))}
		return &Program{Fns: []*Fn{pf, uf, m}}
	}
	wantProven(t, mk(false))
	wantUnproven(t, mk(true), "AssertError")
}

// TestPowerAtoms (#996): 2 ** w with a run-time w is the atom w.#pow2, so a
// path condition `v < 2 ** w` proves `ensure result < 2 ** w`, and the
// ensure renames through the argument at a call.
func TestPowerAtoms(t *testing.T) {
	w := rangeTy("W", 1, 32)
	u := rangeTy("U", 0, 4294967295)
	pw := func(e *Expr) *Expr { return pr("ipow", lit(2), e) }
	mk := func(guard bool) *Program {
		body := block(ret(v("x")))
		if guard {
			body = block(cond(pr("le", pw(v("w")), v("x")), block(&Stmt{K: SPanic, E: lit(0)}), nil), ret(v("x")))
		}
		f := &Fn{Name: "below", Params: []Param{{Name: "x", Ty: u}, {Name: "w", Ty: w}}, Result: u,
			Ensure: []*Expr{pr("lt", v("result"), pw(v("w")))}, Body: body}
		return &Program{Fns: []*Fn{f}}
	}
	wantProven(t, mk(true))
	wantUnproven(t, mk(false), "AssertError")
}

// TestNarrowThroughProduct (#996): `count(xs) * 8 >= 60` narrows count(xs)
// to at least 8 (narrowTo through a product by a positive literal).
func TestNarrowThroughProduct(t *testing.T) {
	small := rangeTy("S", 0, 100)
	f := &Fn{Name: "f", Params: []Param{{Name: "xs", Ty: listTy(small)}}, Result: small,
		Require: []*Expr{pr("le", lit(60), pr("mul", pr("count", v("xs")), lit(8)))},
		Body:    block(ret(pr("index", v("xs"), lit(8))))}
	wantProven(t, &Program{Fns: []*Fn{f}})
	g := *f
	g.Body = block(ret(pr("index", v("xs"), lit(9))))
	wantUnproven(t, &Program{Fns: []*Fn{&g}}, "IndexOutOfRange")
}
