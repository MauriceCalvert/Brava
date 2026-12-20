package prove

import "testing"

func TestReturnInvariantChecksUseOnlyDirectUnchangedFields(t *testing.T) {
	boolType := &Ty{K: TBoolean}
	countType := rangeTy("Count", 0, 10)
	recordType := &Ty{K: TRecord, Name: "State", Fields: []NamedTy{
		{Name: "armed", Ty: boolType},
		{Name: "locked", Ty: boolType},
		{Name: "count", Ty: countType},
	}}
	field := func(root, name string) *Expr { return &Expr{K: EField, E: v(root), X: name} }
	wrapper := &Fn{
		Name: "group_invariant_of_state", Params: []Param{{Name: "s", Ty: recordType}}, Result: boolType,
		Body: block(ret(call("invariant_of_state", field("s", "armed"), field("s", "locked"), field("s", "count")))),
	}
	inside := &Fn{
		Name:   "invariant_of_state",
		Params: []Param{{Name: "armed", Ty: boolType}, {Name: "locked", Ty: boolType}, {Name: "count", Ty: countType}},
		Result: boolType,
		Body:   block(ret(pr("and", pr("or", pr("not", v("armed")), v("locked")), pr("le", v("count"), lit(3))))),
	}
	returned := &Expr{K: ERecord, X: "State", Fields: []NamedExpr{
		{Name: "armed", E: field("s", "armed")},
		{Name: "locked", E: field("s", "locked")},
		{Name: "count", E: lit(2)},
	}}
	fn := &Fn{
		Name: "update", Params: []Param{{Name: "s", Ty: recordType}}, Result: recordType,
		Require: []*Expr{call(wrapper.Name, v("s"))},
		Ensure:  []*Expr{call(wrapper.Name, v("result")), pr("le", lit(1), field("result", "count"))},
		Body:    block(ret(returned)),
	}
	fc := &pcx{prog: &Program{Fns: []*Fn{wrapper, inside, fn}}, fn: fn}
	checks, ok := fc.returnInvariantChecks(recordType, returned)
	if !ok || len(checks) != 2 || checks[0].Args[0].K != EField ||
		checks[0].Args[0].X != "count" || checks[0].Args[0].E.X != "result" || checks[1] != fn.Ensure[1] {
		t.Fatalf("want the changed count clause followed by the explicit ensure, got %v", checks)
	}

	returned.Fields[1].E = blit(false)
	if _, ok := fc.returnInvariantChecks(recordType, returned); ok {
		t.Fatal("a change to the Boolean clause must keep the original proof")
	}
	returned.Fields[1].E = field("s", "locked")
	fn.Params[0].Mutable = true
	if _, ok := fc.returnInvariantChecks(recordType, returned); ok {
		t.Fatal("a mutable source must keep the original proof")
	}
	fn.Params[0].Mutable = false
	fn.Body = block(&Stmt{K: SLoanCall, Args: []Arg{{Loan: true, X: "s"}}}, ret(returned))
	if _, ok := fc.returnInvariantChecks(recordType, returned); ok {
		t.Fatal("a loaned source must keep the original proof")
	}
}
