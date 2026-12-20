package parse

import "testing"

// Finding #462: function-type effects (R-11-FNTYPE-1) and `type`
// parameters (R-11-TYPEPARAM-1) parse onto the AST.
func TestFuncTypeEffectsAndTypeParams(t *testing.T) {
	src := `function run(a: function(Event) return Action impure panics Oops | Other, b: function() panics any, c: function() return T, to: type U: Numeric) return U require none ensure none is
    return a
end run
`
	f := mustParse(t, src)
	fd, ok := f.Decls[0].(*FunctionDecl)
	if !ok || len(fd.Params) != 4 {
		t.Fatalf("expected one function with four parameters, got %#v", f.Decls)
	}
	a := fd.Params[0].Typ.(*FuncType)
	if !a.Impure || a.Panics == nil || len(a.Panics.Types) != 2 {
		t.Errorf("a: want impure panics Oops | Other, got impure=%v panics=%+v", a.Impure, a.Panics)
	}
	b := fd.Params[1].Typ.(*FuncType)
	if b.Impure || b.Panics == nil || !b.Panics.Any {
		t.Errorf("b: want pure panics any, got impure=%v panics=%+v", b.Impure, b.Panics)
	}
	c := fd.Params[2].Typ.(*FuncType)
	if c.Impure || c.Panics != nil {
		t.Errorf("c: want no effects, got impure=%v panics=%+v", c.Impure, c.Panics)
	}
	to := fd.Params[3]
	if to.Typ != nil || to.TypeParam == nil || to.TypeParamName() != "U" || to.TypeParam.Constraint == nil {
		t.Errorf("to: want `type U: Numeric`, got %+v", to)
	}
	if fd.Panics != nil {
		t.Errorf("the declaration itself has no panics clause, got %+v", fd.Panics)
	}
}
