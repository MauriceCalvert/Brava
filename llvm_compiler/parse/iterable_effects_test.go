package parse

import "testing"

// R-06-ITER-EFFECT-1 (finding #1294): `Iterable(T)` and `Iterator(T)` state
// their effects as a function type does, on the same line as the type.
func TestIterableTypeEffects(t *testing.T) {
	src := `function run(a: Iterable(Byte) impure panics IoFailure | Other, b: Iterator(Byte) panics any, c: Iterable(Byte), d: List(Byte)) return Iterable(Byte) impure
    require none
    ensure none is
    return a
end run
`
	f := mustParse(t, src)
	fd, ok := f.Decls[0].(*FunctionDecl)
	if !ok || len(fd.Params) != 4 {
		t.Fatalf("expected one function with four parameters, got %#v", f.Decls)
	}
	a := fd.Params[0].Typ.(*ParamType)
	if !a.Impure || a.Panics == nil || len(a.Panics.Types) != 2 {
		t.Errorf("a: want impure panics IoFailure | Other, got impure=%v panics=%+v", a.Impure, a.Panics)
	}
	b := fd.Params[1].Typ.(*ParamType)
	if b.Impure || b.Panics == nil || !b.Panics.Any {
		t.Errorf("b: want pure panics any, got impure=%v panics=%+v", b.Impure, b.Panics)
	}
	c := fd.Params[2].Typ.(*ParamType)
	if c.Impure || c.Panics != nil {
		t.Errorf("c: want no effects, got impure=%v panics=%+v", c.Impure, c.Panics)
	}
	ret := fd.Returns[0].(*ParamType)
	if !ret.Impure || ret.Panics != nil {
		t.Errorf("return: want impure, got impure=%v panics=%+v", ret.Impure, ret.Panics)
	}
	if fd.Panics != nil {
		t.Errorf("the declaration itself has no panics clause, got %+v", fd.Panics)
	}
}
