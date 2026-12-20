package pkg

import (
	"testing"

	"bravac/parse"
)

// R-06-ITER-EFFECT-1 (finding #1294): an interface records the effects an
// Iterable/Iterator type states, so a consumer compiled from the .bravai
// reads them back.
func TestRenderTypeExprIterableEffects(t *testing.T) {
	f, _ := parseStr(t, `function run(a: Iterable(Byte) impure panics IoFailure | Other, b: Iterator(Byte), c: Iterable(Byte) panics any) return Iterable(Byte) impure require none ensure none is
    return a
end run
`)
	fd := f.Decls[0].(*parse.FunctionDecl)
	want := []string{"Iterable(Byte) impure panics IoFailure | Other", "Iterator(Byte)", "Iterable(Byte) panics any"}
	for i, w := range want {
		if got := renderTypeExpr(fd.Params[i].Typ); got != w {
			t.Errorf("param %d: got %q want %q", i, got, w)
		}
	}
	if got := renderTypeExpr(fd.Returns[0]); got != "Iterable(Byte) impure" {
		t.Errorf("return: got %q", got)
	}
}
