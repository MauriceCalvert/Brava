package core

import (
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// TestDescribeRendersSource (finding #2257): a construct the analysis does
// not model is named in a diagnostic by its Brava source, not by its AST
// node (`<BinaryExpr: ...>`).
func TestDescribeRendersSource(t *testing.T) {
	src := `function f(xs: List(Integral), i: Integral, p: @Integral) return Boolean
    require none
    ensure  none
is
    return (i + 1 <= count(xs) and not p?) or xs[i]'first == -i or g.h(from xs, n = 2)
end f
`
	f, pd := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pd) {
		t.Fatal(diag.Report(pd, []byte(src)))
	}
	var got string
	parse.Walk(f, func(n parse.Node) {
		if r, ok := n.(*parse.ReturnStmt); ok && len(r.Values) == 1 {
			got = describe(r.Values[0])
		}
	})
	want := "(i + 1 <= count(xs) and not p?) or xs[i]'first == -i or g.h(from xs, n = 2)"
	if got != want {
		t.Fatalf("describe = %q, want %q", got, want)
	}
	if s := describe(&parse.ReturnStmt{}); s != "ReturnStmt" {
		t.Fatalf("a statement is named by its kind: %q", s)
	}
}
