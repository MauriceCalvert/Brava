package core

import (
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// TestProveChainSubCollection: the chain form of a sub-collection operation
// (`xs.where(p)`, `xs.take(n)`, `xs.reverse()`) is a value of the receiver's
// type (finding #878), as the call form `where(xs, p)` is, so binding it to a
// variable of that type proves; binding it to a narrower element type still
// fails (`reverse` at the checker, finding #1215).
func TestProveChainSubCollection(t *testing.T) {
	src := func(target string, rev bool) string {
		reversed := ""
		if rev {
			reversed = "    value_r: List(" + target + ") = items.reverse()\n    _ = value_r\n"
		}
		return `use Collections
use Query
type Whole is -1_000_000..1_000_000
type Small is 0..100

function main() require none ensure none is
    items: List(Whole) = List(10, 11, 10)
    value_w: List(` + target + `) = items.where(it > 10)
    value_t: List(` + target + `) = items.take(2)
    _ = value_w
    _ = value_t
` + reversed + `end main
`
	}
	if got := strings.Join(proveSrc(t, src("Whole", true)), " | "); got != "" {
		t.Errorf("accept: got %q", got)
	}
	// A narrower element type is E_TYPE at the checker, before any
	// proof (R-02-VAR-1): `items.reverse()` is typed as the List of the
	// receiver's elements (finding #1215), and the stream of
	// `items.where(…)` / `items.take(…)` has the source's element type
	// (finding #1217: only the prover caught it, so `--prove=false` stored
	// values outside the element type).
	got := checkSrcErrs(src("Small", true))
	for _, v := range []string{"value_w", "value_t", "value_r"} {
		if !strings.Contains(got, "E_TYPE") || !strings.Contains(got, v) {
			t.Errorf("%s into a narrower element type: got %q", v, got)
		}
	}
}

// checkSrcErrs resolves and checks src and returns its diagnostics.
func checkSrcErrs(src string) string {
	f, pd := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pd) {
		return diag.Report(pd, []byte(src))
	}
	cr := check.NewCheckResult()
	unit := parse.ProgramUnitPackage(f, "", "t")
	sc, rd := check.Resolve(unit, check.BuildUniverse(), cr)
	if diag.HasErrors(rd) {
		return diag.Report(rd, []byte(src))
	}
	return diag.Report(check.Check(unit, sc, cr), []byte(src))
}
