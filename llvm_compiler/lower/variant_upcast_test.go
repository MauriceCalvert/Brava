// Tests for finding #60 — call-site union upcast. When a callee
// parameter expects a union and the argument resolves to a member
// type, the lowerer must allocate the variant's struct, store
// tag + payload, and pass the ptr — not lower the bare scalar
// via lowerTypeConversion.

package lower

import (
	"strings"
	"testing"
)

// TestLowerCallSiteVariantUpcastNoWrap — when the argument is
// already a Quantity (e.g. a variable of union type), no wrap
// should fire — the existing ptr is passed through unchanged.
func TestLowerCallSiteVariantUpcastNoWrap(t *testing.T) {
	src := `use Io
type Cash     is delta 0.01 0.0..1_000.0
type Distance is digits 6 0.0..1e6
type Quantity is Cash | Distance

function describe(n: Quantity) require none ensure none is
    case n is
        when Cash
            Io.print_line("got_cash")
        when Distance
            Io.print_line("got_distance")
    end case
end describe

function pass_through(q: Quantity) require none ensure none is
    describe(q)
end pass_through

function main() require none ensure none is
    describe(Cash(0.0))
end main
`
	out := compileSource(t, src)
	body := extractFunctionBody(out, "@brava_pass_through")
	if body == "" {
		t.Fatalf("missing brava_pass_through body:\n%s", out)
	}
	// pass_through receives q as ptr; forwarding it to describe
	// must not allocate a second variant struct.
	if strings.Contains(body, "call ptr @brava_rt_alloc") {
		t.Errorf("forwarding a union-typed arg must not re-allocate:\n%s",
			body)
	}
}
