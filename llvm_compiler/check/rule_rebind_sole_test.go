package check

import (
	"fmt"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// TestRebindTakesValue (finding #2285, R-00-MUTABLE-18 rule 2,
// R-00-MUTABLE-20 rule 10): `x = f(…, x, …)` on a `mutable` binding hands
// x to f, which may keep it (no E_MUTABLE_ESCAPE); inside a `try` body x
// is then dead in the handler until reassigned; a call naming x twice, or
// x with another holder, is no such rebinding.
func TestRebindTakesValue(t *testing.T) {
	const program = `use Collections

type Small is 0..255

function grow(xs: List(Small), x: Small) return List(Small) require none ensure none is
    ys: List(Small) = xs
    ys = append(ys, x)
    return ys
end grow

function both(xs: List(Small), more: List(Small)) return List(Small) require none ensure none is
    ys: List(Small) = xs
    for x in more
        ys = append(ys, x)
    end for
    return ys
end both

function main() require none ensure none is
    mutable items: List(Small) = List()
%s
end main
`
	tests := []struct {
		name string
		body string
		want string // the error code, "" for none
	}{
		{"rebinding", "    items = grow(items, 1)", ""},
		{"rebinding in a loop", "    for i in 1..3\n        items = grow(items, 1)\n    end for", ""},
		{"handler reassigns", "    try\n        items = grow(items, 1)\n    when panic(e)\n        items = List()\n    end try\n    items = grow(items, 2)", ""},
		{"handler reads", "    try\n        items = grow(items, 1)\n    when panic(e)\n        items = grow(items, 2)\n    end try", "E_MUTABLE_READ_AFTER_PANIC"},
		{"read after the try", "    try\n        items = grow(items, 1)\n    when panic(e)\n        Small(0)\n    end try\n    items = grow(items, 2)", "E_MUTABLE_READ_AFTER_PANIC"},
		{"another binding", "    other: List(Small) = grow(items, 1)", "E_MUTABLE_ESCAPE"},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			src := []byte(fmt.Sprintf(program, tc.body))
			file, pdiags := parse.Parse(src, "test.brava")
			if diag.HasErrors(pdiags) {
				t.Fatalf("parse: %v", pdiags)
			}
			unit := parse.ProgramUnitPackage(file, "", "")
			cr := NewCheckResult()
			scope, rdiags := Resolve(unit, BuildUniverse(), cr)
			if diag.HasErrors(rdiags) {
				t.Fatalf("resolve: %v", rdiags)
			}
			cdiags := Check(unit, scope, cr)
			var codes []string
			for _, d := range cdiags {
				if d.Severity == diag.Error {
					codes = append(codes, d.Code)
				}
			}
			if tc.want == "" {
				if len(codes) > 0 {
					t.Fatalf("want no error, got %v", cdiags)
				}
				return
			}
			found := false
			for _, c := range codes {
				found = found || c == tc.want
			}
			if !found {
				t.Fatalf("want %s, got %v", tc.want, cdiags)
			}
		})
	}
}
