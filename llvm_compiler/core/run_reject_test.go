package core

import (
	"testing"

	"bravac/diag"
)

// The constructs the run-mode translation leaves outside the core are rejected with
// E_CORE_UNSUPPORTED (docs/rationale/27 §8, "Constructs outside the run-mode core"): the
// program then runs compiled and carries no Lean-side outcome. These tests pin the rejections.

// A nested function that reads a variable of its enclosing function, used as a value: a
// closure's environment is a literal record (R-11-NEST-2).
func TestTranslateRunRejectsCapturingClosureValue(t *testing.T) {
	wantUnsupported(t, `type Small is 0..100
function apply(f: function(Small) return Small, x: Small) return Small require none ensure none is
    return f(x)
end apply
function main() return Small require none ensure none is
    base: Small = 3
    function add_base(x: Small) return Small require none ensure none is
        return base
    end add_base
    return apply(add_base, base)
end main
`, "closure")
}

// A slot (`is separate`) with several results is one gateway step answering a record of them,
// destructured by field (rationale 27 section 8, `Ret'` records).
func TestTranslateRunMultiResultSlot(t *testing.T) {
	wantTranslates(t, `type Small is 0..255

function pair(value: Small) return Small, Small panics none require none ensure none is separate

function main() require none ensure none is
    first_v: Small, second_v: Small = pair(1)
end main
`)
}

// wantTranslates: the source translates to a program with no diagnostic.
func wantTranslates(t *testing.T, src string) {
	t.Helper()
	out, ds := translateSrc(t, src)
	if out == "" || diag.HasErrors(ds) {
		t.Fatalf("want a program, got %v", ds)
	}
}

// A `mutable` argument in an expression position: the core's loan call is a statement with no
// result. A call that is the first thing a declaration, binding or return evaluates is translated
// through the value-returning copy of its callee (loan.go); one that follows another operand
// would be hoisted past it, so it has no core form.
func TestTranslateRunRejectsMutableArgInExpression(t *testing.T) {
	wantUnsupported(t, `type Small is 0..100

function bump(mutable n: Small) return Small require n < 100 ensure none is
    n = n + 1
    return n
end bump

function main() return Small require none ensure none is
    mutable counter: Small = 1
    seed: Small = 2
    return seed + bump(mutable counter)
end main
`, "mutable")
}

// `get` of a collection whose elements are optional is the element's own optional (R-08-MAP_OPT-1,
// -3): NONE for a missing position and for a present NONE alike, so no `@@T` is held.
func TestTranslateRunGetOfOptionalElements(t *testing.T) {
	wantTranslates(t, `use Memory
type Small is 0..100

function main() require none ensure none is
    xs: List(@Small) = List(Small(1))
    value_y: @Small = get(xs, 1)
end main
`)
}

// Range values store integer bounds or ordinary enumeration ranks (#2036).
func TestTranslateRunRangeValue(t *testing.T) {
	wantTranslates(t, `type Small is 0..100

function main() require none ensure none is
    span: Range(Small) = Small(2)..Small(4)
end main
`)
	wantTranslates(t, `type Day is (Mon, Tue, Wed)

function main() require none ensure none is
    span: Range(Day) = Mon..Wed
end main
`)
}
