package check

import (
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// runRecursionCheck parses src, resolves it, runs Check, and returns
// the diagnostic list. Used by the brief-52 unit tests; mirrors
// runConstructorArgsCheck.
func runRecursionCheck(t *testing.T, src string) []diag.Diagnostic {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkg, rdiags := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	return Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
}

// TestConstCycleSimple is the canonical two-const direct cycle:
// `A: T = B`, `B: T = A`. The recursion pass must fire E_RECURSION
// at both members.
func TestConstCycleSimple(t *testing.T) {
	src := `CONST_A: Integer = CONST_B + 1
CONST_B: Integer = CONST_A

function main() require none ensure none is
end main
`
	ds := runRecursionCheck(t, src)
	if !hasDiagCode(ds, "E_RECURSION", "initialisation cycle") {
		t.Fatalf("expected E_RECURSION on two-const cycle; got %v", ds)
	}
	// Confirm at least two diagnostics fire (one per cycle member).
	count := 0
	for _, d := range ds {
		if d.Code == "E_RECURSION" {
			count++
		}
	}
	if count < 2 {
		t.Fatalf("expected at least 2 E_RECURSION (one per cycle member); got %d in %v", count, ds)
	}
}

// TestConstCycleViaPureFunction covers the transitive case: A is
// initialised via a pure function call whose body references B, and
// B is initialised via another function whose body references A.
// The dependency walker descends pure function bodies, so the cycle
// is detected even though the syntactic init expressions don't name
// each other directly.
func TestConstCycleViaPureFunction(t *testing.T) {
	src := `function compute_a() return Integer require none ensure none is
    return CONST_B
end compute_a

function compute_b() return Integer require none ensure none is
    return CONST_A
end compute_b

CONST_A: Integer = compute_a()
CONST_B: Integer = compute_b()

function main() require none ensure none is
end main
`
	ds := runRecursionCheck(t, src)
	if !hasDiagCode(ds, "E_RECURSION", "initialisation cycle") {
		t.Fatalf("expected E_RECURSION on transitive cycle via pure functions; got %v", ds)
	}
}

// TestConstNoCycle is the negative-control: a two-const DAG (B
// depends on A; A is a literal) must produce no E_RECURSION
// diagnostic. Brief-52 risk: false positives on the existing corpus.
func TestConstNoCycle(t *testing.T) {
	src := `CONST_A: Integer = 1
CONST_B: Integer = CONST_A + 2

function main() require none ensure none is
end main
`
	ds := runRecursionCheck(t, src)
	for _, d := range ds {
		if d.Code == "E_RECURSION" {
			t.Fatalf("unexpected E_RECURSION on DAG: %v", d)
		}
	}
}

// TestConstSelfReference covers the single-node self-loop case:
// `A: T = A + 1`. The cycle is a 1-node SCC with a self-edge, which
// findCycles classifies as a cycle.
func TestConstSelfReference(t *testing.T) {
	src := `CONST_A: Integer = CONST_A + 1

function main() require none ensure none is
end main
`
	ds := runRecursionCheck(t, src)
	if !hasDiagCode(ds, "E_RECURSION", "initialisation cycle") {
		t.Fatalf("expected E_RECURSION on self-referential const; got %v", ds)
	}
}

// TestConstNoCycleViaPureFunction confirms that a pure-function call
// whose body references a non-cyclic constant doesn't false-positive.
// `A: T = compute_a()` where compute_a returns a literal — no edge
// to anything; `B: T = compute_b()` where compute_b returns A; no
// cycle.
func TestConstNoCycleViaPureFunction(t *testing.T) {
	src := `function compute_a() return Integer require none ensure none is
    return 1
end compute_a

function compute_b() return Integer require none ensure none is
    return CONST_A
end compute_b

CONST_A: Integer = compute_a()
CONST_B: Integer = compute_b()

function main() require none ensure none is
end main
`
	ds := runRecursionCheck(t, src)
	for _, d := range ds {
		if d.Code == "E_RECURSION" {
			t.Fatalf("unexpected E_RECURSION on transitive DAG: %v", d)
		}
	}
}
