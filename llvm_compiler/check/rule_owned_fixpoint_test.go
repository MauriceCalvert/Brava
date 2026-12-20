package check

import (
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// Rule P (docs/implement/ir_codegen_review.md 5.6): owned parameters are
// the least fixpoint over the unit's call graph, generic functions of a
// program package included.

func ownedFacts(t *testing.T, src string) map[string][]bool {
	t.Helper()
	file, pdiags := parse.Parse([]byte(src), "owned.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	unit := parse.ProgramUnitPackage(file, "", "")
	cr := NewCheckResult()
	scope, rdiags := Resolve(unit, BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	if ds := Check(unit, scope, cr); diag.HasErrors(ds) {
		t.Fatalf("check: %v", ds)
	}
	out := map[string][]bool{}
	walkDecls(file, func(fd *parse.FunctionDecl) {
		out[fd.Name.Name] = cr.Effects.OwnedParams(fd)
	})
	return out
}

func ownedAt(m map[string][]bool, fn string, i int) bool {
	rec := m[fn]
	return i < len(rec) && rec[i]
}

// TestOwnedFixpointRecursion: `relay` consumes its parameter only by
// passing it to `back`, which returns it, and `back` calls `relay` too. The
// least fixpoint owns both, whichever is declared first. (The memo it
// replaces answered "borrowed" for the one asked while the other was in
// progress, and kept that answer.)
func TestOwnedFixpointRecursion(t *testing.T) {
	const back = `
function back(xs: List(Small), n: Small) return List(Small)
    require none
    ensure  none
is
    if n == 0
        return xs
    end if
    return relay(xs, n - 1)
end back
`
	const relay = `
function relay(xs: List(Small), n: Small) return List(Small)
    require none
    ensure  none
is
    return back(xs, n)
end relay
`
	const head = "type Small is 0..100\n"
	for _, src := range []string{head + back + relay, head + relay + back} {
		m := ownedFacts(t, src)
		if !ownedAt(m, "back", 0) || !ownedAt(m, "relay", 0) {
			t.Errorf("want xs owned in both functions, got back=%v relay=%v for:\n%s", m["back"], m["relay"], src)
		}
	}
}

// TestOwnedGeneric: a generic function's List(T) parameter is owned when
// the body consumes it (a Core update at its last use, a store into one of
// its elements); a parameter only read stays borrowed.
func TestOwnedGeneric(t *testing.T) {
	m := ownedFacts(t, `
use Memory

type Small is 0..100

function push_any(xs: List(T), v: T) return List(T)
    require none
    ensure  none
is
    return append(xs, v)
end push_any

function first_of(xs: List(T)) return @T
    require none
    ensure  none
is
    place: @Position(xs) = Position(xs)'try(1)
    if place?
        return xs[place]
    end if
    return NONE
end first_of
`)
	if !ownedAt(m, "push_any", 0) {
		t.Errorf("push_any: want xs owned, got %v", m["push_any"])
	}
	if ownedAt(m, "push_any", 1) {
		t.Errorf("push_any: want v (a T) borrowed, got %v", m["push_any"])
	}
	if ownedAt(m, "first_of", 0) {
		t.Errorf("first_of: want xs borrowed (only read), got %v", m["first_of"])
	}
}

// TestOwnedPart: a parameter whose counted field is consumed (moved on to
// an update, or into a local that is) is owned: rule T takes the field out
// of an owned object (docs/implement/ir_codegen_review.md 5.7, finding
// #2294). A parameter whose fields are only read stays borrowed.
func TestOwnedPart(t *testing.T) {
	m := ownedFacts(t, `
type Small is 0..100

class Bag is
public
    constructor Bag(items_value: List(Small), size_value: Small) require none is
        items = items_value
        size = size_value
    end Bag
    function push(bag: Bag, v: Small) return Bag require none ensure none is
        return Bag(append(bag.items, v), bag.size + 1)
    end push
    function push_local(bag: Bag, v: Small) return Bag require none ensure none is
        stuff: List(Small) = bag.items
        stuff = append(stuff, v)
        return Bag(stuff, bag.size + 1)
    end push_local
    function size_of(bag: Bag) return Small require none ensure none is
        return bag.size
    end size_of
    function total(bag: Bag) return Small require none ensure none is
        return Small(count(bag.items))
    end total
private
    items: List(Small)
    size: Small
end Bag
`)
	for _, fn := range []string{"push", "push_local"} {
		if !ownedAt(m, fn, 0) {
			t.Errorf("%s: want bag owned (its items consumed), got %v", fn, m[fn])
		}
	}
	for _, fn := range []string{"size_of", "total"} {
		if ownedAt(m, fn, 0) {
			t.Errorf("%s: want bag borrowed (fields only read), got %v", fn, m[fn])
		}
	}
}
