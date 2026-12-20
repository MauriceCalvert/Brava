package core

import (
	"strings"
	"testing"
)

// Task S4e: proof rules added while emptying verification/prove_pending.txt.
// Each source proves, and a variant past the rule's reach is still rejected.

// TestProveEnumLiterals (#971): an enumeration literal is known exactly, so two
// literals decide `==` and `<>` at a call's require.
func TestProveEnumLiterals(t *testing.T) {
	const tmpl = `type Currency is Comparable (Eur, Gbp, Usd)
type Small is 0..10

function pick(source: Currency, target: Currency) return Small
    require source <> target
is
    return 1
end pick

function main() is
    amount: Small = pick(Eur, TARGET)
end main
`
	if got := proveSrc(t, strings.Replace(tmpl, "TARGET", "Usd", 1)); len(got) != 0 {
		t.Errorf("Eur, Usd: got %q, want no failure", got)
	}
	if got := proveSrc(t, strings.Replace(tmpl, "TARGET", "Eur", 1)); len(got) == 0 {
		t.Error("Eur, Eur: want the require unproven")
	}
}

// TestProveUnionJoin (#894): values of two members of a union joined at a
// branch are each of a member, and each payload is still bound to its type.
func TestProveUnionJoin(t *testing.T) {
	const tmpl = `type Size is 0..99
type Shape is (Dot, Disc(radius: Size))

function pick(wide: Boolean, r: RADIUS) return Shape is
    shape: Shape = Shape.Dot
    if wide
        shape = Disc(radius = r)
    end if
    return shape
end pick
`
	if got := proveSrc(t, strings.Replace(tmpl, "RADIUS", "Size", 1)); len(got) != 0 {
		t.Errorf("Size radius: got %q, want no failure", got)
	}
	if got := proveSrc(t, strings.Replace(tmpl, "RADIUS", "Integral", 1)); len(got) == 0 {
		t.Error("Integral radius: want the payload binding unproven")
	}
}

// TestProveAtWhere (#972): an `at` selection whose index iterable is
// pre-filtered, `xs.at(ix.from(s).where(p))` (R-09-IDX-9's remedy), proves each
// subscript under p; unfiltered, or filtered by a predicate that does not bound
// the index, it does not.
func TestProveAtWhere(t *testing.T) {
	const tmpl = `use Collections
use Query

type Slot is 1..50

function pick(names: List(String), slots: List(Slot)) return List(String) is
    chosen: List(String) = names.at(INDEX)
    return chosen
end pick
`
	if got := proveSrc(t, strings.Replace(tmpl, "INDEX", "slots.from(s).where(s <= count(names))", 1)); len(got) != 0 {
		t.Errorf("pre-filtered: got %q, want no failure", got)
	}
	if got := proveSrc(t, strings.Replace(tmpl, "INDEX", "slots.from(s).where(s <= 3)", 1)); len(got) == 0 {
		t.Error("filtered by s <= 3: want the subscript unproven")
	}
	if got := proveSrc(t, strings.Replace(tmpl, "INDEX", "slots", 1)); len(got) == 0 {
		t.Error("unfiltered: want the subscript unproven")
	}
}

// TestProveQueryStepBinder (#972): a query step's expression over the chain's
// binder (`(lo..hi).from(i).order_by_descending(xs[i])`) is proven for an
// element of the source under the conditions before the step (a range's
// bounds); the chain over a range is a List of the range's values.
func TestProveQueryStepBinder(t *testing.T) {
	const tmpl = `use Collections
use Query

type Slot is 1..50
type Score is 0..100

function rank(scores: List(Score)) return List(Slot)
    require count(scores) <= 50
is
    ranked: List(Slot) = List()
    if count(scores) >= 1
        last: Slot = count(scores)
        ranked = (Slot(1)..HIGH).from(i).order_by_descending(scores[i])
    end if
    return ranked
end rank
`
	if got := proveSrc(t, strings.Replace(tmpl, "HIGH", "last", 1)); len(got) != 0 {
		t.Errorf("up to count: got %q, want no failure", got)
	}
	if got := proveSrc(t, strings.Replace(tmpl, "HIGH", "Slot(50)", 1)); len(got) == 0 {
		t.Error("up to 50: want the key's subscript unproven")
	}
}
