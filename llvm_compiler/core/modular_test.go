package core

import (
	"strings"
	"testing"
)

// Modular scales in the proof (finding #2635 item 3, design §7.15;
// R-02-MOD-3 to R-02-MOD-5): the ranges of a circle's operations, the
// identity case of the reduction, the defining facts and their invalidation,
// and the `within` unfolding. The fixtures under
// verification/tests/core/02_types/R-02-MOD-* pin the diagnostics end to end;
// these run the proof layer alone, so they do not wait for the lowerer.

const modProofPrelude = `unit Radian as "rad"
unit Degree as "°" is pi / 180 * Radian
unit Hour   as "h"

scale Compass as "°" unit Degree modulo 360 * Degree
scale Clock          unit Hour   modulo 24 * Hour
scale Ring           unit 1      modulo 8

type Heading   is delta 0.001 scale Compass
type Turn      is delta 0.001 -180.0..180.0 unit Degree
type Whole     is delta 0.001 0.0..360.0 unit Degree
type Tight     is delta 0.001 -90.0..90.0 unit Degree
type HourOfDay is 0..23 scale Clock
type Morning   is HourOfDay 6..11
type Slot      is 0..7 scale Ring
type Low       is Slot 0..3
type Watch     is Cyclic (First, Middle, Dawn, Forenoon, Afternoon, FirstDog, LastDog)
type Steps     is -3..6
type Lag       is 0..23 unit Hour
type Lead      is -11..12 unit Hour
type Short     is -5..5 unit Hour
type Near      is -2..2

`

func modProve(t *testing.T, body string) string {
	t.Helper()
	return strings.Join(proveSrc(t, modProofPrelude+body), " | ")
}

func TestModularProofRanges(t *testing.T) {
	for _, c := range []struct{ name, src, want string }{
		// a ring index: head + 1 is a residue of the circle (R-02-MOD-3)
		{"ring", "function probe(head: Slot) require none ensure none is\n    next: Slot = head + 1\n    mutable tail: Slot = head\n    tail += 3\n    tail -= 5\nend probe\n", ""},
		{"point literal reduces", "function probe() require none ensure none is\n    wrapped: Heading = 725.0 * Compass\n    late: HourOfDay = 25 * Clock\n    around: Slot = 7 * Ring + 1\n    folded: Heading = 725.0 * Compass + 10.0 * Degree\nend probe\n", ""},
		// the exact sum inside the residues is the identity: an arc is proven
		{"arc identity", "function probe(hour: Morning) require hour < 11 ensure none is\n    later: Morning = hour + 1 * Hour\nend probe\n", ""},
		{"arc by the type's residues", "function probe(head: Slot) require none ensure none is\n    low: Low = head + 1\nend probe\n", "RangeOverflow at declaration of low: computed 0..7 against 0..3"},
		{"arc past the end", "function probe(hour: Morning) require none ensure none is\n    later: Morning = hour + 1 * Hour\nend probe\n", "computed 7..12 against 6..11"},
		// ahead and nearest: the ranges of the differences (§7.15)
		{"ahead and nearest", "function probe(now: HourOfDay, wake: HourOfDay) require none ensure none is\n    wait: Lag = ahead(now, to = wake)\n    near: Lead = nearest(now, to = wake)\nend probe\n", ""},
		{"ahead range", "function probe(now: HourOfDay, wake: HourOfDay) require none ensure none is\n    near: Short = ahead(now, to = wake)\nend probe\n", "against -5..5"},
		{"nearest range", "function probe(a: Watch, b: Watch) require none ensure none is\n    near: Near = nearest(a, to = b)\nend probe\n", "computed -3..3 against -2..2"},
		{"nearest of a delta type", "function probe(a: Heading, b: Heading) require none ensure none is\n    turn: Turn = nearest(a, to = b)\nend probe\n", ""},
		{"nearest too wide for the target", "function probe(a: Heading, b: Heading) require none ensure none is\n    turn: Tight = nearest(a, to = b)\nend probe\n", "RangeOverflow at declaration of turn"},
		{"ahead of a delta type", "function probe(a: Heading, b: Heading) require none ensure none is\n    turn: Whole = ahead(a, to = b)\nend probe\n", ""},
	} {
		if got := modProve(t, c.src); (c.want == "") != (got == "") || !strings.Contains(got, c.want) {
			t.Errorf("%s: got %q, want %q", c.name, got, c.want)
		}
	}
}

func TestModularProofDefiningFacts(t *testing.T) {
	for _, c := range []struct{ name, src, want string }{
		// course + helm is wanted (§8), through a name and directly
		{"nearest by name", "function probe(course: Heading, wanted: Heading) require none ensure none is\n    helm: Turn = nearest(course, to = wanted)\n    got: Heading = course + helm\n    assert got == wanted\nend probe\n", ""},
		{"nearest direct", "function probe(course: Heading, wanted: Heading) require none ensure none is\n    got: Heading = course + nearest(course, to = wanted)\n    assert got == wanted\nend probe\n", ""},
		{"ahead of a point to itself is nothing", "function probe(hour: HourOfDay) require none ensure none is\n    assert ahead(hour, to = hour) == 0 * Hour\nend probe\n", ""},
		{"without the fact only the range", "function probe(course: Heading, wanted: Heading) require none ensure none is\n    helm: Turn = nearest(course, to = wanted)\n    got: Heading = course + helm\n    assert got == course\nend probe\n", "AssertError"},
		// the fact is dropped once a name it rests on is assigned (bounded analysis)
		{"operand assigned", "function probe(course: Heading, wanted: Heading) require none ensure none is\n    helm: Turn = nearest(course, to = wanted)\n    mutable here: Heading = course\n    here = here + 10.0 * Degree\n    got: Heading = here + helm\n    assert got == wanted\nend probe\n", "AssertError"},
		{"target assigned", "function probe(course: Heading, wanted: Heading) require none ensure none is\n    mutable goal: Heading = wanted\n    helm: Turn = nearest(course, to = goal)\n    goal = course\n    got: Heading = course + helm\n    assert got == goal\nend probe\n", "AssertError"},
		{"difference reassigned", "function probe(course: Heading, wanted: Heading) require none ensure none is\n    mutable helm: Turn = nearest(course, to = wanted)\n    helm = 0.0 * Degree\n    got: Heading = course + helm\n    assert got == wanted\nend probe\n", "AssertError"},
		{"loop assigns the operand", "function probe(wanted: Heading) require none ensure none is\n    mutable course: Heading = 10.0 * Compass\n    helm: Turn = nearest(course, to = wanted)\n    for i in 1..3\n        course = course + helm\n        assert course == wanted\n    end for\nend probe\n", "AssertError"},
		{"branch assigns the operand", "function probe(course: Heading, wanted: Heading, flip: Boolean) require none ensure none is\n    mutable here: Heading = course\n    helm: Turn = nearest(here, to = wanted)\n    if flip\n        here = wanted\n    end if\n    got: Heading = here + helm\n    assert got == wanted\nend probe\n", "AssertError"},
		{"digits: ranges only", "type Fine is digits 15 scale Compass\ntype FineTurn is digits 15 -180.0..180.0 unit Degree\nfunction probe(course: Fine, wanted: Fine) require none ensure none is\n    helm: FineTurn = nearest(course, to = wanted)\n    got: Fine = course + helm\nend probe\n", ""},
		{"digits: the half circle is the bound", "type Fine is digits 15 scale Compass\ntype FineTight is digits 15 -90.0..90.0 unit Degree\nfunction probe(course: Fine, wanted: Fine) require none ensure none is\n    helm: FineTight = nearest(course, to = wanted)\nend probe\n", "RangeOverflow"},
	} {
		got := modProve(t, c.src)
		if (c.want == "") != (got == "") || !strings.Contains(got, c.want) {
			t.Errorf("%s: got %q, want %q", c.name, got, c.want)
		}
	}
}

func TestModularProofWithin(t *testing.T) {
	for _, c := range []struct{ name, src, want string }{
		// within over constants narrows the point (R-02-MOD-5)
		{"arc guard", "function probe(hour: HourOfDay) require none ensure none is\n    if within(hour, 6 * Clock, to = 11 * Clock)\n        pick: Morning = hour + 0 * Hour\n    end if\nend probe\n", ""},
		{"no guard", "function probe(hour: HourOfDay) require none ensure none is\n    pick: Morning = hour + 0 * Hour\nend probe\n", "computed 0..23 against 6..11"},
		{"guard on the wrong arc", "function probe(hour: HourOfDay) require none ensure none is\n    if within(hour, 5 * Clock, to = 11 * Clock)\n        pick: Morning = hour + 0 * Hour\n    end if\nend probe\n", "computed 5..11 against 6..11"},
		// an arc across the cut is two pieces: the else branch is the straight arc between
		{"arc across the cut", "function probe(hour: HourOfDay) require none ensure none is\n    if within(hour, 22 * Clock, to = 2 * Clock)\n    else\n        pick: Morning = hour + 0 * Hour\n    end if\nend probe\n", "computed 3..21 against 6..11"},
	} {
		if got := modProve(t, c.src); (c.want == "") != (got == "") || !strings.Contains(got, c.want) {
			t.Errorf("%s: got %q, want %q", c.name, got, c.want)
		}
	}
}

// The reductions a binding settles (modularBound): a literal point of a
// `digits` circle, a reading `p to S` of an integer into an integer slot, and
// the difference of whole-number literal points have no type of their own
// circle's; the slot or the scale gives the range.
func TestModularProofBound(t *testing.T) {
	const skew = "scale Skew unit 1 modulo 8 from Ring + 5\ntype SkewSlot is 0..7 scale Skew\ntype Fine is digits 15 scale Compass\n"
	for _, c := range []struct{ name, src, want string }{
		{"digits literal", "function probe() require none ensure none is\n    first: Fine = 350.0 * Compass\n    second: Fine = 725.0 * Compass\n    third: Fine = -10.0 * Compass\nend probe\n", ""},
		{"reading into an integer slot", "function probe(head: Slot) require none ensure none is\n    read: SkewSlot = head to Skew\nend probe\n", ""},
		{"reading of a literal point", "function probe() require none ensure none is\n    read: SkewSlot = 6 * Ring to Skew\nend probe\n", ""},
		{"reading is not the plain sum", "function probe(head: Slot) require none ensure none is\n    read: SkewSlot = head to Skew\n    assert read / Skew >= 5\nend probe\n", "AssertError"},
		{"ahead of literal points", "function probe() require none ensure none is\n    wait: Lag = ahead(19 * Clock, to = 7 * Clock)\n    near: Lead = nearest(19 * Clock, to = 7 * Clock)\nend probe\n", ""},
		{"ahead of literal points, range", "function probe() require none ensure none is\n    near: Near = ahead(1 * Ring, to = 3 * Ring)\nend probe\n", "computed 0..7 against -2..2"},
	} {
		if got := modProve(t, skew+c.src); (c.want == "") != (got == "") || !strings.Contains(got, c.want) {
			t.Errorf("%s: got %q, want %q", c.name, got, c.want)
		}
	}
}

// #2780: a literal member of an enumeration subset is proven in it; one
// outside is not.
func TestEnumSubsetLiteralBinding(t *testing.T) {
	const decls = "type Day is Comparable (Monday, Tuesday, Wednesday, Thursday, Friday, Saturday, Sunday)\ntype Weekday is Monday..Friday\n"
	if got := strings.Join(proveSrc(t, decls+"function probe() require none ensure none is\n    work: Weekday = Wednesday\n    wide: Day = work\nend probe\n"), " | "); got != "" {
		t.Errorf("a literal of the subset: %s", got)
	}
	got := strings.Join(proveSrc(t, decls+"function probe() require none ensure none is\n    work: Weekday = Saturday\nend probe\n"), " | ")
	if !strings.Contains(got, "Saturday is not in the subset Weekday") {
		t.Errorf("a literal outside the subset: %q", got)
	}
}
