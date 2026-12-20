package core

import (
	"strings"
	"testing"
)

// Task S4d: proof translation and analysis rules met while emptying
// verification/prove_pending.txt. Each source proves, and a variant past
// the rule's reach is still rejected.

// TestProveCountNotZero (#907 item 5): `count(xs) == 0` taken false gives
// `count(xs) >= 1` (exclude at an interval end, Lean and Go).
func TestProveCountNotZero(t *testing.T) {
	const tmpl = `type Small is 0..10

function first_of(xs: List(Small)) return Small is
    if count(xs) == GUARD
        return 0
    end if
    return xs[1]
end first_of
`
	if got := proveSrc(t, strings.Replace(tmpl, "GUARD", "0", 1)); len(got) != 0 {
		t.Errorf("count == 0 guard: got %q, want no failure", got)
	}
	if got := proveSrc(t, strings.Replace(tmpl, "GUARD", "2", 1)); len(got) == 0 {
		t.Error("count == 2 guard: want the subscript unproven")
	}
}

// TestProveDecimalTimesInteger (R-02-DELTA-3): a decimal times an integer is
// the exact product at the decimal's places.
func TestProveDecimalTimesInteger(t *testing.T) {
	const tmpl = `type Money is delta 0.01 0.0..LIMIT
type Count is 0..100

function total(n: Count) return Money is
    return Money(0.5) * n
end total
`
	if got := proveSrc(t, strings.Replace(tmpl, "LIMIT", "50.0", 1)); len(got) != 0 {
		t.Errorf("in range: got %q, want no failure", got)
	}
	got := strings.Join(proveSrc(t, strings.Replace(tmpl, "LIMIT", "49.0", 1)), " | ")
	if !strings.Contains(got, "RangeOverflow") {
		t.Errorf("out of range: got %q, want a RangeOverflow", got)
	}
}

// TestProveNestedCountedLoop: `for j in i + 1..count(xs)` declares j at its
// start before the entry test, so `j <= count(xs)` holds on entry.
func TestProveNestedCountedLoop(t *testing.T) {
	const src = `type Small is 0..10

function spread(mutable xs: List(Small)) is
    for i in 1..count(xs)
        for j in i + 1..count(xs)
            if i <= count(xs)
                xs[j] = xs[i]
            end if
        end for
    end for
end spread
`
	if got := proveSrc(t, src); len(got) != 0 {
		t.Errorf("got %q, want no failure", got)
	}
}

// TestProveGroupConstantOfLiterals (#975): a constant group of literals is its
// record, so its fields are known at a read.
func TestProveGroupConstantOfLiterals(t *testing.T) {
	const tmpl = `type Rate is 0..1000

group Limits is
    low: Rate
    high: Rate
end Limits

LIMITS: Limits = Limits(low = 10, high = HIGH)

function pick(r: Rate) return Rate
    require r <= 500
is
    return r
end pick

function main() is
    chosen: Rate = pick(LIMITS.high)
end main
`
	if got := proveSrc(t, strings.Replace(tmpl, "HIGH", "400", 1)); len(got) != 0 {
		t.Errorf("400: got %q, want no failure", got)
	}
	if got := proveSrc(t, strings.Replace(tmpl, "HIGH", "600", 1)); len(got) == 0 {
		t.Error("600: want the require unproven")
	}
}
