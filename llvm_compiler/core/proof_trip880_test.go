package core

import (
	"strings"
	"testing"
)

// TestProveTrip880: the trip-count rule (R-10-INVARIANT-1, finding #880)
// counts `for i in T'range`, `for i in r` over a `Range(T)` value and a range
// whose bounds are conversions (`Index(0)..Index(5)`), and an update in an
// `if` nested in an `if` is a conditional accumulator (an increment or 0 per
// pass). One more pass than the accumulator holds is rejected.
func TestProveTrip880(t *testing.T) {
	src := func(last, hi, acc string) string {
		return `type Index is 0..` + last + `
type Acc is 0..` + acc + `

function by_type() return Acc require none ensure none is
    value_t: Acc = 0
    for i in Index'range
        value_t = value_t + 1
    end for
    return value_t
end by_type

function by_value() return Acc require none ensure none is
    value_t: Acc = 0
    value_r: Range(Index) = Index'range
    for i in value_r
        value_t = value_t + 1
    end for
    return value_t
end by_value

function by_conv() return Acc require none ensure none is
    value_t: Acc = 0
    for i in Index(0)..Index(` + last + `)
        value_t = value_t + 1
    end for
    return value_t
end by_conv

function nested() return Acc require none ensure none is
    value_t: Acc = 0
    for i in 1..` + hi + `
        if i > 3
            if i < 50
                value_t = value_t + 1
            end if
        end if
    end for
    return value_t
end nested

function main() require none ensure none is
end main
`
	}
	if got := strings.Join(proveSrc(t, src("9", "10", "10")), " | "); got != "" {
		t.Errorf("accept: got %q", got)
	}
	// by_type, by_value, by_conv and nested each fail at their update
	got := strings.Join(proveSrc(t, src("9", "10", "9")), " | ")
	if n := strings.Count(got, "RangeOverflow at assignment to value_t"); n != 4 {
		t.Errorf("one pass too many: got %d rejections: %q", n, got)
	}
}
