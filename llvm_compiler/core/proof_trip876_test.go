package core

import (
	"strings"
	"testing"
)

// TestProveTripElementAndConditional: the trip-count rule (R-10-INVARIANT-1,
// finding #876) knows the element of `for x in xs` (a sum of Small values over
// a parameter with `require count(xs) <= N` lies in 0..255 * N, over any list
// in 0..255 * MAX_LENGTH) and an update at the top of a branch of an `if`
// (an increment or 0 per pass). One more element, or one more pass, than the
// accumulator holds is rejected.
func TestProveTripElementAndConditional(t *testing.T) {
	src := func(n, tally, cnt string) string {
		return `type Small is 0..255
type Tally is 0..` + tally + `
type Big is 0..1_200_000_000_000
type Cnt is 0..` + cnt + `

function total(xs: List(Small)) return Tally require count(xs) <= ` + n + ` ensure none is
    value_t: Tally = 0
    for v in xs
        value_t = value_t + v
    end for
    return value_t
end total

function anylen(xs: List(Small)) return Big require none ensure none is
    value_t: Big = 0
    for v in xs
        value_t = value_t + v
    end for
    return value_t
end anylen

function main() require none ensure none is
    value_a: Cnt = 0
    for i in 1..10
        if i > 3
            value_a = value_a + 1
        end if
    end for
end main
`
	}
	if got := strings.Join(proveSrc(t, src("4", "1020", "10")), " | "); got != "" {
		t.Errorf("accept: got %q", got)
	}
	if got := strings.Join(proveSrc(t, src("5", "1020", "10")), " | "); !strings.Contains(got, "assignment to value_t") {
		t.Errorf("five elements: got %q", got)
	}
	if got := strings.Join(proveSrc(t, src("4", "1020", "9")), " | "); !strings.Contains(got, "assignment to value_a") {
		t.Errorf("ten passes: got %q", got)
	}
}
