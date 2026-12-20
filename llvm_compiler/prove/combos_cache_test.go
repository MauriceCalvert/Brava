package prove

import (
	"math/big"
	"testing"
)

func TestNormalizedCombosPreserveFactOrder(t *testing.T) {
	x := atom{X: "record", Path: ".x"}
	y := atom{X: "record", Path: ".y"}
	z := atom{X: "local"}
	wide := new(big.Int).Lsh(bi(1), 80)
	facts := Facts{
		{C: bi(1), Ts: []term{{x, bi(2)}, {y, bi(4)}, {x, bi(-4)}}},
		{C: bi(-3), Ts: []term{{z, bi(0)}, {x, bi(2)}, {y, bi(-4)}}},
		{C: bi(7), Ts: []term{{z, wide}, {y, bi(8)}}},
		linConst(bi(-1)),
	}
	for n := 0; n <= len(facts); n++ {
		want := combos(facts[:n])
		got := normalizedCombos(facts[:n])
		if len(got) != len(want) {
			t.Fatalf("prefix %d: got %d facts, want %d", n, len(got), len(want))
		}
		for i := range want {
			if want := want[i].norm(); !sameLin(got[i], want) {
				t.Fatalf("prefix %d, position %d: got %v, want %v", n, i, got[i], want)
			}
		}
	}
}
