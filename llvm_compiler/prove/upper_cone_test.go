package prove

import (
	"math/big"
	"math/rand"
	"testing"
)

// upperFull: Lean `RelDom.upper` over every combination (the definition `upper` restricts).
func upperFull(fs Facts, bx box, t Lin) *big.Int {
	bx = memoBox(bx)
	acc := upperI(bx, t)
	for _, f := range combos(fs) {
		acc = minOpt(acc, upperI(bx, t.sub(f)))
	}
	return acc
}

// TestUpperConeEqualsFull: where the facts hold of some valuation inside the box (a reachable
// point), the restricted `upper` gives the bound the full combination gives (finding #1430).
func TestUpperConeEqualsFull(t *testing.T) {
	rng := rand.New(rand.NewSource(1430))
	names := []string{"a", "b", "c", "d", "e", "f", "g"}
	diff := 0
	for trial := 0; trial < 4000; trial++ {
		val := map[atom]int64{}
		for _, n := range names {
			val[atom{X: n}] = int64(rng.Intn(21) - 10)
		}
		mkLin := func(maxTerms int, hold bool) Lin {
			var ts []term
			used := map[string]bool{}
			var sum int64
			for k := 0; k < 1+rng.Intn(maxTerms); k++ {
				n := names[rng.Intn(len(names))]
				if used[n] {
					continue
				}
				used[n] = true
				co := int64(rng.Intn(9) - 4)
				if rng.Intn(4) == 0 {
					co *= 2
				}
				if co == 0 {
					co = 1
				}
				ts = append(ts, term{atom{X: n}, big.NewInt(co)})
				sum += co * val[atom{X: n}]
			}
			c := int64(rng.Intn(7) - 3)
			if hold {
				c = -sum - int64(rng.Intn(4))
			}
			return Lin{C: big.NewInt(c), Ts: ts}
		}
		var fs Facts
		for i := 0; i < 2+rng.Intn(24); i++ {
			fs = append(fs, mkLin(3, true))
		}
		tl := mkLin(3, false)
		itv := map[atom]Itv{}
		for _, n := range names {
			v := val[atom{X: n}]
			var lo, hi *big.Int
			if rng.Intn(6) != 0 {
				lo = big.NewInt(v - int64(rng.Intn(8)))
			}
			if rng.Intn(6) != 0 {
				hi = big.NewInt(v + int64(rng.Intn(8)))
			}
			itv[atom{X: n}] = Itv{lo, hi}
		}
		bx := func(a atom) Itv { return itv[a] }
		want, got := upperFull(fs, bx, tl), upper(fs, bx, tl)
		same := (want == nil && got == nil) || (want != nil && got != nil && want.Cmp(got) == 0)
		if !same {
			diff++
			if diff <= 3 {
				t.Logf("trial %d: full %v, cone %v (facts %d)", trial, want, got, len(fs))
			}
		}
	}
	if diff > 0 {
		t.Errorf("%d of 4000 reachable cases differ", diff)
	}
}
