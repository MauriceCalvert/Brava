package oir

import (
	"math"
	"math/big"
	"testing"

	"bravac/check"
	"bravac/parse"
)

func TestIntLit(t *testing.T) {
	for _, c := range []struct {
		text string
		want int64
		ok   bool
	}{
		{"7", 7, true}, {"1_000", 1000, true}, {"0x10", 16, true},
		{"1099511627776", 1 << 40, true}, {"1099511627777", 0, false}, {"x", 0, false},
	} {
		got, ok := intLit(&parse.IntLiteral{Text: c.text})
		if got != c.want || ok != c.ok {
			t.Errorf("intLit(%q) = %d, %v; want %d, %v", c.text, got, ok, c.want, c.ok)
		}
	}
	if _, ok := intLit(&parse.IntLiteral{Text: "1", UnitOne: true}); ok {
		t.Error("the erased unit literal 1 is not a literal addend")
	}
	if _, ok := intLit(&parse.IdentExpr{}); ok {
		t.Error("an identifier is not a literal")
	}
}

// The budget draws the type's real bounds in by 1/1024 of the larger
// magnitude and passes the accumulated magnitude of the updates through.
func TestAccumulatorBudget(t *testing.T) {
	ac := &accumulator{tryTI: &check.TypeInfo{RealLow: -1000, RealHigh: 500}, eAbs: 4}
	lo, hi, m := ac.budget()
	delta := 1000.0 / 1024
	if lo != -1000+delta || hi != 500-delta || m != 4 {
		t.Errorf("budget = %v, %v, %v", lo, hi, m)
	}
	if lo <= -1000 || hi >= 500 {
		t.Error("the margin must lie strictly inside the type")
	}
	if maxTrips != 1<<40 || math.IsInf(float64(maxTrips), 0) {
		t.Error("maxTrips is 2^40")
	}
}

// A post-tested accumulator's trip limit leaves room under 2^62 for the
// updates; guarded and Real accumulators are decided by their pre-tests and
// do not bound it.
func TestTripLimit(t *testing.T) {
	tiB := &check.TypeInfo{Kind: check.TkRange, Low: 0, High: 1000, Named: true}
	p := &loopPlan{}
	if got := p.tripLimit(); got != 1<<62 {
		t.Errorf("no accumulators: %d", got)
	}
	p.accs = []*accumulator{{tryTI: tiB, eHi: big.NewInt(10)}}
	want := new(big.Int).Div(new(big.Int).Sub(two62, big.NewInt(1000)), big.NewInt(10)).Int64()
	if got := p.tripLimit(); got != want {
		t.Errorf("one accumulator: %d, want %d", got, want)
	}
	p.accs = append(p.accs,
		&accumulator{tryTI: tiB, eHi: big.NewInt(1 << 40), guarded: true},
		&accumulator{tryTI: tiB, eHi: big.NewInt(1 << 40), real: true})
	if got := p.tripLimit(); got != want {
		t.Errorf("guarded and Real accumulators must not bound the trips: %d, want %d", got, want)
	}
}
