package check

import (
	"math"
	"math/big"
	"testing"

	"bravac/parse"
)

// TestCTEModularConstants: a constant and a function run at compile time hold
// the residue of a circle (#2635, finding #2880, R-02-MOD-3): `n * S`, `p + d`
// and `p += d` reduce, and a reading taken out of the circle is the reduced
// one (`(LATE + 3 * Hour) / ClockHour` is 2, never 26).
func TestCTEModularConstants(t *testing.T) {
	cr := assertChecks(t, `
use Io
unit Degree as "°"
unit Hour as "h"
scale Compass   as "°" unit Degree modulo 360 * Degree
scale Longitude as "°E" unit Degree modulo 360 * Degree centred
scale ClockHour as "h" unit Hour modulo 24 * Hour
scale Slot unit 1 modulo 1024
scale Mid unit 1 modulo 7 centred
type Heading is delta 0.001 scale Compass
type Lon is digits 15 scale Longitude
type HourOfDay is 0..23 scale ClockHour
type SlotIndex is 0..1023 scale Slot
type Middle is -3..3 scale Mid
type Plain is 0..100 unit 1
NORTH: Heading = 725.0 * Compass
WEST: Lon = 190.0 * Longitude
LATE: HourOfDay = 23 * ClockHour
LATER: HourOfDay = LATE + 3 * Hour
EARLIER: HourOfDay = LATE - 25 * Hour
READING: Plain = Plain((LATE + 3 * Hour) / ClockHour)
SLOT: SlotIndex = 1500 * Slot
HIGH: Middle = 10 * Mid
LOW: Middle = 5 * Mid
BEFORE: HourOfDay = -1 * ClockHour
LAPS: HourOfDay = laps()
function laps() return HourOfDay require none ensure none is
    mutable hour: HourOfDay = 22 * ClockHour
    for step in 1..5
        hour += 5 * Hour
    end for
    return hour
end laps
function main() require none ensure none is
    Io.print_line(f"{READING}")
end main
`)
	env := newCTEEnvWithCR(cr)
	value := func(name string) cteValue {
		t.Helper()
		for n, s := range cr.Symbols {
			if cd, ok := n.(*parse.ConstDecl); ok && s.Name == name {
				v, err := cteConstValue(env, cd)
				if err != nil {
					t.Fatalf("%s: %v", name, err)
				}
				return v
			}
		}
		t.Fatalf("no constant %s", name)
		return cteValue{}
	}
	ints := map[string]int64{
		"LATE": 23, "LATER": 2, "EARLIER": 22, "READING": 2, "SLOT": 476,
		"HIGH": 3, "LOW": -2, "BEFORE": 23, "LAPS": 23,
	}
	for name, want := range ints {
		if v := value(name); v.kind != cvInt || v.n != nil || v.i != want {
			t.Errorf("%s = %+v, want %d", name, v, want)
		}
	}
	if v := value("NORTH"); v.kind != cvDec || v.dec.Cmp(big.NewInt(5000)) != 0 {
		t.Errorf("NORTH = %+v, want 5.000", v)
	}
	if v := value("WEST"); v.kind != cvReal || v.f != -170 {
		t.Errorf("WEST = %+v, want -170", v)
	}
}

// TestCTEResidue: the reductions themselves, the lowerer's sequences.
func TestCTEResidue(t *testing.T) {
	steps := []struct {
		x, n, want int64
		centred    bool
	}{
		{725, 360, 5, false}, {-1, 24, 23, false}, {360, 360, 0, false}, {0, 360, 0, false},
		{190, 360, -170, true}, {180, 360, 180, true}, {181, 360, -179, true}, {-180, 360, 180, true},
		{10, 7, 3, true}, {5, 7, -2, true}, {4, 7, -3, true}, {3, 7, 3, true},
		{-1, 8, 7, false}, {4, 8, 4, true}, {5, 8, -3, true},
	}
	for _, s := range steps {
		got := cteResidueSteps(big.NewInt(s.x), big.NewInt(s.n), s.centred)
		if got.Cmp(big.NewInt(s.want)) != 0 {
			t.Errorf("residue(%d mod %d, centred %v) = %v, want %d", s.x, s.n, s.centred, got, s.want)
		}
	}
	reals := []struct {
		x, p, want float64
		centred    bool
	}{
		{725, 360, 5, false}, {-90, 360, 270, false}, {360, 360, 0, false}, {190, 360, -170, true},
		{180, 360, 180, true}, {-180, 360, 180, true}, {1e18 + 0.5, 360, math.Mod(1e18+0.5, 360), false},
		{-1e-30, 360, 0, false}, // -1e-30 + 360 rounds up to 360: the cut
	}
	for _, r := range reals {
		if got := cteResidueReal(r.x, r.p, r.centred, false); got != r.want && !(r.x == -1e-30 && got == 0) {
			t.Errorf("residue(%v mod %v, centred %v) = %v, want %v", r.x, r.p, r.centred, got, r.want)
		}
	}
	// binary32: each step rounds to float32
	if got := cteResidueReal(-1e-9, 360, false, true); got != 0 {
		t.Errorf("single residue(-1e-9 mod 360) = %v, want 0 (the cut)", got)
	}
}
