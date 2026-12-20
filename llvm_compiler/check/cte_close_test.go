package check

import (
	"math"
	"math/big"
	"testing"
)

// An approximate real prints as R-17-FORMAT-2 fixes (finding #1090).
func TestCteShowReal(t *testing.T) {
	for _, c := range []struct {
		f      float64
		single bool
		want   string
	}{
		{0.1, false, "0.1"},
		{1500, false, "1500.0"},
		{3, false, "3.0"},
		{-2.5, false, "-2.5"},
		{1e22, false, "1.0e+22"},
		{1e20, false, "100000000000000000000.0"},
		{1e21, false, "1.0e+21"},
		{1.5e-7, false, "1.5e-7"},
		{0.000001, false, "0.000001"},
		{0.0000001, false, "1.0e-7"},
		{123456.789, false, "123456.789"},
		{0, false, "0.0"},
		{math.MaxFloat64, false, "1.7976931348623157e+308"},
		{5e-324, false, "5.0e-324"},
		{float64(float32(0.1)), true, "0.1"},
		{16777216, true, "16777216.0"},
		{float64(float32(1e-7)), true, "1.0e-7"},
	} {
		if got := cteShowReal(c.f, c.single); got != c.want {
			t.Errorf("cteShowReal(%v, %v) = %q, want %q", c.f, c.single, got, c.want)
		}
	}
}

// N / D made an integer in each mode of Math.Rounding (R-17-MATH-9).
func TestCteRoundQuotient(t *testing.T) {
	// modes in ordinal order: HalfEven HalfUp HalfDown Floor Ceiling TowardZero AwayFromZero
	for _, c := range []struct {
		n, d int64
		want [7]int64
	}{
		{5, 2, [7]int64{2, 3, 2, 2, 3, 2, 3}},
		{-5, 2, [7]int64{-2, -3, -2, -3, -2, -2, -3}},
		{3, 2, [7]int64{2, 2, 1, 1, 2, 1, 2}},
		{-3, 2, [7]int64{-2, -2, -1, -2, -1, -1, -2}},
		{7, 3, [7]int64{2, 2, 2, 2, 3, 2, 3}},
		{-7, 3, [7]int64{-2, -2, -2, -3, -2, -2, -3}},
		{8, 3, [7]int64{3, 3, 3, 2, 3, 2, 3}},
		{6, 3, [7]int64{2, 2, 2, 2, 2, 2, 2}},
		{0, 5, [7]int64{0, 0, 0, 0, 0, 0, 0}},
	} {
		for mode, want := range c.want {
			got := cteRoundQuotient(big.NewInt(c.n), big.NewInt(c.d), mode)
			if got.Int64() != want {
				t.Errorf("round(%d/%d, mode %d) = %v, want %d", c.n, c.d, mode, got, want)
			}
		}
	}
}

// The shapes the evaluator newly models are static data (finding #1090):
// a Set and a Map nested in a List, a Map and a group field, a plain
// triple-quoted String, an approximate real interpolated.
func TestStaticConstNestedAndText(t *testing.T) {
	cr := assertChecks(t, `
type Small is 0..255
type Ratio is digits 15 -1000.0..1000.0
type Huge is 0..340282366920938463463374607431768211455
group Rec is
    tags: Set(String)
    prices: Map(String, Small)
end Rec
function sets() return List(Set(Small)) require none ensure none is
    return List(Set(9, 1, 3), Set(2, 4))
end sets
function named() return Map(String, Set(Small)) require none ensure none is
    return Map("a" = Set(7, 8), "b" = Set(5))
end named
function rec() return Rec require none ensure none is
    return Rec(tags = Set("y", "x"), prices = Map("p" = 7, "q" = 9))
end rec
function show(x: Ratio) return String require none ensure none is
    return f"v {x}"
end show
function poem() return String require none ensure none is
    return """
        roses
          are red
        """
end poem
SETS: List(Set(Small)) = sets()
NAMED: Map(String, Set(Small)) = named()
REC: Rec = rec()
REAL: String = show(1.5e-7)
POEM: String = poem()
function show_huge(x: Huge) return String require none ensure none is
    return f"{x}"
end show_huge
WIDE: String = show_huge(18446744073709551616)
function main() require none ensure none is
end main
`)
	sv, _ := staticConstNamed(cr, "SETS")
	if sv == nil || len(sv.Items) != 2 || len(sv.Items[0].Items) != 3 || sv.Items[0].Items[0].Word != 1 || sv.Items[0].Items[2].Word != 9 {
		t.Errorf("SETS = %v, want two sets, the first ascending 1 3 9", sv)
	}
	sv, _ = staticConstNamed(cr, "NAMED")
	if sv == nil || len(sv.Items) != 4 || len(sv.Items[1].Items) != 2 {
		t.Errorf("NAMED = %v, want two pairs of a key and a Set", sv)
	}
	sv, _ = staticConstNamed(cr, "REC")
	if sv == nil || len(sv.Fields) != 2 || len(sv.Fields[0].Items) != 2 || len(sv.Fields[1].Items) != 4 {
		t.Errorf("REC = %v, want a Set and a Map field", sv)
	}
	sv, _ = staticConstNamed(cr, "REAL")
	if sv == nil || !sv.IsText || sv.Text != "v 1.5e-7" {
		t.Errorf("REAL = %v, want the text v 1.5e-7", sv)
	}
	sv, _ = staticConstNamed(cr, "WIDE")
	if sv == nil || !sv.IsText || sv.Text != "18446744073709551616" {
		t.Errorf("WIDE = %v, want the decimal text of a 65-bit value", sv)
	}
	sv, _ = staticConstNamed(cr, "POEM")
	if sv == nil || !sv.IsText || sv.Text != "roses\n  are red" {
		t.Errorf("POEM = %v, want the normalised triple-quoted text", sv)
	}
}
