package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// TestProveLibraryGenericInstances: a generic function of the standard
// library is proven per instance in the unit whose call creates it
// (R-00-VERIFY-6; first for Math.abs, R-17-MATH-11, and Query.sum /
// Query.average, R-17-QUERY-32/33, finding #835, now for every generic): a
// call proves the instance's body, N concrete, and an obligation it leaves
// undischarged is an E_UNPROVEN at the call.
func TestProveLibraryGenericInstances(t *testing.T) {
	stdlib, err := filepath.Abs(filepath.Join("..", "..", "..", "standard_source"))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(stdlib, "Math")); err != nil {
		t.Fatalf("the standard library has no Math at %s", stdlib)
	}
	const query = "use Collections\nuse Query\n\ntype Score is 0..1000\n\n" +
		"function score_of(s: Score) return Score require none ensure none is\n    return s\nend score_of\n\n"
	for _, c := range []struct{ name, src, want string }{
		{"abs_fits", "use Math\n\ntype Tiny is -5..5\n\nfunction main() require none ensure none is\n" +
			"    value_a: Tiny = Math.abs(Tiny(-3))\n    _ = value_a\nend main\n", ""},
		{"abs_overflows", "use Math\n\ntype Signed8 is -128..127\n\nfunction main() require none ensure none is\n" +
			"    value_a: Signed8 = Math.abs(Signed8(-3))\n    _ = value_a\nend main\n",
			"6:24: error E_UNPROVEN: in abs'Signed8: RangeOverflow at return"},
		// an integer sum returns the Integral courier: its result range is
		// BOUND * lo .. BOUND * hi, BOUND the caller's count bound (#837)
		{"sum_unbounded", query + "function main() require none ensure none is\n" +
			"    items: List(Score) = List(Score(10), Score(20))\n    value_t: Score = sum(items, score_of)\n    _ = value_t\nend main\n",
			"12:5: error E_UNPROVEN: in main: RangeOverflow at declaration of value_t: computed 0..4294967296000 against 0..1000"},
		{"sum_bounded_fits", "use Collections\nuse Query\n\ntype Score is 0..1000\ntype Total is 0..1_000_000\n\n" +
			"function score_of(s: Score) return Score require none ensure none is\n    return s\nend score_of\n\n" +
			"function total_of(items: List(Score)) return Total require count(items) <= 1000 ensure none is\n" +
			"    value_t: Total = sum(items, score_of)\n    return value_t\nend total_of\n", ""},
		{"sum_bound_too_small", "use Collections\nuse Query\n\ntype Score is 0..1000\ntype Total is 0..1_000_000\n\n" +
			"function score_of(s: Score) return Score require none ensure none is\n    return s\nend score_of\n\n" +
			"function total_of(items: List(Score)) return Total require count(items) <= 1001 ensure none is\n" +
			"    value_t: Total = sum(items, score_of)\n    return value_t\nend total_of\n",
			"12:5: error E_UNPROVEN: in total_of: RangeOverflow at declaration of value_t: computed 0..1001000 against 0..1000000"},
		{"sum_negative_range_fits", "use Collections\nuse Query\n\ntype Delta is -100..50\ntype Net is -10_000..5_000\n\n" +
			"function delta_of(d: Delta) return Delta require none ensure none is\n    return d\nend delta_of\n\n" +
			"function net_of(items: List(Delta)) return Net require count(items) <= 100 ensure none is\n" +
			"    value_n: Net = sum(items, delta_of)\n    return value_n\nend net_of\n", ""},
		// a real sum and mean keep the obligations of their instance body
		{"real_sum_overflows", "use Collections\nuse Query\n\ntype Meters is digits 15 0.0..1000.0\n\n" +
			"function m_of(s: Meters) return Meters require none ensure none is\n    return s\nend m_of\n\n" +
			"function main() require none ensure none is\n" +
			"    items: List(Meters) = List(Meters(10.0), Meters(20.0))\n    value_t: Meters = sum(items, m_of)\n    _ = value_t\nend main\n",
			"12:23: error E_UNPROVEN: in sum'Meters,Meters: RangeOverflow at assignment to total"},
		{"real_average_overflows", "use Collections\nuse Query\n\ntype Meters is digits 15 0.0..1000.0\n\n" +
			"function m_of(s: Meters) return Meters require none ensure none is\n    return s\nend m_of\n\n" +
			"function main() require none ensure none is\n" +
			"    items: List(Meters) = List(Meters(10.0), Meters(20.0))\n    value_m: Meters = average(items, m_of)\n    _ = value_m\nend main\n",
			"12:23: error E_UNPROVEN: in average'Meters,Meters: RangeOverflow at assignment to total"},
		// `average` exists for real N only (R-17-QUERY-5)
		{"average_integer_rejected", query + "function main() require none ensure none is\n" +
			"    items: List(Score) = List(Score(10), Score(20))\n    m: Score = average(items, score_of)\n    _ = m\nend main\n",
			"E_CONTRACT_MISSING"},
	} {
		dir := t.TempDir()
		src := filepath.Join(dir, c.name+".brava")
		writeFile(t, src, c.src)
		err := compile(src, flags{out: filepath.Join(dir, "out"), stdlibPath: stdlib, checkOnly: true, prove: true})
		got := ""
		if err != nil {
			got = err.Error()
		}
		switch {
		case c.want == "" && err != nil:
			t.Errorf("%s: want proven, got %v", c.name, err)
		case c.want != "" && !strings.Contains(got, c.want):
			t.Errorf("%s: want %q, got %q", c.name, c.want, got)
		}
	}
}
