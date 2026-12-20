package prove

import "testing"

func TestEnsureProjectionPreservesCombinationOrder(t *testing.T) {
	kept := atom{X: "record", Path: ".field"}
	local := atom{X: "temporary"}
	examples := Facts{
		{C: bi(1), Ts: []term{{kept, bi(2)}, {local, bi(-2)}}},
		{C: bi(3), Ts: []term{{local, bi(2)}}},
		{C: bi(-5), Ts: []term{{kept, bi(-4)}}},
		linConst(bi(-1)),
	}
	var crowded Facts
	for i := 0; i < 3; i++ {
		crowded = append(crowded, examples...)
	}
	for _, fs := range []Facts{nil, examples, crowded} {
		var want Facts
		for _, f := range combos(fs) {
			want = append(want, f.norm())
		}
		want = append(want, elimStep1(fs, fs)...)
		allowed := map[string]bool{"record": true}
		projected := want[:0]
		for _, f := range want {
			covers := true
			for _, tm := range f.Ts {
				covers = covers && atomReadsNames(tm.A, allowed)
			}
			if covers {
				projected = append(projected, f)
			}
		}
		want = projected[:min(len(projected), maxProj)]
		got := ensProj(fs, []string{"record"})
		if len(got) != len(want) {
			t.Fatalf("%d input facts: got %d projections, want %d", len(fs), len(got), len(want))
		}
		for i, f := range want {
			if !sameLin(got[i], f) {
				t.Fatalf("%d input facts, projection %d: got %v, want %v", len(fs), i, got[i], f)
			}
		}
	}
}
