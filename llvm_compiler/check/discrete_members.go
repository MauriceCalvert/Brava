package check

import "sort"

// DiscreteMemberRun is a maximal closed interval of retained values.
type DiscreteMemberRun struct{ Low, High int64 }

// DiscreteMemberRuns returns the runs of members of a holed discrete type, or
// ok=false for a type whose members are its whole window (a plain
// enumeration, an integer range), which keeps its existing lowering.
func DiscreteMemberRuns(ti *TypeInfo) ([]DiscreteMemberRun, bool) {
	if ti == nil {
		return nil, false
	}
	var lo, hi int64
	var holes []int64
	surrogates := false
	switch {
	case ti.Kind == TkEnum && ti.EnumSubset:
		lo, hi, holes = ti.Low, ti.High, ti.CharHoles
	case ti.Kind == TkChar && ti.CharSubset:
		lo, hi, holes, surrogates = ti.Low, ti.High, ti.CharHoles, true
	case ti.Kind == TkChar:
		lo, hi, surrogates = 0, 0x10_FFFF, true
	default:
		return nil, false
	}
	type gap struct{ lo, hi int64 }
	var gaps []gap
	hs := append([]int64(nil), holes...)
	sort.Slice(hs, func(i, j int) bool { return hs[i] < hs[j] })
	for _, h := range hs {
		if h < lo || h > hi {
			continue
		}
		if n := len(gaps); n > 0 && h <= gaps[n-1].hi+1 {
			if h > gaps[n-1].hi {
				gaps[n-1].hi = h
			}
			continue
		}
		gaps = append(gaps, gap{h, h})
	}
	if surrogates && lo <= 0xDFFF && hi >= 0xD800 {
		gaps = append(gaps, gap{0xD800, 0xDFFF})
		sort.Slice(gaps, func(i, j int) bool { return gaps[i].lo < gaps[j].lo })
		merged := gaps[:0]
		for _, g := range gaps {
			if n := len(merged); n > 0 && g.lo <= merged[n-1].hi+1 {
				if g.hi > merged[n-1].hi {
					merged[n-1].hi = g.hi
				}
				continue
			}
			merged = append(merged, g)
		}
		gaps = merged
	}
	var runs []DiscreteMemberRun
	cur := lo
	for _, g := range gaps {
		if g.lo > cur {
			runs = append(runs, DiscreteMemberRun{cur, g.lo - 1})
		}
		if g.hi+1 > cur {
			cur = g.hi + 1
		}
	}
	if cur <= hi {
		runs = append(runs, DiscreteMemberRun{cur, hi})
	}
	return runs, true
}
