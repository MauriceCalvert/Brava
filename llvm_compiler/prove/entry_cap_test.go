package prove

import (
	"strconv"
	"testing"
)

func TestEntryStepKeepsDocumentedCaps(t *testing.T) {
	fc := &pcx{prog: &Program{}}
	boolType := &Ty{K: TBoolean}
	var st AState
	req := blit(true)
	for i := 1; i <= 7; i++ {
		left := "left" + strconv.Itoa(i)
		right := "right" + strconv.Itoa(i)
		st = st.push(left, boolType, topOf(boolType)).push(right, boolType, topOf(boolType))
		req = pr("and", req, pr("or", v(left), v(right)))

		for _, cap := range []int{maxEntryAlts, maxEntryAltsHigh} {
			want := 1 << i
			if want > cap {
				want = 1
			}
			got := entryAlts(fc, cap, fstate{S: st}, []*Expr{req})
			if len(got) != want {
				t.Errorf("%d clauses at cap %d: got %d alternatives, want %d", i, cap, len(got), want)
			}
		}
	}
}

func TestEntryPlansCanDifferWithEqualCounts(t *testing.T) {
	fc := &pcx{prog: &Program{}}
	const lowCap = 1
	const highCap = 2
	large := pr("or", blit(true), blit(false))
	base := fstate{}
	reqs := []*Expr{large, blit(true)}

	low, applied, highDiffers := planEntryAlts(fc, lowCap, highCap, base, reqs)
	high := entryAlts(fc, highCap, base, reqs)
	if len(low) != 1 || len(high) != 1 || !applied || !highDiffers {
		t.Fatalf("low leaves %d, high leaves %d, low applied %v, high differs %v",
			len(low), len(high), applied, highDiffers)
	}
	_, applied, highDiffers = planEntryAlts(fc, lowCap, highCap, base, reqs[:1])
	if applied || !highDiffers {
		t.Fatalf("the oversized requirement should skip the complete low plan, got applied %v and high differs %v",
			applied, highDiffers)
	}
}
