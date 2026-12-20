package lower

import "testing"

func TestGuardEmptyAndBoolInt(t *testing.T) {
	if boolInt(true) != 1 || boolInt(false) != 0 {
		t.Error("boolInt")
	}
	// `while v < bound` is empty when v >= bound; `v <= bound` when v > bound
	if guardEmpty(true) != "sge" || guardEmpty(false) != "sgt" {
		t.Error("guardEmpty")
	}
}
