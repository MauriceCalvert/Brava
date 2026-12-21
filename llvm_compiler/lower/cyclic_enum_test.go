package lower

import (
	"testing"

	"bravac/check"
)

// cyclicBase gives the circle of a type that wraps: an enumeration's member
// count from 0, an integer type's residues from Low (R-02-CYCLIC-1).
func TestCyclicBase(t *testing.T) {
	day := &check.TypeInfo{Kind: check.TkEnum, EnumCyclic: true, EnumNames: []string{"Mon", "Tue", "Wed"}}
	if low, n, ok := cyclicBase(day); !ok || low != 0 || n != 3 {
		t.Errorf("enumeration: %d %d %v", low, n, ok)
	}
	centred := &check.TypeInfo{Kind: check.TkRange, Low: -3, High: 3}
	if low, n, ok := cyclicBase(centred); !ok || low != -3 || n != 7 {
		t.Errorf("centred range: %d %d %v", low, n, ok)
	}
	if _, _, ok := cyclicBase(&check.TypeInfo{Kind: check.TkEnum}); ok {
		t.Errorf("an enumeration without members has no circle")
	}
	if _, _, ok := cyclicBase(&check.TypeInfo{Kind: check.TkBoolean}); ok {
		t.Errorf("Boolean has no circle")
	}
}
