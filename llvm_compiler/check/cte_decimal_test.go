package check

import "testing"

// An exact decimal in a List or group folds to its scaled integer; a
// product (which names a rounding) stays at its read (finding #1090).
func TestStaticConstDecimal(t *testing.T) {
	cr := assertChecks(t, `
type Money is delta 0.01 0.0..1000.0
type Fine is delta 0.0001 -10.0..10.0
function bump(x: Money) return Money require none ensure none is
    return x + 0.25
end bump
function widen(x: Money) return Fine require none ensure none is
    return Fine(x) - 0.0001
end widen
TABLE: List(Money) = List(bump(1.0), Money(7))
FINES: List(Fine) = List(widen(bump(0.5)))
function main() require none ensure none is
end main
`)
	sv, _ := staticConstNamed(cr, "TABLE")
	if sv == nil || len(sv.Items) != 2 || !sv.Items[0].IsWide || sv.Items[0].Wide.Int64() != 125 || sv.Items[1].Wide.Int64() != 700 {
		t.Errorf("TABLE = %v", sv)
	}
	sv, _ = staticConstNamed(cr, "FINES")
	if sv == nil || len(sv.Items) != 1 || sv.Items[0].Wide.Int64() != 7499 {
		t.Errorf("FINES = %v", sv)
	}
}
