package check

import (
	"testing"

	"bravac/parse"
)

func staticConstNamed(cr *CheckResult, name string) (*StaticValue, bool) {
	for n, s := range cr.Symbols {
		if cd, ok := n.(*parse.ConstDecl); ok && s.Name == name {
			return StaticConst(cr, cd), true
		}
	}
	return nil, false
}

func TestStaticConst(t *testing.T) {
	cr := assertChecks(t, `
type Day is (Mon, Tue, Wed)
type Small is 0..100
TABLE: List(Byte) = List(1, 2, 3, 250)
NAMES: List(String) = List("a", "bc")
FLAGS: List(Boolean) = List(TRUE, FALSE)
DAYS: List(Day) = List(Day.Tue, Wed)
CONV: List(Byte) = List(Byte(0x41), Byte(7))
NEST: List(List(Small)) = List(List(1, 2), List(), List(100))
ALIAS: List(Byte) = TABLE
SUM: List(Small) = List(1 + 2) # arithmetic: the compile-time evaluator folds it
function main() require none ensure none is
end main
`)
	for name, want := range map[string]int{"TABLE": 4, "NAMES": 2, "FLAGS": 2, "DAYS": 2, "CONV": 2, "NEST": 3, "ALIAS": 4, "SUM": 1} {
		sv, found := staticConstNamed(cr, name)
		if !found {
			t.Fatalf("%s: no constant", name)
		}
		if want < 0 {
			if sv != nil {
				t.Errorf("%s: static, want not", name)
			}
			continue
		}
		if sv == nil || len(sv.Items) != want {
			t.Errorf("%s: %v, want %d items", name, sv, want)
		}
	}
	// arithmetic is no literal data, but the exact evaluator folds it (#1090)
	if sv, _ := staticConstNamed(cr, "SUM"); sv == nil || sv.Items[0].Word != 3 {
		t.Errorf("SUM = %v, want the folded 3", sv)
	}
	if sv, _ := staticConstNamed(cr, "CONV"); sv != nil && sv.Items[0].Word != 0x41 {
		t.Errorf("CONV[1] = %d", sv.Items[0].Word)
	}
	if sv, _ := staticConstNamed(cr, "DAYS"); sv != nil && (sv.Items[0].Word != 1 || sv.Items[1].Word != 2) {
		t.Errorf("DAYS = %d %d", sv.Items[0].Word, sv.Items[1].Word)
	}
}
