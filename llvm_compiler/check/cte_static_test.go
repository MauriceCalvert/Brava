package check

import "testing"

// The exact compile-time evaluator's values are static data (finding
// #1090, piece 2): a call, a constant reference, a group default, Set and
// Map constructors; a constant the evaluator cannot fold is not.
func TestStaticConstFromCTE(t *testing.T) {
	cr := assertChecks(t, `
type Small is 0..100
type Ratio is digits 15 0.0..1000.0
type Day is (Mon, Tue, Wed)
group Dim is
    width: Small
    scale: Small = 2
end Dim
function build() return List(Small) require none ensure none is
    return List(1, 2, 3)
end build
function bump(n: Small) return Small require none ensure none is
    return n + 1
end bump
TABLE: List(Small) = build()
ALIAS: List(Small) = TABLE
UNIT: Dim = Dim(width = bump(4))
SEEN: Set(Small) = Set(bump(5), bump(1), bump(5))
BY_DAY: Map(Day, Small) = Map(Wed = bump(6), Mon = bump(0))
BY_NAME: Map(String, Small) = Map("b" = 3, "a" = 2)
NUM: Small = 2
RATIO: Ratio = 2.5
FMT: List(String) = List(f"v{RATIO}")
FMTI: List(String) = List(f"v{NUM}")
FMT3: List(String) = List(f"""
    v{NUM}
    """)
function main() require none ensure none is
end main
`)
	for name, want := range map[string]int{"TABLE": 3, "ALIAS": 3, "SEEN": 2, "BY_DAY": 4, "BY_NAME": 4, "FMT": 1, "FMTI": 1, "FMT3": 1} {
		sv, found := staticConstNamed(cr, name)
		if !found {
			t.Fatalf("%s: no constant", name)
		}
		if want < 0 {
			if sv != nil {
				t.Errorf("%s: static, want not (a triple-quoted f-string is formatted at run time)", name)
			}
			continue
		}
		if sv == nil || len(sv.Items) != want {
			t.Errorf("%s: %v, want %d items", name, sv, want)
		}
	}
	if sv, _ := staticConstNamed(cr, "SEEN"); sv != nil && (sv.Items[0].Word != 2 || sv.Items[1].Word != 6) {
		t.Errorf("SEEN = %d %d, want 2 6 (ascending, repeats dropped)", sv.Items[0].Word, sv.Items[1].Word)
	}
	if sv, _ := staticConstNamed(cr, "BY_DAY"); sv != nil && (sv.Items[0].Word != 0 || sv.Items[1].Word != 1 || sv.Items[2].Word != 2 || sv.Items[3].Word != 7) {
		t.Errorf("BY_DAY = %v", sv.Items)
	}
	sv, _ := staticConstNamed(cr, "UNIT")
	if sv == nil || len(sv.Fields) != 2 || sv.Fields[0].Word != 5 || sv.Fields[1].Word != 2 {
		t.Errorf("UNIT = %v, want width 5 and the default scale 2", sv)
	}
}

// An approximate real in a List or group folds to static data (finding #1090).
func TestStaticConstReal(t *testing.T) {
	cr := assertChecks(t, `
type Ratio is digits 15 0.0..1000.0
group Sample is
    gain: Ratio
    taps: List(Ratio)
end Sample
function half(x: Ratio) return Ratio require none ensure none is
    return x / 2.0
end half
TABLE: List(Ratio) = List(half(3.0), 0.25)
SAMPLE: Sample = Sample(gain = half(5.0), taps = TABLE)
function main() require none ensure none is
end main
`)
	sv, _ := staticConstNamed(cr, "TABLE")
	if sv == nil || len(sv.Items) != 2 || !sv.Items[0].IsReal || sv.Items[0].Real != 1.5 || sv.Items[1].Real != 0.25 {
		t.Errorf("TABLE = %v", sv)
	}
	sv, _ = staticConstNamed(cr, "SAMPLE")
	if sv == nil || len(sv.Fields) != 2 || sv.Fields[0].Real != 2.5 {
		t.Errorf("SAMPLE = %v", sv)
	}
}
