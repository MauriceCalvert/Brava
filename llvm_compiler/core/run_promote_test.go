package core

import (
	"strings"
	"testing"

	"bravac/diag"
)

// TestTranslateRunListLiteralPromotion: a List literal bound to a `List(@Small)` promotes its elements (R-08-PROMOTE-1).
func TestTranslateRunListLiteralPromotion(t *testing.T) {
	out, ds := translateSrc(t, `use Memory
type Small is 0..100
function first_of(items: List(@Small)) return @Small require none ensure none is
    return items[1]
end first_of
function main() return Small require none ensure none is
    value_f: @Small = first_of(List(Small(7)))
    if value_f?
        return value_f
    end if
    return 0
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned some (Core.Val.int 7)")
}

// TestTranslateRunMaxLength: `MAX_LENGTH` reads as Core's named number 2 ** 32 (R-07-COLL-6).
func TestTranslateRunMaxLength(t *testing.T) {
	out, ds := translateSrc(t, `function main() return Integral require none ensure none is
    return MAX_LENGTH
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned some (Core.Val.int 4294967296)")
}

// TestTranslateRunIntToDecimal: `T(n)` of a bounded integer to a `delta` type is exact decimal
// arithmetic (R-02-CONV-3).
func TestTranslateRunIntToDecimal(t *testing.T) {
	out, ds := translateSrc(t, `type Money is delta 0.01 -1_000_000.0..1_000_000.0
type Small is -100..100
function conv(n: Small) return Money require none ensure none is
    return Money(n)
end conv
function main() require none ensure none is
    assert conv(3) == 3.0
    assert conv(-7) == -7.0
    assert conv(0) == 0.0
    assert conv(100) == 100.0
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	runLean(t, out, "returned none")
}

func TestTranslateRunOptionalScalarAppend(t *testing.T) {
	out, ds := translateSrc(t, `use Memory
type Money is delta 0.01 -1000.0..1000.0
function main() return Money require none ensure none is
    base: List(@Money) = List(NONE)
    present_value: @Money = 5.50
    more: List(@Money) = append(base, 3.75)
    more = append(more, present_value)
    more = append(more, NONE)
    first_missing: @Money = base[1]
    last_missing: @Money = more[4]
    first: @Money = more[2]
    second: @Money = more[3]
    assert count(base) == 1 and not first_missing? and not last_missing?
    if first?
        if second?
            return first + second
        end if
    end if
    return 0.0
end main
`)
	if diag.HasErrors(ds) {
		t.Fatal(diag.Report(ds, nil))
	}
	compact := strings.Join(strings.Fields(out), "")
	if !strings.Contains(compact, `"some":{"v":{"dec":{"places":2,"units":375}}}`) {
		t.Fatal("expected append to promote the decimal literal at the List element scale")
	}
	runLean(t, out, "returned some (Core.Val.dec 925 2)")
}
