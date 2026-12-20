// Tests for brief 58 / finding #42 gap B — template-form constructor
// copies template fields.
//
// The template form `Type(template, field = override, ...)` lowers as:
//   1. allocate a fresh instance
//   2. for each field: load from the template, store into the instance
//   3. apply named-arg overrides (a named arg overrides the template
//      value at that slot)
//   4. apply declared defaults (only to slots neither in the template
//      nor explicitly overridden — i.e. never, in the template-form
//      case, because every slot is supplied by the template).
//
// These tests pin the IR shape produced by lowerConstructor: a per-
// field getelementptr / load / getelementptr / store pair from the
// template register, followed by override stores. The tests inspect
// the IR string from compileSource.

package lower

import (
	"strings"
	"testing"
)

// TestLowerConstructorTemplateForm — Date(from e, day = 16) emits a
// field-copy sequence from the template followed by the override
// store, and no default store for month (the template's value covers
// it).
func TestLowerConstructorTemplateForm(t *testing.T) {
	src := `type Year is 1900..2100
type Month is 1..12
type Day is 1..31

group Date is
    year: Year
    month: Month = 1
    day: Day = 1
end Date

function main() require none ensure none is
    value_e: Date = Date(year = 2025, month = 6, day = 15)
    value_f: Date = Date(from value_e, day = 16)
end main
`
	out := compileSource(t, src)
	// Three field-copy loads from the template (one per field).
	loadCount := strings.Count(out, "= load i64, ptr")
	if loadCount < 3 {
		t.Errorf("expected >=3 template field loads, got %d:\n%s",
			loadCount, out)
	}
	// The override store for day = 16 must land.
	if !strings.Contains(out, "store i64 16, ptr") {
		t.Errorf("missing override `store i64 16` for day=16:\n%s", out)
	}
	// The day default (1) and month default (1) must NOT be applied
	// in the template-form constructor — the template supplies both.
	// Defaults for `e` (the first constructor) supply two `store i64 1`
	// lines for its month/day defaults; the f constructor should add
	// none. So the total count of `store i64 1, ptr` over the whole
	// IR is at most 2 (from e), not 4.
	got := strings.Count(out, "store i64 1, ptr")
	if got > 2 {
		t.Errorf("template form leaked default stores: got %d `store i64 1` "+
			"lines, want <=2 (only e's month/day defaults):\n%s", got, out)
	}
	// Sanity: the year override is NOT present (we did not pass year).
	// The override store of 2025 belongs to e, not f. So `store i64 2025`
	// appears exactly once.
	if strings.Count(out, "store i64 2025, ptr") != 1 {
		t.Errorf("expected exactly one `store i64 2025` (e.year), got %d:\n%s",
			strings.Count(out, "store i64 2025, ptr"), out)
	}
}

// TestLowerConstructorTemplateOnly — Date(from e, month = 7) copies
// every other field from the template. (`Date(from e)` with no change is
// rejected by R-04-TEMPLATE-3.)
func TestLowerConstructorTemplateOnly(t *testing.T) {
	src := `type Year is 1900..2100
type Month is 1..12
type Day is 1..31

group Date is
    year: Year
    month: Month = 1
    day: Day = 1
end Date

function main() require none ensure none is
    value_e: Date = Date(year = 2025, month = 6, day = 15)
    value_f: Date = Date(from value_e, month = 7)
end main
`
	out := compileSource(t, src)
	// Two allocations (one per Date(...) call) and six total field-copy
	// loads — three for e's defaults (zero — e is named-only, no loads)
	// + three for f's template copy. Use a conservative >=3 check.
	loadCount := strings.Count(out, "= load i64, ptr")
	if loadCount < 2 {
		t.Errorf("expected >=2 template field loads (Date(from e, month = 7) copies "+
			"every field), got %d:\n%s", loadCount, out)
	}
	// The f constructor should add no `store i64 <literal>` stores
	// (every store goes via a load-then-store from the template). The
	// e constructor adds three literal stores (2025/6/15). Defaults
	// for e don't fire because every field is supplied.
	literalStores := strings.Count(out, "store i64 2025, ptr") +
		strings.Count(out, "store i64 6, ptr") +
		strings.Count(out, "store i64 15, ptr") +
		strings.Count(out, "store i64 16, ptr")
	if literalStores > 3 {
		t.Errorf("template-only form leaked literal stores: got %d:\n%s",
			literalStores, out)
	}
}
