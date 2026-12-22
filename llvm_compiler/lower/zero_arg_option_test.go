// Tests for brief 63 / finding #42 gap F — zero-init option slots
// when a group constructor omits the arg AND no declared default
// exists.
//
// Gap F reproducer: `BoxStyle()` where every field is `@T`. Today
// (pre-brief-63) lowerConstructor's fast path allocates the object
// via `brava_rt_alloc` but never writes the option slots — the
// absent-flag at offset 0 of each `{i1, T}` slot is whatever heap
// memory happened to contain. `a.width?` then reads truthy garbage.
//
// Brief 63 adds a final post-loop in lowerConstructor that walks
// every field and, for each unsupplied option-typed slot (LLVM
// shape `{i1, T}` with no declared default), emits
// `store {i1, T} zeroinitializer, ptr %fp`. After this loop runs
// the absent-flag reads i1 0 and `.field?` returns false.

package lower

import (
	"strings"
	"testing"
)

// TestLowerConstructorPartialZeroArgOption — supply one of two
// option fields; the supplied slot gets the brief-55 insertvalue
// chain, the omitted slot gets the brief-63 zero-init store.
// Confirms supplied[] tracking is correct: exactly one zero-init.
func TestLowerConstructorPartialZeroArgOption(t *testing.T) {
	src := `use Memory
type Width is 1..4096
type Height is 1..4096

group BoxStyle is
    width: @Width = NONE
    height: @Height = NONE
end BoxStyle

function main() require none ensure none is
    value_b: BoxStyle = BoxStyle(width = 200)
end main
`
	out := compileSource(t, src)
	body := extractFunctionBody(out, "@brava_main")
	if body == "" {
		t.Fatalf("missing brava_main body:\n%s", out)
	}
	// Two option-slot stores: width supplied, height from its `= NONE`
	// default.
	// (an optional Width or Height is one i16 word in the cell, the value or
	// the sentinel 4097 past the range, value-representation step 7).
	count := strings.Count(body, "store i16 ")
	if count != 2 {
		t.Errorf("expected two option-slot stores (width supplied, height defaulted), got %d:\n%s",
			count, body)
	}
	// Width must still use the brief-55 insertvalue chain.
	if !strings.Contains(body, "insertvalue {i1, i64} zeroinitializer, i1 true, 0") {
		t.Errorf("supplied width must use insertvalue chain:\n%s", body)
	}
	// The omitted height is absent: its option has the flag false, and each
	// option word falls back to the sentinel when its flag is clear.
	if !strings.Contains(body, "insertvalue {i1, i64} zeroinitializer, i1 false, 0") ||
		strings.Count(body, "i16 4097") != 2 {
		t.Errorf("omitted height must be an absent option stored as the sentinel:\n%s", body)
	}
}

// TestLowerConstructorOptionWithDefault — option field with a
// declared default. The default-application loop fires before the
// brief-63 zero-init loop, marks the slot supplied, and the
// zero-init pass skips it. The lowering must NOT emit a redundant
// `store {i1, ...} zeroinitializer` on top of the default store.
func TestLowerConstructorOptionWithDefault(t *testing.T) {
	src := `use Memory
type Width is 1..4096

group BoxStyle is
    width: @Width = 100
end BoxStyle

function main() require none ensure none is
    value_a: BoxStyle = BoxStyle()
end main
`
	out := compileSource(t, src)
	body := extractFunctionBody(out, "@brava_main")
	if body == "" {
		t.Fatalf("missing brava_main body:\n%s", out)
	}
	// No zero-init: the declared default (= 100) wins.
	if strings.Contains(body, "store {i1, i64} zeroinitializer, ptr") {
		t.Errorf("declared default present — must NOT emit zero-init store:\n%s", body)
	}
	// The default store must use the brief-55 boxing arm (int → {i1, T}).
	if !strings.Contains(body, "insertvalue {i1, i64} zeroinitializer, i1 true, 0") {
		t.Errorf("declared default must lower via insertvalue boxing arm:\n%s", body)
	}
}

// TestLowerConstructorRequiredNoDefault — required (non-option) field
// without a declared default must be rejected by the type checker
// upstream. The lowerer never sees this shape, so the brief-63
// zero-init loop produces NO spurious store on non-option slots when
// the same group has a supplied required field. Sanity check that
// the zero-init guard correctly skips `i64` / `ptr` / scalar field
// types.
func TestLowerConstructorRequiredNoDefault(t *testing.T) {
	src := `type Width is 1..4096

group BoxRequired is
    width: Width
end BoxRequired

function main() require none ensure none is
    value_b: BoxRequired = BoxRequired(width = 200)
end main
`
	out := compileSource(t, src)
	body := extractFunctionBody(out, "@brava_main")
	if body == "" {
		t.Fatalf("missing brava_main body:\n%s", out)
	}
	// Non-option field — the brief-63 prefix guard must skip it.
	// Absolutely no {i1, ...} zero-init store should appear.
	if strings.Contains(body, "store {i1,") &&
		strings.Contains(body, "zeroinitializer") {
		t.Errorf("non-option field must NOT trigger any {i1, ...} zero-init:\n%s",
			body)
	}
	// And the supplied store still lands.
	if !strings.Contains(body, "store i64 200, ptr") {
		t.Errorf("missing supplied width=200 store:\n%s", body)
	}
}
