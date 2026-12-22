package lower

import (
	"strings"
	"testing"

	"bravac/lower/ir"
)

// TestDeniedAccessorCall: the validator refuses, in every build, a call of
// a runtime accessor (runtimeAccessors) outside the runtime unit, under
// its own name, as its no-raise twin, with a status slot, and as an
// address; the runtime unit's own calls are its business.
func TestDeniedAccessorCall(t *testing.T) {
	cases := []struct {
		name    string
		runtime bool
		line    string
		bad     bool
	}{
		{"length", false, "  %1 = call i64 @brava_rt_seq_length(ptr %p)", true},
		{"no-raise twin", false, "  %1 = call i64 @brava_rt_seq_length.nr(ptr %p)", true},
		{"checked read with a status", false, "  %1 = call i64 @brava_rt_seq_at(ptr %p6.sa1, ptr %p, i64 %i)", true},
		{"holder count", false, "  %1 = tail call i64 @brava_rt_unique.nr(ptr %p)", true},
		// a union's tag is read inline at its own width; no runtime function
		// of that name is left to call (value-representation step 7)
		{"descriptor", false, "  %1 = call i64 @brava_rt_store_descriptor(ptr %p)", true},
		{"an address", false, "  store ptr @brava_rt_seq_slot, ptr %q, align 8", true},
		{"genuine runtime work", false, "  %1 = call ptr @brava_rt_seq_clone(ptr %p)", false},
		{"a longer name", false, "  %1 = call i64 @brava_rt_seq_length_of_thing(ptr %p)", false},
		{"the runtime unit", true, "  %1 = call i64 @brava_rt_seq_length(ptr %p)", false},
	}
	for _, c := range cases {
		m := ir.NewModule("t")
		m.Lint, m.Runtime, m.Denied = true, c.runtime, deniedAccessors()
		fn := &ir.Function{Sig: ir.Signature{Name: "@f", Ret: "void", Params: []ir.Param{{Type: "ptr", Name: "%p"}}},
			Blocks: []*ir.BasicBlock{{Label: "entry", Lines: []string{c.line, "  ret void"}}}}
		m.Funcs = append(m.Funcs, fn)
		got := ""
		func() {
			defer func() {
				if r := recover(); r != nil {
					got = r.(string)
				}
			}()
			_ = m.String()
		}()
		switch {
		case c.bad && !strings.Contains(got, "reads a layout the compiler builds"):
			t.Errorf("%s: want the deny-list refusal, got %q", c.name, got)
		case !c.bad && strings.Contains(got, "reads a layout the compiler builds"):
			t.Errorf("%s: refused: %s", c.name, got)
		}
	}
	// a helper written as text is checked as a built function is
	m := ir.NewModule("t")
	m.Lint, m.Denied = true, deniedAccessors()
	m.AddGlobal("define internal i64 @h(ptr %v) {\nentry:\n  %n = call i64 @brava_rt_seq_length.nr(ptr %v)\n  ret i64 %n\n}")
	got := ""
	func() {
		defer func() {
			if r := recover(); r != nil {
				got = r.(string)
			}
		}()
		_ = m.String()
	}()
	if !strings.Contains(got, "reads a layout the compiler builds") {
		t.Errorf("text helper: want the deny-list refusal, got %q", got)
	}
}

// TestMustNotCallAccessor: the emission-time guard names the accessor.
func TestMustNotCallAccessor(t *testing.T) {
	got := ""
	func() {
		defer func() {
			if r := recover(); r != nil {
				got = r.(string)
			}
		}()
		mustNotCallAccessor("i64 @brava_rt_seq_at(ptr %x, i64 %i)")
	}()
	if !strings.Contains(got, "brava_rt_seq_at") {
		t.Errorf("want a panic naming brava_rt_seq_at, got %q", got)
	}
	mustNotCallAccessor("ptr @brava_rt_seq_clone(ptr %x)") // genuine runtime work: no panic
}
