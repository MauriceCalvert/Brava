package ir

import (
	"strings"
	"testing"

	"bravac/lower/facts"
)

// TestLoadLine: the structured load prints the text the raw emits wrote.
func TestLoadLine(t *testing.T) {
	for _, c := range []struct {
		ld   Load
		want string
	}{
		{Load{Dst: "%r", Ty: "i64", Addr: "%p"}, "%r = load i64, ptr %p"},
		{Load{Dst: "%r", Ty: "ptr", Addr: "%p", Volatile: true}, "%r = load volatile ptr, ptr %p"},
		{Load{Dst: "%r", Ty: "i64", Addr: "%p", Atomic: "acquire", Align: "align 8"}, "%r = load atomic i64, ptr %p acquire, align 8"},
		{Load{Dst: "%r", Ty: "ptr", Addr: "%p", Align: "align 8", Promises: []string{"!nonnull !0"}}, "%r = load ptr, ptr %p, align 8, !nonnull !0"},
	} {
		if got := LoadLine(c.ld); got != c.want {
			t.Errorf("LoadLine = %q, want %q", got, c.want)
		}
	}
}

// TestLoadPromises: `!nonnull` and `!noundef` stand on loads, `!nonnull`
// on a pointer load, never on a frame slot; mode none drops both with
// their commas; mode check asserts `!nonnull` after the load.
func TestLoadPromises(t *testing.T) {
	mk := func(mode Mode) (*Module, string, string) {
		m := &Module{Mode: mode}
		empty := m.Meta.Keyed("empty", func(string) string { return "!{}" })
		nn := Mark(facts.NonNullLoad(empty, facts.Provenance{}))
		nu := Mark(facts.NoUndefLoad(empty, facts.Provenance{}))
		return m, nn, nu
	}
	m, nn, nu := mk(ModeNormal)
	cases := []struct {
		name  string
		lines []string
		bad   string
	}{
		{"field load", []string{"  %f = getelementptr i8, ptr %o, i64 8", "  %v = load ptr, ptr %f, " + nu + ", " + nn}, ""},
		{"nonnull on an integer", []string{"  %v = load i64, ptr %f, " + nn}, "no pointer"},
		{"noundef off a load", []string{"  store i64 0, ptr %f, " + nu}, "off a load"},
		{"frame slot", []string{"  %s = alloca ptr", "  %v = load ptr, ptr %s, " + nn}, "frame slot"},
	}
	for _, c := range cases {
		fn := &Function{Sig: Signature{Name: "@f", Ret: "void"}, Blocks: []*BasicBlock{{Label: "entry", Lines: c.lines}}}
		got := ""
		func() {
			defer func() {
				if r := recover(); r != nil {
					got = r.(string)
				}
			}()
			m.validateFn(fn)
		}()
		switch {
		case c.bad == "" && got != "":
			t.Errorf("%s: refused: %s", c.name, got)
		case c.bad != "" && !strings.Contains(got, c.bad):
			t.Errorf("%s: want a refusal naming %q, got %q", c.name, c.bad, got)
		}
	}
	line := "  %v = load ptr, ptr %f, " + nu + ", " + nn
	if got := m.resolve(line); got != "  %v = load ptr, ptr %f, !noundef !0, !nonnull !0" {
		t.Errorf("normal: %q", got)
	}
	mn, nn2, nu2 := mk(ModeNone)
	if got := mn.resolve("  %v = load ptr, ptr %f, " + nu2 + ", " + nn2); got != "  %v = load ptr, ptr %f" {
		t.Errorf("none: %q", got)
	}
	mc, nn3, _ := mk(ModeCheck)
	mc.CheckNonNull = "@chk"
	fn := &Function{Sig: Signature{Name: "@f", Ret: "void"}}
	if got := mc.checksAfter(fn, "  %v = load ptr, ptr %f, "+nn3); len(got) != 1 || got[0] != "  call void @chk(ptr %v)" {
		t.Errorf("check: %q", got)
	}
}
