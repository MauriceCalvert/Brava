package ir

import (
	"bravac/lower/facts"
	"strings"
	"testing"
)

// TestSignatureRoundTrip: a signature reads into its parts and prints back
// as the text it came from (docs/spec/design/llvm_facts_design.md 5.1, step F0).
func TestSignatureRoundTrip(t *testing.T) {
	for _, tc := range []struct {
		text, linkage, ret, name string
		params                   []string
		attrs                    string
	}{
		{"i64 @add(i64 %x, i64 %y)", "", "i64", "@add", []string{"i64 %x", "i64 %y"}, ""},
		{"internal void @f(ptr %v) noinline", "internal", "void", "@f", []string{"ptr %v"}, "noinline"},
		{"internal i1 @g(ptr noalias captures(none) %p6.st, { i1, i64 } %o)", "internal", "i1", "@g",
			[]string{"ptr noalias captures(none) %p6.st", "{ i1, i64 } %o"}, ""},
		{"ptr @brava_rt_alloc(i64) nounwind", "", "ptr", "@brava_rt_alloc", []string{"i64"}, "nounwind"},
		{`{ i1, i64 } @"tag::f"(ptr nest %ctx, ...)`, "", "{ i1, i64 }", `@"tag::f"`, []string{"ptr nest %ctx", "..."}, ""},
		{"void @brava_main()", "", "void", "@brava_main", nil, ""},
		{"ptr @h(ptr dereferenceable(16) align 8 %p) alwaysinline \"no-builtins\"", "", "ptr", "@h",
			[]string{"ptr dereferenceable(16) align 8 %p"}, "alwaysinline \"no-builtins\""},
	} {
		s, err := ParseSignature(tc.text)
		if err != nil {
			t.Fatalf("%s: %v", tc.text, err)
		}
		if s.String() != tc.text {
			t.Errorf("%s: prints %q", tc.text, s.String())
		}
		if strings.Join(s.Linkage, " ") != tc.linkage || s.Ret != tc.ret || s.Name != tc.name || strings.Join(s.Attrs, " ") != tc.attrs {
			t.Errorf("%s: read as linkage %q ret %q name %q attrs %q", tc.text, s.Linkage, s.Ret, s.Name, s.Attrs)
		}
		var ps []string
		for _, p := range s.Params {
			ps = append(ps, p.String())
		}
		if strings.Join(ps, "|") != strings.Join(tc.params, "|") {
			t.Errorf("%s: parameters %q", tc.text, ps)
		}
	}
	for _, bad := range []string{"i64 add(i64 %x)", "i64 @f(i64 %x", "@f()", "i64  @f(i64 %x)"} {
		if _, err := ParseSignature(bad); err == nil {
			t.Errorf("%q: read without error", bad)
		}
	}
}

// TestAttributeGroups: a module prints each definition's and declaration's
// function attributes as an interned group, equal sets as one group.
func TestAttributeGroups(t *testing.T) {
	m := NewModule("t")
	b := NewBuilder(m)
	b.NewFunction("void @a() noinline", "a")
	b.StartBlock("entry")
	b.Emit("ret void")
	b.NewFunction("void @b() noinline", "b")
	b.StartBlock("entry")
	b.Emit("ret void")
	m.AddExtern("ptr @alloc(i64) nounwind")
	m.AddExtern("void @plain()")
	out := m.String()
	for _, want := range []string{
		"declare ptr @alloc(i64) #0\n",
		"declare void @plain()\n",
		"define void @a() #1 {\n",
		"define void @b() #1 {\n",
		"attributes #0 = { nounwind }\n",
		"attributes #1 = { \"no-builtins\" \"probe-stack\"=\"brava_stack_probe\" noinline nounwind uwtable }\n",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in\n%s", want, out)
		}
	}
}

// TestWindowsProbesThroughTheCompilersRoutine (#2700): every Windows
// definition names the compiler's own stack probe, so the code generator
// never calls the platform's __chkstk; an ELF module needs none.
func TestWindowsProbesThroughTheCompilersRoutine(t *testing.T) {
	build := func(triple string) string {
		m := NewModule("t")
		m.Triple = triple
		b := NewBuilder(m)
		b.NewFunction("void @a() noinline", "a")
		b.StartBlock("entry")
		b.Emit("ret void")
		return m.String() + m.defineAttrs("define void @h() {\nentry:\n  ret void\n}\n")
	}
	if out := build("x86_64-pc-windows-msvc"); strings.Count(out, ProbeStackAttr) != 2 {
		t.Errorf("a Windows module: want the probe attribute on both definitions:\n%s", out)
	}
	if out := build("x86_64-unknown-linux-gnu"); strings.Contains(out, "probe-stack") {
		t.Errorf("an ELF module names a probe routine:\n%s", out)
	}
}

// TestMetadataRegistry: one registry numbers every node; a keyed node is
// registered once; a node may name itself.
func TestMetadataRegistry(t *testing.T) {
	var md Metadata
	a := md.Add("!{i32 1}")
	loop := md.Keyed("loop", func(self string) string {
		en := md.Keyed("enable", func(string) string { return `!{!"x", i1 false}` })
		return "distinct !{" + self + ", " + en + "}"
	})
	if again := md.Keyed("loop", nil); again != loop {
		t.Errorf("keyed node registered twice: %s %s", loop, again)
	}
	md.Named("!llvm.ident = !{" + a + "}")
	got := strings.Join(md.Lines(), "\n")
	want := "!llvm.ident = !{!0}\n!0 = !{i32 1}\n!1 = distinct !{!1, !2}\n!2 = !{!\"x\", i1 false}"
	if got != want {
		t.Errorf("registry prints\n%s\nwant\n%s", got, want)
	}
}

func TestPromiseMarks(t *testing.T) {
	m := &Module{Lint: true}
	ib := Mark(facts.Inbounds(facts.L4, facts.Provenance{Param: -1}))
	al := Mark(facts.Align(8, facts.L4, facts.Provenance{Param: -1}))
	ty := Mark(facts.Align(8, facts.Typed, facts.Provenance{Param: -1}))
	gep := "  %p = getelementptr " + ib + " i8, ptr %b, i64 16"
	ld := "  %v = load i64, ptr %p, " + al
	ld2 := "  %w = load i64, ptr %p, " + ty
	if Plain(gep) != "  %p = getelementptr inbounds i8, ptr %b, i64 16" {
		t.Errorf("Plain: %q", Plain(gep))
	}
	if got := m.resolve(gep); got != Plain(gep) {
		t.Errorf("normal: %q", got)
	}
	m.Mode = ModeNone
	if got := m.resolve(gep); got != "  %p = getelementptr i8, ptr %b, i64 16" {
		t.Errorf("none gep: %q", got)
	}
	if got := m.resolve(ld); got != "  %v = load i64, ptr %p" {
		t.Errorf("none load: %q", got)
	}
	if got := m.resolve(ld2); got != "  %w = load i64, ptr %p, align 8" {
		t.Errorf("none keeps a typed alignment: %q", got)
	}
	func() {
		defer func() {
			if recover() == nil {
				t.Error("a promise spelled outside facts was printed")
			}
		}()
		m.resolve("  %q = getelementptr inbounds i8, ptr %b, i64 8")
	}()
	func() {
		defer func() {
			if recover() == nil {
				t.Error("an undef operand was printed")
			}
		}()
		m.resolve("  %a = insertvalue {i1, i64} undef, i1 true, 0")
	}()
}
