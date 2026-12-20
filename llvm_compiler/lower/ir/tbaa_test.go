package ir

import (
	"strings"
	"testing"

	"bravac/lower/facts"
)

// TestTbaaTree: one root, sibling header and payload types, an access tag
// each, registered once.
func TestTbaaTree(t *testing.T) {
	m := &Module{}
	h, p := m.TbaaTag(TbaaHeader), m.TbaaTag(TbaaPayload)
	if h == p || m.TbaaTag(TbaaHeader) != h {
		t.Fatalf("tags %s %s", h, p)
	}
	text := strings.Join(m.Meta.Lines(), "\n")
	for _, want := range []string{`!{!"Brava TBAA"}`, `!{!"header", !0, i64 0}`, `!{!"payload", !0, i64 0}`, "!{!1, !1, i64 0}"} {
		if !strings.Contains(text, want) {
			t.Errorf("tree lacks %s:\n%s", want, text)
		}
	}
	if m.tbaaRegion(h) != TbaaHeader || m.tbaaRegion(p) != TbaaPayload || m.tbaaRegion("!0") != "" {
		t.Errorf("regions")
	}
}

// TestTbaaValidator: a tag stands only on an access of its region, and
// never in the runtime unit.
func TestTbaaValidator(t *testing.T) {
	mk := func(runtime bool) (*Module, string, string) {
		m := &Module{Runtime: runtime}
		at := facts.Provenance{Param: -1}
		return m, ", " + Mark(facts.TBAA(m.TbaaTag(TbaaHeader), at)), ", " + Mark(facts.TBAA(m.TbaaTag(TbaaPayload), at))
	}
	m, th, tp := mk(false)
	hdr := "  %rc = getelementptr inbounds i8, ptr %v, i64 -8"
	fld := "  %f = getelementptr inbounds %T, ptr %o, i32 0, i32 2"
	cases := []struct {
		name  string
		lines []string
		bad   string
	}{
		{"count load", []string{hdr, "  %c = load atomic i64, ptr %rc monotonic, align 8" + th}, ""},
		{"count update", []string{hdr, "  %o = atomicrmw add ptr %rc, i64 1 monotonic" + th}, ""},
		{"descriptor", []string{"  %d = getelementptr i8, ptr %v, i64 -16", "  %x = load i64, ptr %d" + th}, ""},
		{"field load", []string{fld, "  %x = load ptr, ptr %f" + tp}, ""},
		{"field store", []string{fld, "  store i64 1, ptr %f" + tp}, ""},
		{"header tag on a field", []string{fld, "  %x = load i64, ptr %f" + th}, "no header word"},
		{"payload tag on a header", []string{hdr, "  %x = load i64, ptr %rc" + tp}, "no field"},
		{"payload tag on an element", []string{"  %e = getelementptr inbounds i64, ptr %d, i64 %i", "  %x = load i64, ptr %e" + tp}, "no field"},
		{"unknown address", []string{"  %x = load i64, ptr %q" + tp}, "no field"},
		{"aggregate", []string{fld, "  %x = load %U, ptr %f" + tp}, "first-class"},
		{"off an access", []string{hdr, "  %x = add i64 1, 2" + th}, "off a load"},
	}
	run := func(m *Module, lines []string) (got string) {
		fn := &Function{Sig: Signature{Name: "@f", Ret: "void"}, Blocks: []*BasicBlock{{Label: "entry", Lines: lines}}}
		defer func() {
			if r := recover(); r != nil {
				got = r.(string)
			}
		}()
		m.validateFn(fn)
		return ""
	}
	for _, c := range cases {
		got := run(m, c.lines)
		switch {
		case c.bad == "" && got != "":
			t.Errorf("%s: refused: %s", c.name, got)
		case c.bad != "" && !strings.Contains(got, c.bad):
			t.Errorf("%s: want a refusal naming %q, got %q", c.name, c.bad, got)
		}
	}
	rt, rth, _ := mk(true)
	if got := run(rt, []string{hdr, "  %c = load i64, ptr %rc" + rth}); !strings.Contains(got, "runtime unit") {
		t.Errorf("runtime unit: %q", got)
	}
	// a tag of no module tag: an empty node reference
	m.Meta.Keyed("empty", func(string) string { return "!{}" })
	bogus := ", " + Mark(facts.TBAA("!99", facts.Provenance{Param: -1}))
	if got := run(m, []string{hdr, "  %c = load i64, ptr %rc" + bogus}); !strings.Contains(got, "no access tag") {
		t.Errorf("bogus tag: %q", got)
	}
}

// TestTbaaModes: mode normal spells the tag; mode none drops it with its
// comma; a text body is validated like a built function.
func TestTbaaModes(t *testing.T) {
	for _, c := range []struct {
		mode Mode
		want string
	}{
		{ModeNormal, "  %o = atomicrmw add ptr %rc, i64 1 monotonic, !tbaa !2"},
		{ModeCheck, "  %o = atomicrmw add ptr %rc, i64 1 monotonic, !tbaa !2"},
		{ModeNone, "  %o = atomicrmw add ptr %rc, i64 1 monotonic"},
	} {
		m := &Module{Mode: c.mode}
		th := ", " + Mark(facts.TBAA(m.TbaaTag(TbaaHeader), facts.Provenance{Param: -1}))
		if got := m.resolve("  %o = atomicrmw add ptr %rc, i64 1 monotonic" + th); got != c.want {
			t.Errorf("%v: %q, want %q", c.mode, got, c.want)
		}
	}
	m := &Module{Lint: true}
	th := ", " + Mark(facts.TBAA(m.TbaaTag(TbaaHeader), facts.Provenance{Param: -1}))
	m.AddGlobal("define internal void @g(ptr %v) {\nentry:\n  %f = getelementptr %T, ptr %v, i32 0, i32 1\n  %c = load i64, ptr %f" + th + "\n  ret void\n}")
	got := ""
	func() {
		defer func() {
			if r := recover(); r != nil {
				got = r.(string)
			}
		}()
		_ = m.String()
	}()
	if !strings.Contains(got, "no header word") {
		t.Errorf("text body: %q", got)
	}
}

// TestTbaaSeqSlot (F7b): seq and slot sit under payload, rest on L6, and
// stand only on a seq's words or a slot of its width.
func TestTbaaSeqSlot(t *testing.T) {
	m := &Module{}
	at := facts.Provenance{Param: -1}
	ts := ", " + Mark(facts.TBAASeq(m.TbaaTag(TbaaSeq), at))
	tl := ", " + Mark(facts.TBAASeq(m.TbaaTag(TbaaSlot), at))
	tree := strings.Join(m.Meta.Lines(), "\n")
	payload, _ := m.Meta.Lookup("tbaa.type." + TbaaPayload)
	for _, r := range []string{TbaaSeq, TbaaSlot} {
		want := `!{!"` + r + `", ` + payload + `, i64 0}`
		if !strings.Contains(tree, want) {
			t.Errorf("%s is not under payload:\n%s", r, tree)
		}
	}
	wrongFact := ", " + Mark(facts.TBAA(m.TbaaTag(TbaaSlot), at))
	length := "  %lp = getelementptr inbounds i8, ptr %s, i64 0"
	data := "  %dp = getelementptr inbounds i8, ptr %s, i64 16"
	slot := "  %sp = getelementptr inbounds i16, ptr %d, i64 %i"
	cases := []struct {
		name  string
		lines []string
		bad   string
	}{
		{"length", []string{length, "  %n = load i64, ptr %lp, align 8" + ts}, ""},
		{"data", []string{data, "  %d = load ptr, ptr %dp, align 8" + ts}, ""},
		{"slot load", []string{slot, "  %v = load i16, ptr %sp, align 2" + tl}, ""},
		{"slot store", []string{slot, "  store i16 %t, ptr %sp, align 2" + tl}, ""},
		{"seq word at 24", []string{"  %x = getelementptr i8, ptr %s, i64 24", "  %n = load i64, ptr %x" + ts}, "no word of a seq"},
		{"seq tag on a byte", []string{length, "  %n = load i8, ptr %lp" + ts}, "not a word"},
		{"slot of another width", []string{slot, "  %v = load i64, ptr %sp" + tl}, "through a slot of i16"},
		{"slot tag on a seq word", []string{length, "  %n = load i64, ptr %lp" + tl}, "through a slot of i8"},
		{"slot tag on a field", []string{"  %f = getelementptr %T, ptr %o, i32 0, i32 1", "  %n = load i64, ptr %f" + tl}, "no slot"},
		{"slot on L4", []string{slot, "  %v = load i16, ptr %sp" + wrongFact}, "resting on L4"},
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
}
