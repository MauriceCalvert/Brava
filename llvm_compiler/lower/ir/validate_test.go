package ir

import (
	"strings"
	"testing"

	"bravac/lower/facts"
)

// TestValidator: each rule of validate.go accepts its derivation's shape
// and refuses a line the fact does not cover.
func TestValidator(t *testing.T) {
	inb := Mark(facts.Inbounds(facts.L4, facts.Provenance{}))
	raw := Mark(facts.Inbounds(facts.R1, facts.Provenance{}))
	static := Mark(facts.Inbounds(facts.Typed, facts.Provenance{}))
	al := func(n int) string { return Mark(facts.Align(n, facts.Typed, facts.Provenance{})) }
	nuw := Mark(facts.NoWrapWidened())
	cases := []struct {
		name    string
		runtime bool
		lines   []string
		bad     string // "" = valid; else a substring of the refusal
	}{
		{"L4 gep", false, []string{"  %1 = getelementptr " + inb + " i64, ptr %p, i64 1"}, ""},
		{"inbounds off a gep", false, []string{"  %1 = add " + inb + " i64 %a, 1"}, "off a getelementptr"},
		{"R1 in the runtime", true, []string{"  %1 = getelementptr " + raw + " i8, ptr %p, i64 %n"}, ""},
		{"R1 outside the runtime", false, []string{"  %1 = getelementptr " + raw + " i8, ptr %p, i64 %n"}, "outside the runtime"},
		{"static in a global", false, []string{"  %1 = getelementptr " + static + " i8, ptr @.strh.1, i64 16"}, ""},
		{"static off a global", false, []string{"  %1 = getelementptr " + static + " i8, ptr %p, i64 16"}, "not inside a global"},
		{"typed align", false, []string{"  %1 = load i64, ptr %p, " + al(8)}, ""},
		{"align above the type", false, []string{"  %1 = load i32, ptr %p, " + al(8)}, "above the ABI alignment"},
		{"align off an access", false, []string{"  %1 = alloca i64, " + al(8)}, "off an access"},
		{"wide mul", false, []string{
			"  %a = zext i64 %x to i128", "  %b = zext i64 %y to i128",
			"  %p = mul " + nuw + " i128 %a, %b"}, ""},
		{"carry chain", false, []string{
			"  %a = zext i64 %x to i128", "  %b = zext i64 %y to i128", "  %c = zext i1 %z to i128",
			"  %s = add " + nuw + " i128 %a, %b", "  %t = add " + nuw + " i128 %s, %c"}, ""},
		{"mul of a sum", false, []string{
			"  %a = zext i64 %x to i128", "  %b = zext i64 %y to i128",
			"  %s = add " + nuw + " i128 %a, %b", "  %t = mul " + nuw + " i128 %s, %a"}, "needs 129 bits"},
		{"nuw on an unknown", false, []string{"  %t = add " + nuw + " i128 %s, %c"}, "not known"},
	}
	for _, c := range cases {
		m := &Module{Runtime: c.runtime}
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

// TestValidatorSignatures: the status slot, C1 and acquire rules.
func TestValidatorSignatures(t *testing.T) {
	st := Param{Type: "ptr", Name: "%p6.st", Promises: facts.StatusSlot()}
	loan := Param{Type: "ptr", Promises: facts.MutableLoan(true, 1, nil, 0, 0)}
	cases := []struct {
		name    string
		runtime bool
		sig     Signature
		bad     string
	}{
		{"status slot first", false, Signature{Name: "@f", Ret: "i1", Params: []Param{st}}, ""},
		{"status slot second", false, Signature{Name: "@f", Ret: "i1", Params: []Param{{Type: "i64"}, st}}, "status slot"},
		{"C1 loan", false, Signature{Name: "@f", Ret: "void", Params: []Param{st, loan}}, ""},
		{"C1 in the runtime", true, Signature{Name: "@f", Ret: "void", Params: []Param{st, loan}}, "C1"},
		{"acquire result", false, Signature{Name: "@a", Ret: "ptr", RetPromises: []facts.Promise{facts.AcquireResult()}}, ""},
		{"noalias on a word", false, Signature{Name: "@a", Ret: "i64", RetPromises: []facts.Promise{facts.AcquireResult()}}, "noalias on a i64"},
	}
	for _, c := range cases {
		m := &Module{Runtime: c.runtime}
		err := m.validateSig(c.sig)
		switch {
		case c.bad == "" && err != nil:
			t.Errorf("%s: refused: %v", c.name, err)
		case c.bad != "" && (err == nil || !strings.Contains(err.Error(), c.bad)):
			t.Errorf("%s: want a refusal naming %q, got %v", c.name, c.bad, err)
		}
	}
}

// TestCheckMode: mode `check` asserts an access's alignment and two loans'
// distinct cells before the code that relies on them; other modes do not.
func TestCheckMode(t *testing.T) {
	loan := Param{Type: "ptr", Promises: facts.MutableLoan(true, 1, nil, 0, 0)}
	a, b := loan, loan
	a.Name, b.Name = "%a", "%b"
	fn := &Function{
		Sig: Signature{Name: "@f", Ret: "void", Params: []Param{a, b}},
		Blocks: []*BasicBlock{{Label: "entry", Lines: []string{
			"  %1 = load i64, ptr %a, " + Mark(facts.Align(8, facts.Typed, facts.Provenance{})),
			"  store {i1, ptr} %v, ptr %b, " + Mark(facts.Align(8, facts.Typed, facts.Provenance{})),
			"  %2 = load i64, ptr getelementptr (i8, ptr @g, i64 8), " + Mark(facts.Align(8, facts.Typed, facts.Provenance{})),
			"  %3 = load atomic i64, ptr %a acquire, " + Mark(facts.Align(8, facts.Typed, facts.Provenance{})),
			"  ret void",
		}}},
	}
	m := &Module{Mode: ModeCheck, CheckAlign: "@ca", CheckDistinct: "@cd"}
	blk := fn.Blocks[0]
	var got []string
	for i, ln := range blk.Lines {
		got = append(got, m.checksAt(fn, blk, i, ln)...)
	}
	want := []string{
		"  call void @cd(ptr %a, ptr %b)",
		"  call void @ca(ptr %a, i64 8)",
		"  call void @ca(ptr %b, i64 8)",
		"  call void @ca(ptr %a, i64 8)",
	}
	if strings.Join(got, "\n") != strings.Join(want, "\n") {
		t.Errorf("check mode:\n%s\nwant\n%s", strings.Join(got, "\n"), strings.Join(want, "\n"))
	}
	m.Mode = ModeNormal
	for i, ln := range blk.Lines {
		if c := m.checksAt(fn, blk, i, ln); c != nil {
			t.Errorf("normal mode asserts: %v", c)
		}
	}
}

// TestValidatorCounters: K1's nsw/nuw sit on the increment of a counter in
// a block reached only from the false edge of `icmp eq` on that counter.
func TestValidatorCounters(t *testing.T) {
	nsw, nuw := Mark(facts.NoWrapCounterS()), Mark(facts.NoWrapCounterU())
	loop := func(inc ...string) []*BasicBlock {
		return []*BasicBlock{
			{Label: "entry", Lines: []string{"  br label %head"}},
			{Label: "head", Lines: []string{
				"  %cur = load i64, ptr %c", "  %hi = load i64, ptr %h",
				"  %last = icmp eq i64 %cur, %hi",
				"  br i1 %last, label %end, label %inc"}},
			{Label: "inc", Lines: append(inc, "  br label %head")},
			{Label: "end", Lines: []string{"  ret void"}},
		}
	}
	cases := []struct {
		name string
		blks []*BasicBlock
		bad  string
	}{
		{"guarded nsw", loop("  %nx = add " + nsw + " i64 %cur, 1"), ""},
		{"guarded nuw nsw", loop("  %nx = add " + nsw + " " + nuw + " i64 %cur, 1"), ""},
		{"guarded stepped", loop("  %k1 = add "+nuw+" i64 %cur, 1", "  %nx = add "+nsw+" i64 %other, %s"), ""},
		{"unguarded counter", loop("  %nx = add " + nsw + " i64 %other, 1"), "no increment in block"},
		{"flag off a non-add", loop("  %nx = sub " + nsw + " i64 %cur, 1"), "off an `add`"},
		{"two predecessors", append(loop("  %nx = add "+nsw+" i64 %cur, 1"), &BasicBlock{Label: "x", Lines: []string{"  br label %inc"}}), "predecessors"},
	}
	for _, c := range cases {
		m := &Module{}
		fn := &Function{Sig: Signature{Name: "@f", Ret: "void"}, Blocks: c.blks}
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
