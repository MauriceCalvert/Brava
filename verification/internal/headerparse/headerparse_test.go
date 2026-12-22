package headerparse

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func write(t *testing.T, body string) string {
	t.Helper()
	dir := t.TempDir()
	p := filepath.Join(dir, "t.brava")
	if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

func TestParseHappy(t *testing.T) {
	p := write(t, `#@test_id: T-01-COMMENT-1-pos
#@spec: R-01-COMMENT-1
#@kind: rule
#@category: normal
#@layer: core
#@mode: compile-only
#@expect: compile-pass

package Probe is
end Probe
`)
	h, err := ParseFile(p)
	if err != nil {
		t.Fatal(err)
	}
	if len(h.Directives) != 7 {
		t.Fatalf("want 7 directives, got %d", len(h.Directives))
	}
	if errs := h.Validate(); len(errs) != 0 {
		t.Fatalf("unexpected validation errors: %v", errs)
	}
	if got := h.SpecIDs(); len(got) != 1 || got[0] != "R-01-COMMENT-1" {
		t.Fatalf("SpecIDs = %v", got)
	}
}

func TestParseMultipleSpecIDs(t *testing.T) {
	p := write(t, `#@test_id: T-01-X
#@spec: R-01-COMMENT-1, R-01-COMMENT-3
#@spec: C-7-1
#@kind: rule
#@category: normal
#@layer: core
#@mode: compile-only
#@expect: compile-pass
`)
	h, err := ParseFile(p)
	if err != nil {
		t.Fatal(err)
	}
	ids := h.SpecIDs()
	want := []string{"R-01-COMMENT-1", "R-01-COMMENT-3", "C-7-1"}
	if strings.Join(ids, ",") != strings.Join(want, ",") {
		t.Fatalf("SpecIDs = %v, want %v", ids, want)
	}
}

func TestParseMissingColon(t *testing.T) {
	p := write(t, "#@broken no colon\n")
	if _, err := ParseFile(p); err == nil {
		t.Fatal("expected error on missing colon")
	}
}

func TestValidateMissingRequired(t *testing.T) {
	p := write(t, `#@test_id: T-1
#@kind: rule
`)
	h, _ := ParseFile(p)
	errs := h.Validate()
	if len(errs) == 0 {
		t.Fatal("expected missing-required errors")
	}
	joined := errorsString(errs)
	for _, key := range []string{"spec", "category", "layer", "mode", "expect"} {
		if !strings.Contains(joined, "missing required header \""+key+"\"") {
			t.Errorf("missing report for %q: %s", key, joined)
		}
	}
}

func TestValidateBadEnums(t *testing.T) {
	p := write(t, `#@test_id: T-1
#@spec: R-01-X-1
#@kind: bogus
#@category: weird
#@layer: nowhere
#@mode: nonsense
#@expect: maybe
`)
	h, _ := ParseFile(p)
	errs := h.Validate()
	joined := errorsString(errs)
	for _, want := range []string{
		`kind="bogus"`, `category="weird"`, `layer="nowhere"`,
		`mode="nonsense"`, `expect="maybe"`,
	} {
		if !strings.Contains(joined, want) {
			t.Errorf("missing %s in %s", want, joined)
		}
	}
}

func TestValidateModeExpectCrossConstraints(t *testing.T) {
	// compile-only with expect=run-pass is illegal.
	p := write(t, `#@test_id: T-1
#@spec: R-01-X-1
#@kind: rule
#@category: normal
#@layer: core
#@mode: compile-only
#@expect: run-pass
`)
	h, _ := ParseFile(p)
	errs := h.Validate()
	if !strings.Contains(errorsString(errs), "mode=compile-only requires expect=compile-pass") {
		t.Fatalf("missing cross-constraint error: %v", errs)
	}
}

func TestValidateCompileFailNeedsDiagnostic(t *testing.T) {
	p := write(t, `#@test_id: T-1
#@spec: R-01-X-1
#@kind: rule
#@category: robust
#@layer: core
#@mode: compile-only
#@expect: compile-fail
`)
	h, _ := ParseFile(p)
	errs := h.Validate()
	if !strings.Contains(errorsString(errs), "expect=compile-fail requires at least one expect-diagnostic") {
		t.Fatalf("missing diag-required error: %v", errs)
	}
}

func TestValidateIRModeNeedsIRExpectation(t *testing.T) {
	p := write(t, `#@test_id: T-1
#@spec: R-01-X-1
#@kind: rule
#@category: normal
#@layer: core
#@mode: compile-and-check-ir
#@expect: compile-pass
`)
	h, _ := ParseFile(p)
	errs := h.Validate()
	if !strings.Contains(errorsString(errs), "mode=compile-and-check-ir requires at least one expect-ir-contains or expect-ir-not") {
		t.Fatalf("missing ir-expect-required error: %v", errs)
	}
}

func TestValidateRunFailNeedsPanicOrExit(t *testing.T) {
	p := write(t, `#@test_id: T-1
#@spec: R-01-X-1
#@kind: rule
#@category: robust
#@layer: core
#@mode: compile-and-run
#@expect: run-fail
`)
	h, _ := ParseFile(p)
	errs := h.Validate()
	if !strings.Contains(errorsString(errs), "expect=run-fail requires expect-panic or expect-exit") {
		t.Fatalf("missing run-fail-expectation error: %v", errs)
	}
}

func TestValidateBadSpecID(t *testing.T) {
	p := write(t, `#@test_id: T-1
#@spec: not-a-real-id
#@kind: rule
#@category: normal
#@layer: core
#@mode: compile-only
#@expect: compile-pass
`)
	h, _ := ParseFile(p)
	errs := h.Validate()
	if !strings.Contains(errorsString(errs), `spec="not-a-real-id"`) {
		t.Fatalf("missing bad-spec-id error: %v", errs)
	}
}

func errorsString(errs []error) string {
	parts := make([]string, len(errs))
	for i, e := range errs {
		parts[i] = e.Error()
	}
	return strings.Join(parts, "\n")
}

// Finding #607: the position written as `@ L:C` must be parsed, not
// dropped; malformed values are rejected.
func TestParseExpectDiagnostic(t *testing.T) {
	cases := []struct {
		in        string
		code      string
		line, col int
		bad       bool
	}{
		{in: "E_RANGE", code: "E_RANGE"},
		{in: "E_RANGE @ 7:12", code: "E_RANGE", line: 7, col: 12},
		{in: "E_RANGE@7:12", code: "E_RANGE", line: 7, col: 12},
		{in: "E_RANGE at 7:12", code: "E_RANGE", line: 7, col: 12},
		{in: "E_RANGE @ 7", code: "E_RANGE", line: 7},
		{in: "E0011 @ 3:1", code: "E0011", line: 3, col: 1},
		{in: "E_RANGE @ 7:", bad: true},
		{in: "E_RANGE @ L:C", bad: true},
		{in: "E_RANGE 7:12", bad: true},
		{in: "E_RANGE @ 0:1", bad: true},
		{in: "E_RANGE @ 1:0", bad: true},
		{in: "E_RANGE because reasons", bad: true},
		{in: "e_range", bad: true},
	}
	for _, c := range cases {
		d, err := ParseExpectDiagnostic(c.in)
		if c.bad {
			if err == nil {
				t.Errorf("%q: want error, got %+v", c.in, d)
			}
			continue
		}
		if err != nil {
			t.Errorf("%q: unexpected error %v", c.in, err)
			continue
		}
		if d.Code != c.code || d.Line != c.line || d.Col != c.col {
			t.Errorf("%q: got %+v, want %s %d:%d", c.in, d, c.code, c.line, c.col)
		}
	}
}

func TestValidateRejectsMalformedAndUncheckedExpectations(t *testing.T) {
	p := write(t, `#@test_id: T-1
#@spec: R-01-X-1
#@kind: rule
#@category: normal
#@layer: core
#@mode: compile-and-run
#@expect: run-pass
#@expect-diagnostic: E_RANGE @ 3
#@expect-panic: boom
#@expect-exit: zero
`)
	h, _ := ParseFile(p)
	got := errorsString(h.Validate())
	for _, want := range []string{
		"expect-diagnostic is not checked for mode=compile-and-run expect=run-pass",
		"expect-panic is not checked",
		`expect-exit="zero" is not an integer`,
	} {
		if !strings.Contains(got, want) {
			t.Errorf("missing %q in %s", want, got)
		}
	}
	p = write(t, `#@test_id: T-1
#@spec: R-01-X-1
#@kind: rule
#@category: robust
#@layer: core
#@mode: compile-only
#@expect: compile-fail
#@expect-diagnostic: E_RANGE at line 3
`)
	h, _ = ParseFile(p)
	if got := errorsString(h.Validate()); !strings.Contains(got, "want CODE, CODE @ LINE or CODE @ LINE:COL") {
		t.Errorf("malformed position not rejected: %s", got)
	}
}

// finding #2068: `#@env: NAME=value` is a known directive, repeatable, and
// keeps its value as written (the first `=` is the runner's to split).
func TestEnvDirective(t *testing.T) {
	p := write(t, `#@test_id: T-01-COMMENT-1-env
#@spec: R-01-COMMENT-1
#@kind: rule
#@category: normal
#@layer: core
#@mode: compile-only
#@expect: compile-pass
#@env: LC_ALL=fr-CH.UTF-8
#@env: LANG=

package Probe is
end Probe
`)
	h, err := ParseFile(p)
	if err != nil {
		t.Fatal(err)
	}
	var values []string
	for _, d := range h.Directives {
		if d.Key == "env" {
			values = append(values, d.Value)
		}
	}
	if len(values) != 2 || values[0] != "LC_ALL=fr-CH.UTF-8" || values[1] != "LANG=" {
		t.Fatalf("env directives = %q", values)
	}
}

// Real-programs plan R0: a program header cites no rule, and its file
// directives name files beside the test.
func TestProgramHeader(t *testing.T) {
	base := `#@test_id: P-awfy-sieve
#@kind: program
#@category: normal
#@layer: programs
#@mode: compile-and-run
#@expect: run-pass
`
	cases := []struct {
		name, extra, wantErr string
	}{
		{"ok", "#@expect-stdout-file: expected.stdout\n#@stdin-file: input.txt\n", ""},
		{"dir", "#@expect-stdout-file: ../expected.stdout\n", "not a file name beside the test"},
		{"slash", "#@stdin-file: data/input.txt\n", "not a file name beside the test"},
		{"both", "#@expect-stdout-file: expected.stdout\n#@expect-stdout: x\n", "use one"},
		{"twice", "#@expect-stdout-file: a\n#@expect-stdout-file: b\n", "at most one"},
	}
	for _, c := range cases {
		h, err := ParseFile(write(t, base+c.extra))
		if err != nil {
			t.Fatal(err)
		}
		errs := h.Validate()
		if c.wantErr == "" {
			if len(errs) != 0 {
				t.Errorf("%s: unexpected errors %v", c.name, errs)
			}
			continue
		}
		found := false
		for _, e := range errs {
			if strings.Contains(e.Error(), c.wantErr) {
				found = true
			}
		}
		if !found {
			t.Errorf("%s: want error containing %q, got %v", c.name, c.wantErr, errs)
		}
	}
	// kind=program outside the programs layer, and a rule test without spec.
	h, _ := ParseFile(write(t, strings.Replace(base, "layer: programs", "layer: core", 1)))
	if errs := h.Validate(); len(errs) == 0 {
		t.Error("kind=program in layer core accepted")
	}
	h, _ = ParseFile(write(t, strings.Replace(base, "kind: program", "kind: rule", 1)))
	if errs := h.Validate(); len(errs) == 0 {
		t.Error("kind=rule without spec accepted")
	}
}

// `#@alloc-count: <n> <Type>`: a count then a type name (which may hold
// spaces), repeatable once per type, checked only for a run-pass run.
func TestAllocCountDirective(t *testing.T) {
	a, err := ParseAllocCount("2 Map(Key, Score)")
	if err != nil || a.N != 2 || a.Type != "Map(Key, Score)" {
		t.Fatalf("ParseAllocCount = %+v, %v", a, err)
	}
	for _, bad := range []string{"", "3", "List(Score)", "-1 List(Score)", "x List(Score)"} {
		if _, err := ParseAllocCount(bad); err == nil {
			t.Errorf("ParseAllocCount(%q) accepted", bad)
		}
	}
	p := write(t, `#@test_id: T-1
#@spec: R-00-MUTABLE-18
#@kind: rule
#@category: normal
#@layer: core
#@mode: compile-and-run
#@expect: run-pass
#@alloc-count: 1 List(Score)
#@alloc-count: 0 Holder
`)
	h, _ := ParseFile(p)
	if errs := h.Validate(); len(errs) != 0 {
		t.Fatalf("valid alloc-count rejected: %v", errs)
	}
	p = write(t, `#@test_id: T-1
#@spec: R-00-MUTABLE-18
#@kind: rule
#@category: normal
#@layer: core
#@mode: compile-and-run
#@expect: run-fail
#@expect-exit: 1
#@alloc-count: 1 List(Score)
#@alloc-count: 2 List(Score)
#@alloc-count: many List(Score)
`)
	h, _ = ParseFile(p)
	got := errorsString(h.Validate())
	for _, want := range []string{
		"alloc-count is not checked for mode=compile-and-run expect=run-fail",
		"alloc-count for List(Score) given twice",
		`"many" is not a count`,
	} {
		if !strings.Contains(got, want) {
			t.Errorf("missing %q in %s", want, got)
		}
	}
}

// TestValidateExpectImageNot: `expect-image-not` names a symbol (brava_...),
// and only a compile-and-run fixture that passes may carry it (the runner
// checks it there and nowhere else).
func TestValidateExpectImageNot(t *testing.T) {
	head := `#@test_id: T-1
#@spec: R-14-REACH-1
#@kind: rule
#@category: normal
#@layer: core
`
	for _, c := range []struct {
		name, tail, want string // want: "" valid, else a substring of the error
	}{
		{"valid", "#@mode: compile-and-run\n#@expect: run-pass\n#@expect-image-not: brava_Math_cos\n", ""},
		{"not a symbol", "#@mode: compile-and-run\n#@expect: run-pass\n#@expect-image-not: Math.cos\n", "is not a symbol"},
		{"blank in the name", "#@mode: compile-and-run\n#@expect: run-pass\n#@expect-image-not: brava_a b\n", "is not a symbol"},
		{"compile only", "#@mode: compile-only\n#@expect: compile-pass\n#@expect-image-not: brava_Math_cos\n", "expect-image-not"},
		{"run fail", "#@mode: compile-and-run\n#@expect: run-fail\n#@expect-exit: 1\n#@expect-image-not: brava_Math_cos\n", "expect-image-not"},
	} {
		t.Run(c.name, func(t *testing.T) {
			h, err := ParseFile(write(t, head+c.tail))
			if err != nil {
				t.Fatal(err)
			}
			got := errorsString(h.Validate())
			if c.want == "" && got != "" || c.want != "" && !strings.Contains(got, c.want) {
				t.Errorf("errors %q, want %q", got, c.want)
			}
		})
	}
}
