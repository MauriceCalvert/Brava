package diag

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestSeverityString(t *testing.T) {
	cases := []struct {
		s    Severity
		want string
	}{
		{Warning, "warning"},
		{Error, "error"},
		{Severity(99), "severity(99)"},
	}
	for _, c := range cases {
		if got := c.s.String(); got != c.want {
			t.Errorf("Severity(%d).String() = %q, want %q", c.s, got, c.want)
		}
	}
}

func TestHasErrors(t *testing.T) {
	if HasErrors(nil) {
		t.Errorf("HasErrors(nil) = true, want false")
	}
	if HasErrors([]Diagnostic{{Severity: Warning}}) {
		t.Errorf("HasErrors(warning-only) = true, want false")
	}
	if !HasErrors([]Diagnostic{{Severity: Warning}, {Severity: Error}}) {
		t.Errorf("HasErrors(mix) = false, want true")
	}
}

func TestLineCol(t *testing.T) {
	src := []byte("abc\ndef\n\nghi")
	cases := []struct {
		off, line, col int
	}{
		{-1, 1, 1},   // negative clamps
		{0, 1, 1},    // start of file
		{2, 1, 3},    // middle of first line
		{3, 1, 4},    // newline char
		{4, 2, 1},    // start of second line
		{8, 3, 1},    // empty third line
		{9, 4, 1},    // start of fourth line
		{12, 4, 4},   // end of file
		{1000, 4, 4}, // past end clamps
	}
	for _, c := range cases {
		line, col := LineCol(src, c.off)
		if line != c.line || col != c.col {
			t.Errorf("LineCol(off=%d) = (%d,%d), want (%d,%d)",
				c.off, line, col, c.line, c.col)
		}
	}
}

func TestDiagnosticError(t *testing.T) {
	src := []byte("hello\nworld\n")
	d := Diagnostic{
		File:     "foo.brava",
		Span:     Span{Start: 6, End: 11},
		Severity: Error,
		Code:     "E0001",
		Message:  "boom",
	}
	got := d.Error(src)
	want := "foo.brava:2:1: error E0001: boom"
	if got != want {
		t.Errorf("Error(src):\n got=%q\nwant=%q", got, want)
	}
	// nil source uses the offset form
	got2 := d.Error(nil)
	want2 := "foo.brava@6: error E0001: boom"
	if got2 != want2 {
		t.Errorf("Error(nil):\n got=%q\nwant=%q", got2, want2)
	}
	// empty file becomes <input>
	d2 := Diagnostic{Severity: Warning, Code: "W0001", Message: "meh"}
	if got := d2.Error(nil); !strings.HasPrefix(got, "<input>@0: warning W0001: meh") {
		t.Errorf("empty-file form: %q", got)
	}
}

func TestSortAndReport(t *testing.T) {
	src := []byte("aaa\nbbb\n")
	diags := []Diagnostic{
		{File: "b.brava", Span: Span{Start: 0}, Severity: Error, Code: "E0002", Message: "two"},
		{File: "a.brava", Span: Span{Start: 4}, Severity: Error, Code: "E0001", Message: "one"},
		{File: "a.brava", Span: Span{Start: 0}, Severity: Warning, Code: "W0001", Message: "warn"},
		{File: "a.brava", Span: Span{Start: 0}, Severity: Error, Code: "E0000", Message: "zero"},
	}
	Sort(diags)
	// Expected order: a.brava@0/E0000, a.brava@0/W0001, a.brava@4/E0001, b.brava@0/E0002
	wantCodes := []string{"E0000", "W0001", "E0001", "E0002"}
	for i, d := range diags {
		if d.Code != wantCodes[i] {
			t.Errorf("sort[%d].Code = %q, want %q", i, d.Code, wantCodes[i])
		}
	}
	// Report uses the *given* src for line/col, even though diags reference
	// different files. We only check that Report joins lines and includes
	// every code.
	got := Report(diags, src)
	for _, code := range wantCodes {
		if !strings.Contains(got, code) {
			t.Errorf("Report missing %q:\n%s", code, got)
		}
	}
	if strings.Count(got, "\n") != len(diags)-1 {
		t.Errorf("Report newline count = %d, want %d", strings.Count(got, "\n"), len(diags)-1)
	}
}

func TestNoSpan(t *testing.T) {
	if NoSpan != (Span{}) {
		t.Errorf("NoSpan should be the zero value")
	}
}

// Finding #607: Report with nil src resolves line:col from each
// diagnostic's file, falling back to the offset form when unreadable.
func TestReportNilSrcReadsFile(t *testing.T) {
	p := filepath.Join(t.TempDir(), "x.brava")
	if err := os.WriteFile(p, []byte("aaa\nbbbb\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	diags := []Diagnostic{
		{File: p, Span: Span{Start: 6}, Severity: Error, Code: "E_TYPE", Message: "m"},
		{File: p + ".missing", Span: Span{Start: 6}, Severity: Error, Code: "E_TYPE", Message: "m"},
	}
	got := Report(diags, nil)
	if !strings.Contains(got, p+":2:3: error E_TYPE: m") {
		t.Errorf("line:col not resolved:\n%s", got)
	}
	if !strings.Contains(got, p+".missing@6: error E_TYPE: m") {
		t.Errorf("unreadable file should keep offset form:\n%s", got)
	}
}
