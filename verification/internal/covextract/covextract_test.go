package covextract

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"brava/verification/internal/specextract"
)

func TestComputeBasic(t *testing.T) {
	tags := []specextract.Tag{
		{ID: "R-01-A-1", Kind: specextract.KindRule, Category: "normal", SourcePath: "docs/spec/01.md", SourceLine: 10},
		{ID: "R-01-B-1", Kind: specextract.KindRule, Category: "robust", Diagnostic: "E_FOO", SourcePath: "docs/spec/01.md", SourceLine: 20},
		{ID: "R-02-C-1", Kind: specextract.KindRule, Category: "normal", SourcePath: "docs/spec/02.md", SourceLine: 5},
		{ID: "C-7-1", Kind: specextract.KindClaim, Category: "structural", SourcePath: "docs/safety/claims.md", SourceLine: 99},
	}
	refs := []TestRef{
		{TestID: "T-A", Path: "tests/core/01/a.brava", Layer: "core", SpecIDs: []string{"R-01-A-1"}},
		// covers the robust rule with the correct diagnostic:
		{TestID: "T-B", Path: "tests/core/01/b.brava", Layer: "core", SpecIDs: []string{"R-01-B-1"}, Diagnostic: []string{"E_FOO"}},
		// cites the claim:
		{TestID: "T-claim", Path: "tests/core/claims/c.brava", Layer: "core", SpecIDs: []string{"C-7-1"}},
		// R-02-C-1 deliberately uncovered.
	}

	trace, cov, perRule, perDiag := Compute(tags, refs, []string{"E_FOO", "E_DEAD"})

	// Trace: three rows.
	if len(trace) != 3 {
		t.Fatalf("trace rows = %d, want 3: %+v", len(trace), trace)
	}

	// Coverage summary.
	if cov.Rules.Total != 3 || cov.Rules.Covered != 2 || cov.Rules.Uncovered != 1 {
		t.Errorf("rules dim = %+v, want total=3 covered=2 uncovered=1", cov.Rules)
	}
	if cov.Claims.Total != 1 || cov.Claims.Covered != 1 {
		t.Errorf("claims dim = %+v, want total=1 covered=1", cov.Claims)
	}
	if cov.Diagnostics.Total != 2 || cov.Diagnostics.Covered != 1 || cov.Diagnostics.Uncovered != 1 {
		t.Errorf("diag dim = %+v, want total=2 covered=1 uncovered=1", cov.Diagnostics)
	}

	// Per-rule status check: R-01-B-1 covered (right diagnostic), R-02-C-1 uncovered.
	gotStatus := map[string]string{}
	for _, r := range perRule {
		gotStatus[r.ID] = r.Status
	}
	wantStatus := map[string]string{
		"R-01-A-1": "covered",
		"R-01-B-1": "covered",
		"R-02-C-1": "uncovered",
		"C-7-1":    "covered",
	}
	for k, v := range wantStatus {
		if gotStatus[k] != v {
			t.Errorf("rule %s status = %q, want %q", k, gotStatus[k], v)
		}
	}

	// Per-diagnostic: E_FOO covered, E_DEAD uncovered.
	gotDiag := map[string]string{}
	for _, d := range perDiag {
		gotDiag[d.Code] = d.Status
	}
	if gotDiag["E_FOO"] != "covered" || gotDiag["E_DEAD"] != "uncovered" {
		t.Errorf("diag statuses = %v", gotDiag)
	}
}

func TestRobustRuleWithoutMatchingDiagnosticIsPartial(t *testing.T) {
	tags := []specextract.Tag{
		{ID: "R-01-X-1", Kind: specextract.KindRule, Category: "robust", Diagnostic: "E_EXPECTED"},
	}
	refs := []TestRef{
		// Cites the rule but expects the wrong diagnostic.
		{TestID: "T-wrong", Path: "p.brava", Layer: "core", SpecIDs: []string{"R-01-X-1"}, Diagnostic: []string{"E_OTHER"}},
	}
	_, cov, perRule, _ := Compute(tags, refs, nil)
	if cov.Rules.Partial != 1 || cov.Rules.Covered != 0 {
		t.Errorf("expected partial=1 covered=0, got %+v", cov.Rules)
	}
	if perRule[0].Status != "partial" {
		t.Errorf("status = %q, want partial", perRule[0].Status)
	}
	if !strings.Contains(perRule[0].Reason, "E_EXPECTED") {
		t.Errorf("reason missing expected code: %q", perRule[0].Reason)
	}
}

func TestWriteTraceCSV(t *testing.T) {
	trace := Trace{
		{RuleID: "R-02-A-1", TestID: "T-2", TestPath: "p2.brava", RuleCategory: "normal", Layer: "core"},
		{RuleID: "R-01-A-1", TestID: "T-1", TestPath: "p1.brava", RuleCategory: "robust", Layer: "core"},
	}
	dir := t.TempDir()
	p := filepath.Join(dir, "trace.csv")
	if err := WriteTraceCSV(p, trace); err != nil {
		t.Fatal(err)
	}
	body, _ := os.ReadFile(p)
	want := "rule_id,test_id,test_path,category,layer\n" +
		"R-01-A-1,T-1,p1.brava,robust,core\n" +
		"R-02-A-1,T-2,p2.brava,normal,core\n"
	if string(body) != want {
		t.Fatalf("body =\n%q\nwant\n%q", body, want)
	}
}

func TestLoadDiagnosticCatalogue(t *testing.T) {
	dir := t.TempDir()
	p := filepath.Join(dir, "diagnostic_codes.md")
	body := "# header\n\n### E_FOO\n\nsome text\n\n### E_BAR\n\n### not_a_code\n\n### E_BAZ\n"
	os.WriteFile(p, []byte(body), 0o644)
	got, err := LoadDiagnosticCatalogue(p)
	if err != nil {
		t.Fatal(err)
	}
	want := []string{"E_BAR", "E_BAZ", "E_FOO"}
	if strings.Join(got, ",") != strings.Join(want, ",") {
		t.Fatalf("got %v, want %v", got, want)
	}
}

func TestWriteCoverageJSON(t *testing.T) {
	cov := Coverage{Rules: DimensionStatus{Covered: 1, Total: 1}}
	dir := t.TempDir()
	p := filepath.Join(dir, "coverage.json")
	if err := WriteCoverageJSON(p, cov, "2026-05-11T00:00:00Z"); err != nil {
		t.Fatal(err)
	}
	body, _ := os.ReadFile(p)
	s := string(body)
	if !strings.Contains(s, `"covered": 1`) || !strings.Contains(s, `"version": 1`) {
		t.Fatalf("unexpected: %s", s)
	}
}
