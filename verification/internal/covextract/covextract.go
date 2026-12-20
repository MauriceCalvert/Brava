// Package covextract joins the spec/claims tag set with the test
// corpus's @spec: headers and computes the coverage artefacts named in
// testing_strategy.md §10:
//
//   - trace.csv          — one row per (rule, test) pair
//   - coverage.json      — per-dimension summary (rules, claims,
//     diagnostics, with grammar/type_rules/
//     structural reserved for later steps)
//   - coverage_rules.json
//   - coverage_claims.json
//   - coverage_diagnostics.json
//
// All inputs are passed in directly; this package does no I/O against
// the spec or the corpus itself — its callers (specextract, the runner
// header walker) own that. covextract is the pure join + projection.
package covextract

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"

	"brava/verification/internal/specextract"
)

// TestRef is the subset of a test's header that covextract needs.
type TestRef struct {
	TestID     string   // from @test_id:
	Path       string   // repo-relative, forward slashes
	Layer      string   // @layer:
	Category   string   // @category: (test's own category, not the rule's)
	SpecIDs    []string // ids from @spec:, comma-split, may include R-* and C-*
	Diagnostic []string // codes from @expect-diagnostic: (and @expect-only:)
}

// TraceRow is one (rule, test) pair.
type TraceRow struct {
	RuleID       string `json:"rule_id"`
	TestID       string `json:"test_id"`
	TestPath     string `json:"test_path"`
	RuleCategory string `json:"rule_category"` // category from the rule tag
	Layer        string `json:"layer"`         // test's layer
}

// Trace is the full list of (rule, test) pairs. The list excludes
// rules with zero tests; uncovered rules are tracked separately via
// Coverage.
type Trace []TraceRow

// DimensionStatus is the covered/partial/uncovered triple per dimension.
type DimensionStatus struct {
	Covered   int `json:"covered"`
	Partial   int `json:"partial"`
	Uncovered int `json:"uncovered"`
	Total     int `json:"total"`
}

// Coverage is the §10 schema. Grammar / TypeRules / Structural are
// kept in the wire shape but populated by later rollout steps.
type Coverage struct {
	Rules       DimensionStatus `json:"rules"`
	Grammar     DimensionStatus `json:"grammar"`
	Diagnostics DimensionStatus `json:"diagnostics"`
	TypeRules   DimensionStatus `json:"type_rules"`
	Claims      DimensionStatus `json:"claims"`
	Structural  struct {
		LinesPct float64 `json:"lines_pct"`
		MCDCPct  float64 `json:"mcdc_pct"`
	} `json:"structural"`
}

// PerRuleStatus is the drill-down record for coverage_rules.json.
type PerRuleStatus struct {
	ID         string   `json:"id"`
	Kind       string   `json:"kind"`
	Category   string   `json:"category"`
	Diagnostic string   `json:"diagnostic,omitempty"`
	SourcePath string   `json:"source_path"`
	SourceLine int      `json:"source_line"`
	Tests      []string `json:"tests"`            // test IDs
	Status     string   `json:"status"`           // covered | partial | uncovered
	Reason     string   `json:"reason,omitempty"` // why partial / uncovered
}

// PerDiagnosticStatus is the drill-down record for coverage_diagnostics.json.
type PerDiagnosticStatus struct {
	Code   string   `json:"code"`
	Status string   `json:"status"`          // covered | uncovered
	Rules  []string `json:"rules,omitempty"` // rules that name this code
	Tests  []string `json:"tests,omitempty"` // tests whose expect-diagnostic mentions it
}

// Compute joins tags with refs and returns the trace + the per-dimension
// summary + the per-rule and per-diagnostic drill-downs. Catalogue is
// the list of every diagnostic code expected to exist (read from
// verification/diagnostic_codes.md by the caller). If catalogue is
// empty, diagnostics-dimension counts derive from rules.json alone.
func Compute(tags []specextract.Tag, refs []TestRef, catalogue []string) (Trace, Coverage, []PerRuleStatus, []PerDiagnosticStatus) {
	// Index tests by the rule IDs they cite.
	testsByID := map[string][]TestRef{}
	for _, r := range refs {
		for _, id := range r.SpecIDs {
			testsByID[id] = append(testsByID[id], r)
		}
	}

	// Trace rows + per-rule status.
	var trace Trace
	var perRule []PerRuleStatus
	var rules, claims DimensionStatus
	for _, tag := range tags {
		tests := testsByID[tag.ID]
		status := PerRuleStatus{
			ID:         tag.ID,
			Kind:       string(tag.Kind),
			Category:   tag.Category,
			Diagnostic: tag.Diagnostic,
			SourcePath: tag.SourcePath,
			SourceLine: tag.SourceLine,
		}
		switch {
		case len(tests) == 0:
			status.Status = "uncovered"
			status.Reason = "no test cites this rule"
		default:
			// Partial-vs-covered policy: a robust rule needs ≥1 test
			// that expects the named diagnostic; a normal rule needs
			// ≥1 positive (compile-pass or run-pass) test. Otherwise
			// it's partial.
			covered, reason := evaluateCoverage(tag, tests)
			if covered {
				status.Status = "covered"
			} else {
				status.Status = "partial"
				status.Reason = reason
			}
			for _, tr := range tests {
				trace = append(trace, TraceRow{
					RuleID:       tag.ID,
					TestID:       tr.TestID,
					TestPath:     tr.Path,
					RuleCategory: tag.Category,
					Layer:        tr.Layer,
				})
			}
			status.Tests = uniqueTestIDs(tests)
		}
		perRule = append(perRule, status)
		bucket := &rules
		if tag.Kind == specextract.KindClaim {
			bucket = &claims
		}
		bucket.Total++
		switch status.Status {
		case "covered":
			bucket.Covered++
		case "partial":
			bucket.Partial++
		case "uncovered":
			bucket.Uncovered++
		}
	}

	// Diagnostics dimension. Build the union of catalogue codes and
	// codes named by any rule; for each, compute covered = at least
	// one test cites the code.
	diagFromCatalog := map[string]bool{}
	for _, c := range catalogue {
		diagFromCatalog[c] = true
	}
	rulesByDiag := map[string][]string{}
	for _, tag := range tags {
		if tag.Diagnostic == "" {
			continue
		}
		rulesByDiag[tag.Diagnostic] = append(rulesByDiag[tag.Diagnostic], tag.ID)
	}
	testsByDiag := map[string][]string{}
	for _, r := range refs {
		for _, d := range r.Diagnostic {
			testsByDiag[d] = append(testsByDiag[d], r.TestID)
		}
	}

	allDiagSet := map[string]bool{}
	for c := range diagFromCatalog {
		allDiagSet[c] = true
	}
	for c := range rulesByDiag {
		allDiagSet[c] = true
	}
	allDiag := make([]string, 0, len(allDiagSet))
	for c := range allDiagSet {
		allDiag = append(allDiag, c)
	}
	sort.Strings(allDiag)

	var perDiag []PerDiagnosticStatus
	var diagDim DimensionStatus
	for _, c := range allDiag {
		row := PerDiagnosticStatus{
			Code:  c,
			Rules: dedupAndSort(rulesByDiag[c]),
			Tests: dedupAndSort(testsByDiag[c]),
		}
		if len(row.Tests) > 0 {
			row.Status = "covered"
		} else {
			row.Status = "uncovered"
		}
		perDiag = append(perDiag, row)
		diagDim.Total++
		if row.Status == "covered" {
			diagDim.Covered++
		} else {
			diagDim.Uncovered++
		}
	}

	cov := Coverage{
		Rules:       rules,
		Claims:      claims,
		Diagnostics: diagDim,
	}
	// Grammar, TypeRules, Structural: left at zero. Steps 15.4 / 15.7
	// fill them.

	return trace, cov, perRule, perDiag
}

// evaluateCoverage applies the §6 design pattern: a rule is "covered"
// when there's at least one test of the appropriate flavour, otherwise
// "partial" with a human-readable reason.
func evaluateCoverage(tag specextract.Tag, tests []TestRef) (bool, string) {
	if tag.Category == "robust" {
		for _, tr := range tests {
			for _, code := range tr.Diagnostic {
				if code == tag.Diagnostic {
					return true, ""
				}
			}
		}
		return false, "robust rule has no test expecting " + tag.Diagnostic
	}
	// normal / boundary / structural: any cited test suffices for v1.
	// Step 15.4 can refine this (e.g. boundary trios).
	return true, ""
}

// LoadDiagnosticCatalogue parses `verification/diagnostic_codes.md`
// and returns every `### E_*` heading. Returns nil + error if the file
// is unreadable; missing entries simply produce an empty list.
func LoadDiagnosticCatalogue(path string) ([]string, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	var out []string
	headingRE := regexp.MustCompile(`^### (E_[A-Z][A-Z0-9_]*)\s*$`)
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		if m := headingRE.FindStringSubmatch(sc.Text()); m != nil {
			out = append(out, m[1])
		}
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	sort.Strings(out)
	return out, nil
}

// WriteTraceCSV writes trace.csv to path. Schema:
//
//	rule_id,test_id,test_path,category,layer
func WriteTraceCSV(path string, trace Trace) error {
	var buf bytes.Buffer
	fmt.Fprintln(&buf, "rule_id,test_id,test_path,category,layer")
	// Deterministic ordering.
	sorted := make(Trace, len(trace))
	copy(sorted, trace)
	sort.SliceStable(sorted, func(i, j int) bool {
		if sorted[i].RuleID != sorted[j].RuleID {
			return sorted[i].RuleID < sorted[j].RuleID
		}
		return sorted[i].TestID < sorted[j].TestID
	})
	for _, r := range sorted {
		fmt.Fprintf(&buf, "%s,%s,%s,%s,%s\n",
			r.RuleID, r.TestID, r.TestPath, r.RuleCategory, r.Layer)
	}
	return os.WriteFile(path, buf.Bytes(), 0o644)
}

// WriteCoverageJSON writes coverage.json (summary) to path.
func WriteCoverageJSON(path string, cov Coverage, generatedUTC string) error {
	doc := struct {
		Version        int      `json:"version"`
		GeneratedAtUTC string   `json:"generated_at_utc"`
		Coverage       Coverage `json:"coverage"`
	}{1, generatedUTC, cov}
	b, err := json.MarshalIndent(doc, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}

// WritePerRuleJSON writes coverage_rules.json to path.
func WritePerRuleJSON(path string, perRule []PerRuleStatus, generatedUTC string) error {
	// Stable order: kind then ID.
	sorted := make([]PerRuleStatus, len(perRule))
	copy(sorted, perRule)
	sort.SliceStable(sorted, func(i, j int) bool {
		if sorted[i].Kind != sorted[j].Kind {
			return sorted[i].Kind < sorted[j].Kind
		}
		return sorted[i].ID < sorted[j].ID
	})
	doc := struct {
		Version        int             `json:"version"`
		GeneratedAtUTC string          `json:"generated_at_utc"`
		Count          int             `json:"count"`
		Rules          []PerRuleStatus `json:"rules"`
	}{1, generatedUTC, len(sorted), sorted}
	b, err := json.MarshalIndent(doc, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}

// WritePerDiagnosticJSON writes coverage_diagnostics.json.
func WritePerDiagnosticJSON(path string, perDiag []PerDiagnosticStatus, generatedUTC string) error {
	doc := struct {
		Version        int                   `json:"version"`
		GeneratedAtUTC string                `json:"generated_at_utc"`
		Count          int                   `json:"count"`
		Diagnostics    []PerDiagnosticStatus `json:"diagnostics"`
	}{1, generatedUTC, len(perDiag), perDiag}
	b, err := json.MarshalIndent(doc, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(path, append(b, '\n'), 0o644)
}

// WritePerClaimJSON writes coverage_claims.json (subset of perRule
// where kind=claim).
func WritePerClaimJSON(path string, perRule []PerRuleStatus, generatedUTC string) error {
	var claims []PerRuleStatus
	for _, r := range perRule {
		if r.Kind == "claim" {
			claims = append(claims, r)
		}
	}
	return WritePerRuleJSON(path, claims, generatedUTC)
}

func dedupAndSort(in []string) []string {
	seen := map[string]bool{}
	var out []string
	for _, s := range in {
		if seen[s] {
			continue
		}
		seen[s] = true
		out = append(out, s)
	}
	sort.Strings(out)
	return out
}

func uniqueTestIDs(refs []TestRef) []string {
	ids := make([]string, 0, len(refs))
	for _, r := range refs {
		ids = append(ids, r.TestID)
	}
	return dedupAndSort(ids)
}

// Ensure dirs exist for paths the caller wants to write to.
func EnsureDir(p string) error {
	return os.MkdirAll(filepath.Dir(p), 0o755)
}
