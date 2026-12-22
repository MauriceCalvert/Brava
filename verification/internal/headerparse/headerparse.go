// Package headerparse parses the v2.2 `#@key: value` metadata header
// at the top of a Brava test file (verification/testing_strategy.md §5).
//
// One header per file. Parsing stops at the first non-`#@` line
// (typically the first declaration). The header itself is required to
// declare test_id, spec, kind, category, layer, mode, and expect;
// conditional keys (expect-diagnostic, expect-ir-contains,
// expect-ir-not, expect-stdout, expect-exit, expect-panic) are required
// only when the relevant mode/expect demands them. Validate enforces
// the required-set and the controlled-vocabulary constraints; the
// runner calls it pre-flight and refuses to execute a file whose
// header fails validation.
//
// This package replaces the v2.1 `bravaparse` package, which is left
// in place to keep older tools (directive_lint, trace_check,
// coupling_report) building until they're migrated separately.
package headerparse

import (
	"bufio"
	"fmt"
	"os"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

// ExpectedDiagnostic is one parsed `#@expect-diagnostic:` value.
// Line == 0 means the directive names only the code (matched anywhere);
// Col == 0 with Line > 0 means the directive names only the line.
type ExpectedDiagnostic struct {
	Code string
	Line int
	Col  int
}

// expectDiagnosticValue is the complete value syntax of
// `#@expect-diagnostic:`: a code, optionally followed by a position
// introduced by `@` (the corpus form) or `at` (the older spelling):
//
//	E_CODE
//	E_CODE @ L:C
//	E_CODE @ L
//	E_CODE at L:C
var expectDiagnosticValue = regexp.MustCompile(`^(E_[A-Z][A-Z0-9_]*|[EW][0-9]+)(?:(?:\s*@|\s+at)\s*([0-9]+)(?::([0-9]+))?)?$`)

// ParseExpectDiagnostic parses one `#@expect-diagnostic:` value. The
// whole value must match the syntax; anything else (a misspelt
// position, trailing prose) is an error, so a position can never be
// silently dropped (finding #607).
func ParseExpectDiagnostic(value string) (ExpectedDiagnostic, error) {
	m := expectDiagnosticValue.FindStringSubmatch(strings.TrimSpace(value))
	if m == nil {
		return ExpectedDiagnostic{}, fmt.Errorf("expect-diagnostic=%q: want CODE, CODE @ LINE or CODE @ LINE:COL", value)
	}
	d := ExpectedDiagnostic{Code: m[1]}
	if m[2] != "" {
		d.Line, _ = strconv.Atoi(m[2])
		if d.Line == 0 {
			return ExpectedDiagnostic{}, fmt.Errorf("expect-diagnostic=%q: line numbers start at 1", value)
		}
	}
	if m[3] != "" {
		d.Col, _ = strconv.Atoi(m[3])
		if d.Col == 0 {
			return ExpectedDiagnostic{}, fmt.Errorf("expect-diagnostic=%q: column numbers start at 1", value)
		}
	}
	return d, nil
}

// AllocCount is one `#@alloc-count: <n> <Type>` value: the run acquires
// exactly N Store values of the described type Type, each construction and
// each copy, never a seq's growth (docs/debug_heap.md).
type AllocCount struct {
	N    int
	Type string
}

// ParseAllocCount parses one `#@alloc-count:` value: a count, then the
// type's name as the debug heap's exit report writes it (`List(Score)`,
// `Map(Key, Score)`, a class's name).
func ParseAllocCount(value string) (AllocCount, error) {
	f := strings.Fields(value)
	if len(f) < 2 {
		return AllocCount{}, fmt.Errorf("alloc-count=%q: want a count and a type name: `1 List(Score)`", value)
	}
	n, err := strconv.Atoi(f[0])
	if err != nil || n < 0 {
		return AllocCount{}, fmt.Errorf("alloc-count=%q: %q is not a count", value, f[0])
	}
	return AllocCount{N: n, Type: strings.Join(f[1:], " ")}, nil
}

// Directive is one parsed `#@ key: value` line.
type Directive struct {
	Line  int
	Key   string
	Value string
}

// Header is the directive block at the top of a test file.
type Header struct {
	Path       string
	Directives []Directive
}

// Required keys per testing_strategy §5.
var RequiredKeys = []string{
	"test_id", "spec", "kind", "category", "layer", "mode", "expect",
}

// KnownKeys is the full set of legal directive keys.
var KnownKeys = map[string]bool{
	"test_id":            true,
	"spec":               true,
	"kind":               true,
	"category":           true,
	"layer":              true,
	"mode":               true,
	"expect":             true,
	"expect-diagnostic":  true,
	"expect-ir-contains": true,
	"expect-ir-not":      true,
	// expect-ir-fn-not: `<function> <text>` — the body of the named IR
	// function holds no <text> (an allocation-free hot loop, #847).
	"expect-ir-fn-not": true,
	"expect-stdout":    true,
	// `#@expect-stdout-file: <file>` (real-programs plan R0): the run's
	// stdout must equal the named file, a sibling of the test, byte for
	// byte after CRLF is read as LF on both sides.
	"expect-stdout-file": true,
	"expect-exit":        true,
	"expect-panic":       true,
	"profile":            true, // optional pass-through to bravac
	"rationale":          true, // optional free-text annotation
	// finding #193 — overrides bravac's CTE step budget for this test
	// (R-12-CONST-7 clause b: the --cte-step-limit flag). Lets a fixture
	// trip / clear E_CTE_STEP_LIMIT cheaply without driving 10M ops.
	"cte-step-limit": true,
	// finding #776 stage g: the proof layer is on by default; `#@prove: off`
	// opts one fixture out (it tests a run-time panic whose first prover
	// obligation is a different construct, or uses a construct the layer
	// does not model yet; prover_phase2_plan.md lists them). `on` is
	// accepted and means the default.
	"prove": true,
	// 07 omnibus stage A4 — runner input plumbing.
	"stdin": true, // text piped to stdin of the spawned process
	// `#@stdin-file: <file>` (real-programs plan R0): the named file, a
	// sibling of the test, piped to stdin as it is, in order with the
	// other stdin directives.
	"stdin-file": true,
	// finding #1145 — raw bytes piped to stdin, as hex pairs separated by
	// spaces (`#@stdin-bytes: C3 A9 FF`), in order with `@stdin:` lines and
	// with no newline added: invalid UTF-8 and input ending mid-line.
	"stdin-bytes": true,
	// finding #1163 — `#@stdin-repeat: <count> <text>` pipes text count
	// times, in order with the other stdin directives and with no newline
	// added: a line of 100000 bytes without a 100000-byte header.
	"stdin-repeat": true,
	"argv":         true, // additional command-line argv (one value per directive line)
	// finding #2068 — `#@env: NAME=value` sets one environment variable of
	// the spawned process (one per directive line, the first `=` splits
	// name from value, an empty value is set empty), on top of the
	// harness's own environment, later directives winning: hostile LC_ALL
	// and LANG values for Locale, a hostile PATH-like value for Environment.
	"env": true,
	// finding #456 — per-test cap on the spawned process's committed
	// memory (`256MB`, `1GB`; default 2 GiB), enforced by a job object.
	"memory-limit": true,
	// `#@run-seconds: <n>` — the run limit of a test whose rule names
	// deadlines longer than the default 15 s (the Windows display host's
	// 30-second peer silence, R-17-DISPLAY-WIN-0); 1..120.
	"run-seconds":   true,
	"heap-live-max": true,
	"sched-seeds":   true, // R-13-DET-2: seeds for permuted-schedule builds (bravac --sched-seed)
	// phase P8 — `#@string-live-max: <n> #<finding>`: Strings an open
	// finding's leak keeps live at exit (a task record's payload, #1136;
	// Parse's words, #1272); the debug heap's String check allows n.
	"build-twice":     true, // finding #1352: build twice into one directory; the second build reads the .bravai interfaces
	"string-live-max": true,
	// `#@alloc-count: <n> <Type>` — the run acquires exactly n Store values
	// of the described type (constructions and copies, not growth): the
	// in-place guarantee's gate (R-00-MUTABLE-18); links the guarded
	// runtime like heap-live-max. Repeatable, one type per line.
	"alloc-count": true,
	// `#@expect-image-not: <symbol>` — the linked image holds no function
	// of that name or of a variant of it (`<symbol>.leaf`, `<symbol>.nr`,
	// a clone `<symbol>.<n>`): the reachability gate (R-14-REACH-1), read
	// from the linker's map of the image. Repeatable.
	"expect-image-not": true,
	// 11.D — backend gate for tests that exercise compiler features
	// not available in every backend (e.g. directory-form packages
	// only land in the llvm backend).
	"requires-backend": true,
	// `#@requires-os: windows|linux` — the fixture exercises a platform's
	// own behaviour (a Windows DLL import, a `\` path, a cmd command); the
	// run skips it, as a pass, on the other host OS. A portable rule has one
	// fixture per OS, each with the tag.
	"requires-os": true,
	// 11.D — opt-in flag marking a test as a multi-file package
	// directory. When true, brava-verify invokes bravac on the test's
	// directory rather than the lead `.brava` file. Sibling `.brava`
	// files in the same directory are package siblings, not separate
	// tests. Without this flag, sibling files are treated as
	// unrelated (matching the long-standing single-file harness model).
	"package-dir": true,
	// 14.4 — relative directory under the test's own directory that
	// brava-verify should pass to bravac as a `--stdlib-path` flag.
	// Lets a test compose a custom two- or three-package fixture
	// without polluting the real `standard_source/`. Used by the
	// R-12-MULTIFILE-4 / R-12-MULTIFILE-5 deferred tests (visibility
	// internal + ambiguous-package).
	"stdlib-path": true,
	// Robustness campaign (test_plan.md item 1) — the three orthogonal
	// test-meta axes from testing_strategy.md. All optional; sync.py
	// defaults them to example / spec-conformance / rule when absent, so
	// the 1006 pre-existing fixtures are unchanged. A property fixture
	// carries `#@input_source: property`. Controlled vocabularies below
	// mirror the test_meta CHECK constraints in schema.sql.
	"input_source": true,
	"purpose":      true,
	"scope":        true,
}

// Controlled vocabularies for the three optional test-meta axes. They
// mirror the CHECK constraints on test_meta in
// verification/tracking/schema.sql; keeping them here lets the runner
// reject a typo'd axis value pre-flight instead of letting sync.py
// trip the schema CHECK at insert time.
var ValidPurposes = map[string]bool{
	"spec-conformance": true, "regression": true, "acceptance": true,
}

var ValidInputSources = map[string]bool{
	"example": true, "property": true, "fuzzed": true, "replayed": true,
}

var ValidScopes = map[string]bool{
	"rule": true, "unit": true, "module": true, "programme": true,
}

var ValidKinds = map[string]bool{
	"rule": true, "claim": true, "structural": true, "regression": true,
	// a whole program with a known result from outside Brava (layer
	// programs, docs/implement/real_programs_plan.md); it cites no rule.
	"program": true,
}

var ValidCategories = map[string]bool{
	"normal": true, "robust": true, "boundary": true, "runtime": true, "structural": true,
}

var ValidLayers = map[string]bool{
	"core": true, "needs-stdlib": true, "integration": true,
	// whole programs with known results (real_programs_plan.md); never
	// part of the core gate.
	"programs": true,
}

var ValidModes = map[string]bool{
	"compile-only": true, "compile-and-check-ir": true, "compile-and-run": true,
	// link-fail runs a `bravac --link` build and matches the driver /
	// linker stderr against @expect-diagnostic. It is the only path that
	// observes link-time diagnostics (E_SEPARATE_UNBOUND, R-12-IMPL-6),
	// which a non-link compile never produces (finding #212 / #208).
	"link-fail": true,
}

var ValidExpects = map[string]bool{
	"compile-pass": true, "compile-fail": true, "run-pass": true, "run-fail": true,
	"link-fail": true,
}

// ParseFile reads path and returns its directive header. Parsing stops
// at the first blank line, the first non-`#@` line, or end of file.
// Lines whose value has no colon yield an error; everything else (key
// validity, value validity, required-set) is deferred to Validate so a
// header lint can report multiple problems at once.
func ParseFile(path string) (*Header, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	h := &Header{Path: path}
	sc := bufio.NewScanner(f)
	lineNo := 0
	for sc.Scan() {
		lineNo++
		line := sc.Text()
		trimmed := strings.TrimSpace(line)
		if trimmed == "" {
			continue
		}
		if !strings.HasPrefix(trimmed, "#@") {
			break
		}
		rest := strings.TrimSpace(strings.TrimPrefix(trimmed, "#@"))
		colon := strings.IndexByte(rest, ':')
		if colon <= 0 {
			return nil, fmt.Errorf("%s:%d: directive missing colon: %q", path, lineNo, line)
		}
		h.Directives = append(h.Directives, Directive{
			Line:  lineNo,
			Key:   strings.TrimSpace(rest[:colon]),
			Value: strings.TrimSpace(rest[colon+1:]),
		})
	}
	return h, sc.Err()
}

// First returns the first value for key and whether it was present.
func (h *Header) First(key string) (string, bool) {
	for _, d := range h.Directives {
		if d.Key == key {
			return d.Value, true
		}
	}
	return "", false
}

// All returns every value for key (some keys, e.g. expect-ir-contains,
// repeat). Returns nil when the key is absent.
func (h *Header) All(key string) []string {
	var out []string
	for _, d := range h.Directives {
		if d.Key == key {
			out = append(out, d.Value)
		}
	}
	return out
}

// Has reports whether the header carries any directive with the given key.
func (h *Header) Has(key string) bool {
	_, ok := h.First(key)
	return ok
}

// SpecIDs returns the rule/claim IDs cited by the `@spec:` directive.
// A test may cite more than one rule ("#@spec: R-01-COMMENT-1, R-01-COMMENT-3");
// this splits on commas and trims whitespace. Multiple `@spec:` lines
// are concatenated.
func (h *Header) SpecIDs() []string {
	seen := map[string]bool{}
	var out []string
	for _, v := range h.All("spec") {
		for _, raw := range strings.Split(v, ",") {
			id := strings.TrimSpace(raw)
			if id == "" || seen[id] {
				continue
			}
			seen[id] = true
			out = append(out, id)
		}
	}
	return out
}

// Validate enforces the v2.2 header rules. The returned slice is empty
// when the header is well-formed; otherwise every problem is reported
// (the caller need not re-invoke for the next error). Errors are sorted
// by source line so the report is deterministic.
func (h *Header) Validate() []error {
	var errs []error
	report := func(line int, format string, args ...any) {
		errs = append(errs, fmt.Errorf("%s:%d: %s", h.Path, line, fmt.Sprintf(format, args...)))
	}

	for _, d := range h.Directives {
		if !KnownKeys[d.Key] {
			report(d.Line, "unknown directive key %q", d.Key)
		}
	}

	kind, _ := h.First("kind")
	for _, k := range RequiredKeys {
		if k == "spec" && kind == "program" {
			continue // a program cites no rule
		}
		if !h.Has(k) {
			report(0, "missing required header %q", k)
		}
	}

	checkEnum := func(key string, valid map[string]bool) {
		for _, d := range h.Directives {
			if d.Key != key {
				continue
			}
			if !valid[d.Value] {
				report(d.Line, "%s=%q is not a valid value", key, d.Value)
			}
		}
	}
	checkEnum("kind", ValidKinds)
	checkEnum("category", ValidCategories)
	checkEnum("layer", ValidLayers)
	checkEnum("mode", ValidModes)
	checkEnum("expect", ValidExpects)
	// Optional test-meta axes — validated only when present (checkEnum
	// skips keys with no directive), so absent axes on existing fixtures
	// never report.
	checkEnum("purpose", ValidPurposes)
	checkEnum("input_source", ValidInputSources)
	checkEnum("scope", ValidScopes)

	// Mode/expect cross-constraints. Each mode demands particular
	// expect families and conditional headers.
	mode, _ := h.First("mode")
	expect, _ := h.First("expect")
	switch mode {
	case "compile-only":
		if expect != "compile-pass" && expect != "compile-fail" {
			report(lineOf(h, "mode"), "mode=compile-only requires expect=compile-pass or compile-fail (got %q)", expect)
		}
		if expect == "compile-fail" && !h.Has("expect-diagnostic") {
			report(lineOf(h, "expect"), "expect=compile-fail requires at least one expect-diagnostic")
		}
	case "compile-and-check-ir":
		if expect != "compile-pass" {
			report(lineOf(h, "mode"), "mode=compile-and-check-ir requires expect=compile-pass (got %q)", expect)
		}
		if !h.Has("expect-ir-contains") && !h.Has("expect-ir-not") && !h.Has("expect-ir-fn-not") {
			report(lineOf(h, "mode"), "mode=compile-and-check-ir requires at least one expect-ir-contains or expect-ir-not")
		}
	case "compile-and-run":
		if expect != "run-pass" && expect != "run-fail" {
			report(lineOf(h, "mode"), "mode=compile-and-run requires expect=run-pass or run-fail (got %q)", expect)
		}
		if expect == "run-fail" && !h.Has("expect-panic") && !h.Has("expect-exit") {
			report(lineOf(h, "expect"), "expect=run-fail requires expect-panic or expect-exit")
		}
	case "link-fail":
		if expect != "link-fail" {
			report(lineOf(h, "mode"), "mode=link-fail requires expect=link-fail (got %q)", expect)
		}
		if !h.Has("expect-diagnostic") {
			report(lineOf(h, "expect"), "mode=link-fail requires at least one expect-diagnostic")
		}
	}

	// Value syntax of the expectation directives: a malformed value is
	// rejected rather than partly ignored (finding #607).
	for _, d := range h.Directives {
		switch d.Key {
		case "expect-diagnostic":
			if _, err := ParseExpectDiagnostic(d.Value); err != nil {
				report(d.Line, "%v", err)
			}
		case "expect-exit":
			if _, err := strconv.Atoi(d.Value); err != nil {
				report(d.Line, "expect-exit=%q is not an integer", d.Value)
			}
		case "alloc-count":
			if _, err := ParseAllocCount(d.Value); err != nil {
				report(d.Line, "%v", err)
			}
		case "expect-image-not":
			if v := strings.TrimSpace(d.Value); !strings.HasPrefix(v, "brava_") || strings.ContainsAny(v, " \t") {
				report(d.Line, "expect-image-not=%q is not a symbol (brava_<name>)", d.Value)
			}
		}
	}
	seenAlloc := map[string]bool{}
	for _, d := range h.Directives {
		if a, err := ParseAllocCount(d.Value); d.Key == "alloc-count" && err == nil {
			if seenAlloc[a.Type] {
				report(d.Line, "alloc-count for %s given twice", a.Type)
			}
			seenAlloc[a.Type] = true
		}
	}
	for _, key := range []string{"expect-stdout-file", "stdin-file"} {
		for _, d := range h.Directives {
			if d.Key == key && !isSiblingFileName(d.Value) {
				report(d.Line, "%s=%q is not a file name beside the test (no directory, no ..)", key, d.Value)
			}
		}
	}
	if n := len(h.All("expect-stdout-file")); n > 1 {
		report(lineOf(h, "expect-stdout-file"), "expect-stdout-file given %d times; at most one", n)
	}
	if h.Has("expect-stdout-file") && h.Has("expect-stdout") {
		report(lineOf(h, "expect-stdout-file"), "expect-stdout-file and expect-stdout together; use one")
	}
	if kind == "program" {
		if layer, _ := h.First("layer"); layer != "programs" {
			report(lineOf(h, "kind"), "kind=program belongs to layer=programs (got %q)", layer)
		}
	}
	if n := len(h.All("expect-exit")); n > 1 {
		report(lineOf(h, "expect-exit"), "expect-exit given %d times; at most one", n)
	}

	// Every expectation directive must be one the runner checks for this
	// mode/expect; a directive the runner would skip is an error, so no
	// expectation is silently unchecked (finding #607).
	applies := map[string]bool{
		"expect-diagnostic":  expect == "compile-fail" || expect == "link-fail",
		"expect-ir-contains": mode == "compile-and-check-ir",
		"expect-ir-not":      mode == "compile-and-check-ir",
		"expect-ir-fn-not":   mode == "compile-and-check-ir",
		"expect-stdout":      mode == "compile-and-run",
		"expect-image-not":   mode == "compile-and-run" && expect == "run-pass",
		"expect-stdout-file": mode == "compile-and-run",
		"expect-exit":        mode == "compile-and-run",
		"expect-panic":       expect == "run-fail",
		// the exit report is written when main ends normally
		"alloc-count": mode == "compile-and-run" && expect == "run-pass",
	}
	for _, d := range h.Directives {
		if ok, isExpect := applies[d.Key]; isExpect && !ok {
			report(d.Line, "%s is not checked for mode=%s expect=%s", d.Key, mode, expect)
		}
	}

	// SpecIDs sanity. R-* rules must look like R-NN-TOPIC-N; C-* claims
	// must look like C-N-M. The runner does not resolve them yet (that
	// is specextract's job); we just reject syntactic nonsense.
	for _, id := range h.SpecIDs() {
		if !looksLikeRuleID(id) && !looksLikeClaimID(id) {
			report(lineOf(h, "spec"), "spec=%q does not match R-NN-TOPIC-N or C-N-M shape", id)
		}
	}

	sort.SliceStable(errs, func(i, j int) bool { return errs[i].Error() < errs[j].Error() })
	return errs
}

func lineOf(h *Header, key string) int {
	for _, d := range h.Directives {
		if d.Key == key {
			return d.Line
		}
	}
	return 0
}

// looksLikeRuleID checks R-NN-TOPIC-SUFFIX shape. NN is two digits, TOPIC
// is SHOUTY_SNAKE_CASE (uppercase letters and digits, separated by `_`),
// SUFFIX is either one or more digits OR a SHOUTY_SNAKE_CASE descriptive
// tag. Examples: R-01-COMMENT-1, R-13-CHANNEL_SEND-3, R-02-FLOAT-RANGE.
func looksLikeRuleID(id string) bool {
	if !strings.HasPrefix(id, "R-") {
		return false
	}
	parts := strings.Split(id[2:], "-")
	if len(parts) < 3 {
		return false
	}
	if len(parts[0]) != 2 || !allDigits(parts[0]) {
		return false
	}
	last := parts[len(parts)-1]
	if !allDigits(last) && !isShoutySnake(last) {
		return false
	}
	for _, p := range parts[1 : len(parts)-1] {
		if p == "" || !isShoutySnake(p) {
			return false
		}
	}
	return true
}

// looksLikeClaimID checks C-N-M shape (claim N sub-rule M). Example: C-7-1.
func looksLikeClaimID(id string) bool {
	if !strings.HasPrefix(id, "C-") {
		return false
	}
	parts := strings.Split(id[2:], "-")
	if len(parts) != 2 {
		return false
	}
	return allDigits(parts[0]) && allDigits(parts[1])
}

func allDigits(s string) bool {
	if s == "" {
		return false
	}
	for _, r := range s {
		if r < '0' || r > '9' {
			return false
		}
	}
	return true
}

func isShoutySnake(s string) bool {
	for _, r := range s {
		switch {
		case r >= 'A' && r <= 'Z':
		case r >= '0' && r <= '9':
		case r == '_':
		default:
			return false
		}
	}
	return true
}

// isSiblingFileName reports whether v names a file beside the test: a
// plain file name, with no directory part, no "..", and no drive.
func isSiblingFileName(v string) bool {
	v = strings.TrimSpace(v)
	return v != "" && v != "." && v != ".." && !strings.ContainsAny(v, `/\:`)
}
