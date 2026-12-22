// brava-verify — v2.2 test execution harness (verification/testing_strategy.md §11).
//
// Walks verification/tests/<layer>/ at the repository root, parses each
// file's #@ header (rejecting malformed headers as a pre-flight error),
// executes it per its @mode:, classifies the outcome per §8, and writes
// the run artefacts (summary.csv, trace.csv, coverage_*.json) under
// runs/<tag>/<layer>/ at the repository root.
//
// Three modes:
//   - compile-only          — bravac is invoked on the source; the emitted
//     stdout is discarded; classification is per
//     stderr/exit + @expect-diagnostic.
//   - compile-and-check-ir  — bravac is invoked and its emitted text
//     (the Go source it lowers to under Phase 1,
//     or LLVM IR under Phase 2) is matched against
//     @expect-ir-contains / @expect-ir-not by
//     literal substring per line.
//   - compile-and-run       — bravac emits Go, the runner builds it
//     with `go build`, runs the executable, and
//     classifies the outcome against
//     @expect-stdout / @expect-exit / @expect-panic.
//
// Coverage extraction runs on every invocation: docs/spec/*.md and
// docs/safety/claims.md are scanned for [R-...] / [C-...] tags via
// specextract, the test corpus's @spec: headers are joined against them
// by covextract, and trace.csv + coverage_*.json are written alongside
// the run results.
package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"brava/verification/internal/covextract"
	"brava/verification/internal/exitcodes"
	"brava/verification/internal/headerparse"
	"brava/verification/internal/rootfind"
	"brava/verification/internal/specextract"
	"brava/verification/internal/toolversion"
)

// testResult is one row in summary.csv. Schema per testing_strategy.md §11:
//
//	test_id, rule_ids, outcome, pass, layer, mode, path, duration_ms
//
// Stdout/Stderr/Message are captured for per-test logs; they are not
// columns in summary.csv.
type testResult struct {
	TestID     string
	RuleIDs    []string
	Outcome    string
	Pass       bool
	Layer      string
	Mode       string
	Path       string
	DurationMS int64
	Stdout     string
	Stderr     string
	Message    string
	ExitCode   int
	// Diagnostics emitted during the test (kept on result so the per-
	// test log can include them; not in the CSV).
	EmittedDiags []diag
	// Subset of @spec: that was @expect-diagnostic — used by covextract.
	ExpectedDiagCodes []string
}

// Outcomes per testing_strategy.md §8 plus two harness-internal values.
const (
	OutcomeCompiledOK             = "compiled_ok"
	OutcomeCompiledOKUnexpected   = "compiled_ok_unexpected"
	OutcomeCompiledFailExpected   = "compiled_fail_expected_diag"
	OutcomeCompiledFailWrongDiag  = "compiled_fail_wrong_diag"
	OutcomeCompiledFailWrongPos   = "compiled_fail_wrong_pos"
	OutcomeCompiledFailUnexpected = "compiled_fail_unexpected"
	OutcomeIRCheckOK              = "ir_check_ok"
	OutcomeIRCheckFail            = "ir_check_fail"
	OutcomeRanOKStdoutMatch       = "ran_ok_stdout_match"
	OutcomeRanOKStdoutDiff        = "ran_ok_stdout_diff"
	OutcomeRanFailExpectedPanic   = "ran_fail_expected_panic"
	OutcomeRanFailWrongPanic      = "ran_fail_wrong_panic"
	OutcomeRanFailUnexpected      = "ran_fail_unexpected"
	OutcomeRanOKUnexpected        = "ran_ok_unexpected"
	OutcomeHarnessError           = "harness_error"
	OutcomeHeaderInvalid          = "header_invalid"
	OutcomeSkip                   = "skip"
)

func main() {
	toolversion.Preamble("brava-verify")
	layer := flag.String("layer", "", "core | needs-stdlib | integration | all")
	tag := flag.String("tag", "dev", "baseline tag used in runs/<tag>/<layer>/")
	single := flag.String("single", "", "run a single test file; --layer ignored when set")
	tolerant := flag.Bool("tolerant", false, "treat missing bravac as a skip rather than a hard failure")
	listOnly := flag.Bool("list", false, "list tests that would run, do not execute")
	backend := flag.String("backend", "llvm", "compiler backend: llvm (default, canonical) | go (retired, opt-in)")
	workers := flag.Int("workers", runtime.NumCPU(), "parallel test workers (default NumCPU)")
	flag.BoolVar(&proveMode, "prove", false, "pass --prove to every bravac compile: the proof layer reports undischarged logic-panic obligations as E_UNPROVEN (finding #427 phase 1; off by default)")
	incremental := flag.Bool("incremental", false, "skip fixtures whose inputs are unchanged since the last run (opt-in; sound only with --workers 1)")
	flag.BoolVar(&debugHeapAll, "debug-heap", false, "link every compile-and-run fixture with the guarded debug runtime (W7 of docs/spec/design/rc_reliability.md): a debug-heap violation fails the fixture, and the live blocks at exit are summed")
	coreSeed := flag.Bool("core-seed", true, "start each fixture build with the Core units earlier builds compiled (runs/_core-seed): bravac reuses a copied unit only when its own freshness check passes. Fixtures whose build reads a library of its own (a --stdlib-path, manifest roots, package directories beside the source) and --bravac-flag runs never use it; --core-seed=false compiles every fixture's Core units afresh")
	separateCompile := flag.Bool("separate-compile", false, "run a compile-and-run fixture's front end in a separate bravac run before its build (the order before the build-first change); by default the build runs first and the separate compile is made only when the build fails or says anything")
	subset := flag.String("subset", "", "run only the fixtures under the directories this file lists, one path per line relative to verification/tests/<layer>/ (# comments)")
	flag.Func("bravac-flag", "pass this flag to every bravac invocation (repeatable; e.g. --bravac-flag=-oir=slice for the ownership-IR differential run)", func(v string) error {
		extraBravacFlags = append(extraBravacFlags, v)
		return nil
	})
	flag.Parse()
	if len(extraBravacFlags) > 0 && *incremental {
		fmt.Fprintln(os.Stderr, "verify: --bravac-flag with --incremental is not supported (the cache does not key on the flags)")
		os.Exit(2)
	}
	if debugHeapAll && *incremental {
		fmt.Fprintln(os.Stderr, "verify: --debug-heap with --incremental is not supported (the cache does not key on the flag)")
		os.Exit(exitcodes.UserError)
	}
	if proveMode && *incremental {
		fmt.Fprintln(os.Stderr, "verify: --prove with --incremental is not supported (the cache does not key on the flag)")
		os.Exit(exitcodes.UserError)
	}

	switch *backend {
	case "go", "llvm":
	default:
		fmt.Fprintf(os.Stderr, "verify: unknown backend %q (want llvm|go)\n", *backend)
		os.Exit(exitcodes.UserError)
	}
	// LLVM is the canonical backend (brief 16); its run lands at
	// runs/<tag>/ unsuffixed. The retired go backend, if invoked,
	// lands at runs/<tag>-go/ so the canonical paths stay LLVM-owned.
	if *backend == "go" {
		fmt.Fprintln(os.Stderr,
			"verify: --backend go selected — go_compiler is retired "+
				"(brief 16 flipped the canonical backend to LLVM); "+
				"diagnostics, coverage, and tracking-db closures all "+
				"key off the LLVM run. This invocation is opt-in only.")
		*tag = *tag + "-go"
	}

	if *layer == "" && *single == "" {
		fmt.Fprintln(os.Stderr, "usage: brava-verify --layer core|needs-stdlib|integration|all [--tag TAG] [--tolerant] [--list]")
		fmt.Fprintln(os.Stderr, "       brava-verify --single FILE [--tag TAG]")
		os.Exit(exitcodes.UserError)
	}

	repo, err := rootfind.RepoRoot()
	if err != nil {
		fmt.Fprintln(os.Stderr, "verify:", err)
		os.Exit(exitcodes.UserError)
	}

	bravac := locateBravac(repo, *backend)
	if bravac == "" && !*tolerant {
		fmt.Fprintln(os.Stderr, "verify: bravac binary not found on PATH or at repo root")
		os.Exit(exitcodes.UserError)
	}
	if bravac != "" {
		refreshed, err := ensureBravacFresh(repo, bravac, *backend)
		if err != nil {
			fmt.Fprintln(os.Stderr, "verify:", err)
			os.Exit(exitcodes.Internal)
		}
		bravac = refreshed
		if err := ensureRuntimeFresh(repo, bravac, *backend); err != nil {
			fmt.Fprintln(os.Stderr, "verify:", err)
			os.Exit(exitcodes.Internal)
		}
		if *coreSeed && *backend == "llvm" && len(extraBravacFlags) == 0 {
			if err := setupCoreSeed(repo, bravac); err != nil {
				fmt.Fprintln(os.Stderr, "verify: core seed:", err)
				os.Exit(exitcodes.Internal)
			}
		}
	}
	buildFirst = !*separateCompile

	var cache *verifyCache
	if *incremental {
		if *workers != 1 {
			fmt.Fprintln(os.Stderr, "verify: --incremental with --workers>1 is unsound (parallel runs are non-deterministic); cached PASSes may mask a real failure")
		}
		cache = loadCache(repo, epochHash(repo, bravac))
	}

	var layers []string
	switch {
	case *single != "":
		layers = []string{"single"}
	case *layer == "all":
		// `programs` (real_programs_plan.md) is left out: its whole
		// programs run only when named with --layer programs.
		layers = []string{"core", "needs-stdlib", "integration"}
	default:
		if !headerparse.ValidLayers[*layer] {
			fmt.Fprintf(os.Stderr, "verify: unknown layer %q (want core|needs-stdlib|integration|programs|all)\n", *layer)
			os.Exit(exitcodes.UserError)
		}
		layers = []string{*layer}
	}

	// Coverage extraction runs once per invocation; it does not depend
	// on which layer the runner is exercising. Tags from spec + claims
	// are joined against the union of headers seen across all layers
	// walked in this invocation.
	allTags, specWarns := specextract.LoadAll(repo)
	for _, w := range specWarns {
		fmt.Fprintln(os.Stderr, "verify: spec warning:", w)
	}
	catalogue, _ := covextract.LoadDiagnosticCatalogue(
		filepath.Join(repo, "verification", "diagnostic_codes.md"))

	totalFails := 0
	var allRefs []covextract.TestRef
	for _, lyr := range layers {
		var tests []string
		if lyr == "single" {
			tests = []string{singleTestPath(*single)}
		} else {
			tests = gatherTests(repo, lyr)
		}
		if *subset != "" {
			var err error
			if tests, err = subsetTests(repo, lyr, *subset, tests); err != nil {
				fmt.Fprintln(os.Stderr, "verify:", err)
				os.Exit(exitcodes.UserError)
			}
		}
		var refs []covextract.TestRef
		var results []testResult
		if *listOnly {
			for _, p := range tests {
				fmt.Println(filepath.ToSlash(p))
			}
			continue
		}
		results = make([]testResult, len(tests))
		refs = make([]covextract.TestRef, len(tests))
		sem := make(chan struct{}, *workers)
		var wg sync.WaitGroup
		for i, p := range tests {
			wg.Add(1)
			sem <- struct{}{}
			go func(i int, p string) {
				defer wg.Done()
				defer func() { <-sem }()
				var r testResult
				key := ""
				if cache != nil {
					relPath := filepath.ToSlash(relTo(repo, p))
					key = cache.fixtureKey(fixtureInputs(p))
					if e, ok := cache.get(relPath, key); ok {
						r = cachedResult(p, e)
					}
				}
				if r.Outcome == "" {
					r = runOne(p, bravac, *backend, *tolerant)
					if cache != nil {
						cache.put(filepath.ToSlash(relTo(repo, p)), key, r)
					}
				}
				results[i] = r
				refs[i] = covextract.TestRef{
					TestID:     r.TestID,
					Path:       filepath.ToSlash(relTo(repo, r.Path)),
					Layer:      r.Layer,
					SpecIDs:    r.RuleIDs,
					Diagnostic: r.ExpectedDiagCodes,
				}
			}(i, p)
		}
		wg.Wait()
		sort.Slice(results, func(i, j int) bool { return results[i].TestID < results[j].TestID })
		runDir := filepath.Join(repo, "runs", *tag, lyr)
		if err := prepareRunDir(runDir); err != nil {
			fmt.Fprintln(os.Stderr, "verify:", err)
			os.Exit(exitcodes.Internal)
		}
		writeRunArtefacts(runDir, lyr, results)
		fails := 0
		for _, r := range results {
			if !r.Pass && r.Outcome != OutcomeSkip {
				fails++
			}
		}
		totalFails += fails
		cached := 0
		for _, r := range results {
			if r.Message == cacheSkipMessage {
				cached++
			}
		}
		fmt.Printf("verify: layer=%s tests=%d fails=%d cached=%d run=%s\n",
			lyr, len(results), fails, cached, filepath.ToSlash(runDir))
		if debugHeapAll {
			fmt.Println(debugHeapSummary(runDir, results))
		}
		allRefs = append(allRefs, refs...)
	}

	if line := frontEndSummary(); line != "" {
		fmt.Println(line)
	}
	if cache != nil {
		if err := cache.save(); err != nil {
			fmt.Fprintln(os.Stderr, "verify: cache save:", err)
		}
	}

	if !*listOnly {
		// Coverage artefacts: written under runs/<tag>/_coverage/ so they
		// summarise across layers in one place.
		covDir := filepath.Join(repo, "runs", *tag, "_coverage")
		if err := os.MkdirAll(covDir, 0o755); err != nil {
			fmt.Fprintln(os.Stderr, "verify:", err)
			os.Exit(exitcodes.Internal)
		}
		trace, cov, perRule, perDiag := covextract.Compute(allTags, allRefs, catalogue)
		ts := time.Now().UTC().Format(time.RFC3339)
		if err := specextract.WriteRulesJSON(filepath.Join(covDir, "rules.json"), allTags, ts); err != nil {
			fmt.Fprintln(os.Stderr, "verify: write rules.json:", err)
		}
		if err := covextract.WriteTraceCSV(filepath.Join(covDir, "trace.csv"), trace); err != nil {
			fmt.Fprintln(os.Stderr, "verify: write trace.csv:", err)
		}
		if err := covextract.WriteCoverageJSON(filepath.Join(covDir, "coverage.json"), cov, ts); err != nil {
			fmt.Fprintln(os.Stderr, "verify: write coverage.json:", err)
		}
		if err := covextract.WritePerRuleJSON(filepath.Join(covDir, "coverage_rules.json"), perRule, ts); err != nil {
			fmt.Fprintln(os.Stderr, "verify: write coverage_rules.json:", err)
		}
		if err := covextract.WritePerClaimJSON(filepath.Join(covDir, "coverage_claims.json"), perRule, ts); err != nil {
			fmt.Fprintln(os.Stderr, "verify: write coverage_claims.json:", err)
		}
		if err := covextract.WritePerDiagnosticJSON(filepath.Join(covDir, "coverage_diagnostics.json"), perDiag, ts); err != nil {
			fmt.Fprintln(os.Stderr, "verify: write coverage_diagnostics.json:", err)
		}
		fmt.Printf("verify: coverage rules=%d/%d claims=%d/%d diagnostics=%d/%d run=%s\n",
			cov.Rules.Covered, cov.Rules.Total,
			cov.Claims.Covered, cov.Claims.Total,
			cov.Diagnostics.Covered, cov.Diagnostics.Total,
			filepath.ToSlash(covDir))
	}

	if totalFails > 0 {
		os.Exit(exitcodes.Findings)
	}
}

func locateBravac(repo, backend string) string {
	var candidates []string
	switch backend {
	case "llvm":
		candidates = []string{
			filepath.Join(repo, "llvm_compiler", "bin", "bravac.exe"),
			filepath.Join(repo, "llvm_compiler", "bin", "bravac"),
		}
	default:
		candidates = []string{
			filepath.Join(repo, "go_compiler", "bin", "bravac.exe"),
			filepath.Join(repo, "go_compiler", "bin", "bravac"),
			filepath.Join(repo, "bravac.exe"),
			filepath.Join(repo, "bravac"),
		}
	}
	for _, c := range candidates {
		if _, err := os.Stat(c); err == nil {
			return c
		}
	}
	if backend == "llvm" {
		// No PATH fallback for the llvm backend: the in-tree binary is
		// the only acceptable source.
		return ""
	}
	if p, err := exec.LookPath("bravac"); err == nil {
		return p
	}
	return ""
}

// ensureBravacFresh rebuilds bravac if any non-test Go source under
// the backend's compiler directory is newer than the existing binary.
// Applies only when bravac is the in-tree path
// <backend>_compiler/bin/bravac(.exe); a PATH-resolved binary or a
// repo-root override is left untouched. Returns the (possibly newly-
// built) bravac path.
func ensureBravacFresh(repo, bravac, backend string) (string, error) {
	suffix := ""
	if runtime.GOOS == "windows" {
		suffix = ".exe"
	}
	compilerDir := "go_compiler"
	if backend == "llvm" {
		compilerDir = "llvm_compiler"
	}
	expected := filepath.Join(repo, compilerDir, "bin", "bravac"+suffix)
	if bravac != expected {
		return bravac, nil
	}
	info, err := os.Stat(bravac)
	if err != nil {
		return bravac, nil
	}
	srcMtime, err := newestGoSourceMtime(filepath.Join(repo, compilerDir))
	if err != nil {
		return bravac, err
	}
	if !srcMtime.After(info.ModTime()) {
		return bravac, nil
	}
	fmt.Fprintln(os.Stderr, "verify: bravac is stale; rebuilding...")
	// -buildvcs=false -trimpath: identical source gives an identical
	// binary (the Core and proof cache keys hash bravac.exe); the same
	// flags as llvm_compiler\ensure_bravac.ps1.
	cmd := exec.Command("go", "build", "-buildvcs=false", "-trimpath", "-o", expected, "./cmd/bravac")
	cmd.Dir = filepath.Join(repo, compilerDir)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return bravac, fmt.Errorf("bravac rebuild failed: %w\n%s", err, stderr.String())
	}
	fmt.Fprintln(os.Stderr, "verify: bravac rebuilt")
	return expected, nil
}

// ensureRuntimeFresh regenerates llvm_compiler/runtime/runtime.obj when a
// runtime source has outpaced it, mirroring the rt.bat call that build.bat
// and ci.bat make after building bravac. Without it a direct brava-verify
// run links consumer .obj files against a stale runtime.obj and fails with
// undefined brava_rt_* symbols that masquerade as semantic failures.
// Applies only to the in-tree llvm bravac on Windows; rt.bat has its own
// freshness gate, so the call is near-free on a hot cache.
func ensureRuntimeFresh(repo, bravac, backend string) error {
	if backend != "llvm" || runtime.GOOS != "windows" {
		return nil
	}
	expected := filepath.Join(repo, "llvm_compiler", "bin", "bravac.exe")
	if bravac != expected {
		return nil
	}
	rtScript := filepath.Join(repo, "llvm_compiler", "rt.bat")
	cmd := exec.Command("cmd", "/c", rtScript)
	cmd.Dir = filepath.Join(repo, "llvm_compiler")
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("runtime.obj rebuild failed: %w\n%s", err, out.String())
	}
	return nil
}

// newestGoSourceMtime walks dir for *.go files (excluding _test.go and
// the bin/ and testdata/ subtrees) and returns the most recent mtime.
func newestGoSourceMtime(dir string) (time.Time, error) {
	var newest time.Time
	err := filepath.WalkDir(dir, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			name := d.Name()
			if name == "bin" || name == "testdata" {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(p, ".go") || strings.HasSuffix(p, "_test.go") {
			return nil
		}
		info, err := d.Info()
		if err != nil {
			return nil
		}
		if info.ModTime().After(newest) {
			newest = info.ModTime()
		}
		return nil
	})
	return newest, err
}

func gatherTests(repo, layer string) []string {
	root := filepath.Join(repo, "verification", "tests", layer)
	var paths []string
	filepath.WalkDir(root, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		// Skip any directory named `fixture` or `fixture_<name>` and its
		// contents — these hold harness-side fixture packages consumed
		// via the `#@stdlib-path: fixture` test header (brief-15 stage
		// 2.4); `fixture_<name>` is the form for a rule with several
		// (R-12-IMPL-2). They are inputs to other tests, not tests in
		// their own right.
		if d.IsDir() {
			if d.Name() == "fixture" || strings.HasPrefix(d.Name(), "fixture_") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(p, ".brava") {
			return nil
		}
		// Finding #63 M5 — `manifest.brava` siblings are build-manifest
		// configuration (auto-discovered by bravac via
		// resolveManifest), not test artefacts. Skip them in test
		// enumeration so they do not trip the OutcomeHeaderInvalid
		// path on missing test headers.
		if filepath.Base(p) == "manifest.brava" {
			return nil
		}
		// In the programs layer a test is `<suite>/<program>/<program>.brava`;
		// the program's other files are its packages, not tests.
		if layer == "programs" && strings.TrimSuffix(filepath.Base(p), ".brava") != filepath.Base(filepath.Dir(p)) {
			return nil
		}
		paths = append(paths, p)
		return nil
	})
	sort.Strings(paths)
	return dedupeMultiFileTests(paths)
}

// dedupeMultiFileTests folds sibling `.brava` files in a test directory
// down to a single representative path when the lead file carries the
// `#@package-dir: true` opt-in directive (BRIEF 11.D). Without the
// opt-in, sibling .brava files in the same directory are treated as
// independent tests (matching the long-standing harness model — many
// chapters under verification/tests/core/ have adjacent helper files
// like `R-01-BITS_PKG-1/adjacent_shift_functions.brava` alongside
// `pos.brava` that are not package siblings).
//
// The opt-in is required because the legacy harness contract was "one
// test per .brava". Multi-file package tests must explicitly declare
// their multi-file shape so the harness can fold sibling files away
// from the test enumeration. The lead file must be named `pos.brava`
// or `neg.brava`.
func dedupeMultiFileTests(paths []string) []string {
	byDir := make(map[string][]string)
	for _, p := range paths {
		dir := filepath.Dir(p)
		byDir[dir] = append(byDir[dir], p)
	}
	out := make([]string, 0, len(paths))
	for _, p := range paths {
		dir := filepath.Dir(p)
		siblings := byDir[dir]
		if len(siblings) <= 1 {
			out = append(out, p)
			continue
		}
		leadPath := ""
		for _, s := range siblings {
			stem := strings.TrimSuffix(filepath.Base(s), ".brava")
			if stem == "pos" || stem == "neg" {
				leadPath = s
				break
			}
		}
		if leadPath == "" || !isPackageDirTest(leadPath) {
			out = append(out, p)
			continue
		}
		if p == leadPath {
			out = append(out, p)
		}
	}
	return out
}

// isPackageDirTest reports whether path's header carries
// `#@package-dir: true`, signalling that bravac should be invoked on
// the directory rather than the file (BRIEF 11.D).
func isPackageDirTest(path string) bool {
	h, err := headerparse.ParseFile(path)
	if err != nil {
		return false
	}
	v, _ := h.First("package-dir")
	return v == "true"
}

// resolveStdlibPath returns the absolute fixture path a test wants
// bravac to consult via --stdlib-path. The header carries the path
// relative to the test's own directory. Empty when the directive is
// absent. (BRIEF 15 stage 2.4.)
//
// A test may name several library roots (R-12-DISK-9 fixtures need
// two): each `#@stdlib-path:` line contributes one, and the result
// joins them with os.PathListSeparator; stdlibPathArgs splits them
// back into one `--stdlib-path` flag per root.
func resolveStdlibPath(h *headerparse.Header, testPath string) string {
	var out []string
	for _, rel := range h.All("stdlib-path") {
		if rel == "" {
			continue
		}
		abs := filepath.Join(filepath.Dir(testPath), rel)
		if a, err := filepath.Abs(abs); err == nil {
			abs = a
		}
		out = append(out, abs)
	}
	return strings.Join(out, string(os.PathListSeparator))
}

// stdlibPathArgs expands a resolveStdlibPath result into bravac flags.
func stdlibPathArgs(stdlibPath string) []string {
	var args []string
	for _, p := range filepath.SplitList(stdlibPath) {
		if p != "" {
			args = append(args, "--stdlib-path", p)
		}
	}
	return args
}

func prepareRunDir(runDir string) error {
	for _, sub := range []string{"stderr", "stdout"} {
		p := filepath.Join(runDir, sub)
		os.RemoveAll(p)
		if err := os.MkdirAll(p, 0o755); err != nil {
			return err
		}
	}
	return os.MkdirAll(runDir, 0o755)
}

func relTo(base, p string) string {
	r, err := filepath.Rel(base, p)
	if err != nil {
		return p
	}
	return r
}

// runOne executes a single test file through its @mode and classifies
// the outcome per §8.
func runOne(path, bravac, backend string, tolerant bool) (r testResult) {
	r = testResult{Path: path}
	started := time.Now()
	defer func() { r.DurationMS = time.Since(started).Milliseconds() }()

	h, err := headerparse.ParseFile(path)
	if err != nil {
		r.Outcome = OutcomeHeaderInvalid
		r.Message = err.Error()
		r.TestID = filepath.Base(path)
		return r
	}
	if errs := h.Validate(); len(errs) > 0 {
		r.Outcome = OutcomeHeaderInvalid
		r.Message = errsToString(errs)
		r.TestID = filepath.Base(path)
		return r
	}
	r.TestID, _ = h.First("test_id")
	r.Layer, _ = h.First("layer")
	r.Mode, _ = h.First("mode")
	r.RuleIDs = h.SpecIDs()
	expect, _ := h.First("expect")

	// 11.D: tests that require a specific backend skip cleanly when
	// run under a different one (e.g. directory-form multi-file
	// package tests need backend=llvm; the go-backend bravac.exe has
	// no directory mode).
	if req, ok := h.First("requires-backend"); ok && req != "" && req != backend {
		r.Outcome = OutcomeSkip
		r.Pass = true
		r.Message = fmt.Sprintf("requires backend=%s, running under %s", req, backend)
		return r
	}

	// `#@requires-os:` fixtures run on their own OS only.
	if req, ok := h.First("requires-os"); ok && req != "" && !strings.EqualFold(strings.TrimSpace(req), runtime.GOOS) {
		r.Outcome = OutcomeSkip
		r.Pass = true
		r.Message = fmt.Sprintf("requires os=%s, running on %s", req, runtime.GOOS)
		return r
	}

	expectedDiags := parseExpectedDiagnostics(h)
	r.ExpectedDiagCodes = collectExpectedCodes(expectedDiags)

	if bravac == "" {
		if tolerant {
			r.Outcome = OutcomeSkip
			r.Pass = true
			r.Message = "bravac not available; test skipped"
			return r
		}
		r.Outcome = OutcomeHarnessError
		r.Message = "bravac not available"
		return r
	}

	profile, _ := h.First("profile")
	stdlibPath := resolveStdlibPath(h, path)
	cteStepLimit, _ := h.First("cte-step-limit")
	proveHdr, _ := h.First("prove")
	var goSrc, bravaStderr string
	var bravaExit int
	// frontEnd is the separate bravac run whose stdout is the emitted IR and
	// whose stderr and exit are the front end's verdict.
	frontEnd := func() {
		goSrc, bravaStderr, bravaExit = compileBrava(bravac, path, profile, stdlibPath, cteStepLimit, proveHdr)
		r.Stderr = bravaStderr
		r.EmittedDiags = parseEmittedDiagnostics(bravaStderr)
	}

	switch r.Mode {
	case "compile-only":
		// A fixture that expects to compile is first compiled from the Core
		// seed (compileCleanSeeded); whatever that does not call clean is
		// decided by the separate run as before.
		if expect != "compile-pass" || !compileCleanSeeded(bravac, path, profile, stdlibPath, cteStepLimit, proveHdr) {
			frontEnd()
		}
		classifyCompileOnly(&r, expect, expectedDiags, bravaExit, bravaStderr)
	case "compile-and-check-ir":
		frontEnd()
		classifyIRCheck(&r, h, goSrc, bravaExit, bravaStderr)
	case "compile-and-run":
		if backend == "llvm" && buildFirst {
			classifyRunBuildFirst(&r, h, expect, bravac, backend, path, stdlibPath, profile, cteStepLimit, proveHdr)
			break
		}
		frontEnd()
		classifyRun(&r, h, expect, expectedDiags, goSrc, bravaExit, bravaStderr, bravac, backend, path, stdlibPath)
	case "link-fail":
		// the build below is the whole verdict: it replaces the front end's
		// stderr and diagnostics outright
		classifyLinkFail(&r, expectedDiags, bravac, path, stdlibPath, proveHdr)
	default:
		// headerparse.Validate has rejected anything else already.
		r.Outcome = OutcomeHarnessError
		r.Message = "unhandled mode: " + r.Mode
	}
	return r
}

func classifyCompileOnly(r *testResult, expect string, expected []diag, bravaExit int, bravaStderr string) {
	failed := bravaExit != 0 || bravaStderr != ""
	switch expect {
	case "compile-pass":
		if !failed {
			r.Outcome = OutcomeCompiledOK
			r.Pass = true
			return
		}
		r.Outcome = OutcomeCompiledFailUnexpected
		r.Message = firstLine(bravaStderr)
	case "compile-fail":
		if !failed {
			r.Outcome = OutcomeCompiledOKUnexpected
			r.Message = "expect=compile-fail but bravac accepted the source"
			return
		}
		// Classify the diagnostic match.
		classifyDiagnostics(r, expected, r.EmittedDiags)
	}
}

// classifyDiagnostics decides between expected_diag / wrong_pos /
// wrong_diag for a compile-fail test. Policy per §8:
//
//   - All expected codes present at the right positions ⇒ expected.
//   - Some expected code emitted at wrong position ⇒ wrong_pos.
//   - Expected code(s) absent from emission entirely ⇒ wrong_diag.
func classifyDiagnostics(r *testResult, expected, emitted []diag) {
	if len(expected) == 0 {
		// compile-fail with no expect-diagnostic header is illegal per
		// headerparse.Validate, so this should not be reachable. Be
		// generous and accept any failure.
		r.Outcome = OutcomeCompiledFailExpected
		r.Pass = true
		return
	}
	// Position-bearing entries: if the code is emitted but at a
	// different line:col, surface wrong_pos.
	for _, want := range expected {
		if want.Line == 0 {
			// Code-only: as long as the code appears anywhere, fine.
			if !codePresent(emitted, want.Code) {
				r.Outcome = OutcomeCompiledFailWrongDiag
				r.Message = "expected " + want.Code + " not emitted"
				return
			}
			continue
		}
		// Position-bearing: code must appear at the right line:col.
		exact := false
		anyPos := false
		for _, e := range emitted {
			if e.Code == want.Code {
				anyPos = true
				if e.Line == want.Line && (want.Col == 0 || e.Col == want.Col) {
					exact = true
					break
				}
			}
		}
		if !anyPos {
			r.Outcome = OutcomeCompiledFailWrongDiag
			r.Message = fmt.Sprintf("expected %s not emitted", want.Code)
			return
		}
		if !exact {
			r.Outcome = OutcomeCompiledFailWrongPos
			r.Message = fmt.Sprintf("%s emitted at wrong position (wanted %s, got %s)", want.Code, posString(want), emittedPositions(emitted, want.Code))
			return
		}
	}
	r.Outcome = OutcomeCompiledFailExpected
	r.Pass = true
}

func classifyIRCheck(r *testResult, h *headerparse.Header, goSrc string, bravaExit int, bravaStderr string) {
	if bravaExit != 0 || bravaStderr != "" {
		r.Outcome = OutcomeCompiledFailUnexpected
		r.Message = firstLine(bravaStderr)
		return
	}
	r.Stdout = goSrc
	var missing []string
	for _, want := range h.All("expect-ir-contains") {
		if !strings.Contains(goSrc, want) {
			missing = append(missing, "missing: "+want)
		}
	}
	for _, want := range h.All("expect-ir-not") {
		if containsIRName(goSrc, want) {
			missing = append(missing, "unexpected: "+want)
		}
	}
	for _, want := range h.All("expect-ir-fn-not") {
		fn, needle, _ := strings.Cut(strings.TrimSpace(want), " ")
		body, found := irFunctionBody(goSrc, fn)
		if !found {
			missing = append(missing, "missing function: "+fn)
		} else if containsIRName(body, strings.TrimSpace(needle)) {
			missing = append(missing, "unexpected in "+fn+": "+strings.TrimSpace(needle))
		}
	}
	if len(missing) == 0 {
		r.Outcome = OutcomeIRCheckOK
		r.Pass = true
		return
	}
	r.Outcome = OutcomeIRCheckFail
	r.Message = strings.Join(missing, "; ")
}

// containsIRName reports whether ir holds needle; a needle naming an IR
// symbol (`@name`) matches only that symbol or a `.`-suffixed clone of it
// (`@name.nr`), never a longer name it is a prefix of (`@name_cap`).
func containsIRName(ir, needle string) bool {
	if !strings.HasPrefix(needle, "@") {
		return strings.Contains(ir, needle)
	}
	for from := 0; ; {
		i := strings.Index(ir[from:], needle)
		if i < 0 {
			return false
		}
		end := from + i + len(needle)
		if end == len(ir) || !isIRNameChar(ir[end]) {
			return true
		}
		from = end
	}
}

// isIRNameChar: a character that continues an LLVM identifier past a
// symbol name (`.` excluded: it starts a clone's suffix).
func isIRNameChar(c byte) bool {
	return c == '_' || c == '$' || c == '-' || c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

// irFunctionBody returns the body of the IR function @fn: the lines from
// its `define` to the closing brace (expect-ir-fn-not, finding #847).
func irFunctionBody(ir, fn string) (string, bool) {
	var b strings.Builder
	in := false
	for _, line := range strings.Split(ir, "\n") {
		if !in {
			if strings.HasPrefix(line, "define ") && strings.Contains(line, "@"+fn+"(") {
				in = true
			}
			continue
		}
		if strings.HasPrefix(line, "}") {
			return b.String(), true
		}
		b.WriteString(line)
		b.WriteString("\n")
	}
	return b.String(), in
}

// classifyLinkFail runs a `bravac --link` build and matches its driver /
// linker stderr against @expect-diagnostic. It is the only path that
// observes link-time diagnostics — chiefly E_SEPARATE_UNBOUND
// (R-12-IMPL-6): a reachable `is separate` slot with no provider bound by
// the manifest. A non-link compile produces no such diagnostic, and the
// compile-and-run path reports a link failure as a harness error rather
// than matching it — finding #212 / #208. The manifest is auto-discovered
// by bravac from the `manifest.brava` sibling of the source.
func classifyLinkFail(r *testResult, expected []diag, bravac, srcPath, stdlibPath, proveHdr string) {
	_, buildStderr, buildErr := buildLLVM(bravac, srcPath, stdlibPath, proveHdr, false)
	r.Stderr = buildStderr
	r.EmittedDiags = parseEmittedDiagnostics(buildStderr)
	if buildErr == nil {
		r.Outcome = OutcomeCompiledOKUnexpected
		r.Message = "expect=link-fail but the --link build succeeded"
		return
	}
	// Build failed as expected; require the named diagnostic(s) present.
	classifyDiagnostics(r, expected, r.EmittedDiags)
}

func classifyRun(r *testResult, h *headerparse.Header, expect string, expected []diag, goSrc string, bravaExit int, bravaStderr, bravac, backend, srcPath, stdlibPath string) {
	if bravaExit != 0 || bravaStderr != "" {
		r.Outcome = OutcomeCompiledFailUnexpected
		r.Message = firstLine(bravaStderr)
		return
	}
	exe, buildStderr, buildErr := buildForRun(h, backend, goSrc, bravac, srcPath, stdlibPath)
	runBuilt(r, h, expect, bravac, backend, srcPath, stdlibPath, exe, buildStderr, buildErr)
}

// buildForRun builds a compile-and-run fixture's program.
func buildForRun(h *headerparse.Header, backend, goSrc, bravac, srcPath, stdlibPath string) (exe, buildStderr string, buildErr error) {
	switch backend {
	case "llvm":
		proveHdr, _ := h.First("prove")
		debugHeap := guardedHeap(h)
		if bt, _ := h.First("build-twice"); strings.EqualFold(strings.TrimSpace(bt), "TRUE") {
			exe, buildStderr, buildErr = buildLLVMTwice(bravac, srcPath, stdlibPath, proveHdr, debugHeap || debugHeapAll)
		} else {
			exe, buildStderr, buildErr = buildLLVM(bravac, srcPath, stdlibPath, proveHdr, debugHeap || debugHeapAll)
		}
	default:
		exe, buildStderr, buildErr = buildGo(goSrc)
	}
	return exe, buildStderr, buildErr
}

// buildFirst makes the build a compile-and-run fixture's front end
// (classifyRunBuildFirst); --separate-compile clears it.
var buildFirst bool

// classifyRunBuildFirst builds the fixture's program before anything else:
// the build's own front end is the front end, so a program that builds
// cleanly is not compiled a second time by a separate bravac run. A build
// that fails, or says anything on stderr, is judged by the separate run
// (compileBrava) exactly as it was when that run came first: a front end
// that fails or speaks fails the fixture as compiled_fail_unexpected, a
// clean one leaves the build's own failure to the build's reporting.
func classifyRunBuildFirst(r *testResult, h *headerparse.Header, expect, bravac, backend, srcPath, stdlibPath, profile, cteStepLimit, proveHdr string) {
	exe, buildStderr, buildErr := buildForRun(h, backend, "", bravac, srcPath, stdlibPath)
	if buildErr == nil && strings.TrimSpace(buildStderr) == "" {
		separateCompiles.clean.Add(1)
		runBuilt(r, h, expect, bravac, backend, srcPath, stdlibPath, exe, buildStderr, buildErr)
		return
	}
	separateCompiles.judged.Add(1)
	_, bravaStderr, bravaExit := compileBrava(bravac, srcPath, profile, stdlibPath, cteStepLimit, proveHdr)
	r.Stderr = bravaStderr
	r.EmittedDiags = parseEmittedDiagnostics(bravaStderr)
	if bravaExit != 0 || bravaStderr != "" {
		if exe != "" {
			os.Remove(exe)
			os.RemoveAll(filepath.Dir(exe))
		}
		r.Outcome = OutcomeCompiledFailUnexpected
		r.Message = firstLine(bravaStderr)
		return
	}
	runBuilt(r, h, expect, bravac, backend, srcPath, stdlibPath, exe, buildStderr, buildErr)
}

// runBuilt runs a built compile-and-run fixture and classifies the outcome;
// a failed build is a harness error.
func runBuilt(r *testResult, h *headerparse.Header, expect, bravac, backend, srcPath, stdlibPath, exe, buildStderr string, buildErr error) {
	if buildErr != nil {
		r.Outcome = OutcomeHarnessError
		r.Message = "build failed: " + firstLine(buildStderr)
		if strings.TrimSpace(buildStderr) == "" {
			r.Message = "build failed: " + buildErr.Error()
		}
		r.Stderr += buildStderr
		return
	}
	defer os.Remove(exe)
	defer os.RemoveAll(filepath.Dir(exe))
	if msg := imageHoldsNot(h, exe); msg != "" {
		r.Outcome = OutcomeRanFailUnexpected
		r.Message = msg
		return
	}

	var runStdout, runStderr bytes.Buffer
	// 07 omnibus stage A4 — `@argv:` and `@stdin:` plumbing.
	// Each `@argv:` directive appends one command-line argument
	// (preserving order). `@stdin:` directives concatenate into
	// the process's stdin (each value followed by a newline so
	// `read_line` returns one value per directive).
	var execArgs []string
	for _, d := range h.Directives {
		if d.Key == "argv" {
			execArgs = append(execArgs, d.Value)
		}
	}
	rc := exec.Command(exe, execArgs...)
	guardedRuntime := guardedHeap(h)
	budgetEnv, bErr := storeBudgetEnv(h, guardedRuntime || debugHeapAll)
	if bErr != nil {
		r.Outcome = OutcomeHarnessError
		r.Message = bErr.Error()
		return
	}
	if budgetEnv != "" {
		rc.Env = append(os.Environ(), budgetEnv)
	}
	// `@env: NAME=value` (finding #2068): one environment variable per
	// directive, after the harness's own environment.
	for _, d := range h.Directives {
		if d.Key != "env" {
			continue
		}
		name, _, ok := strings.Cut(d.Value, "=")
		if !ok || strings.TrimSpace(name) == "" || strings.TrimSpace(name) != name {
			r.Outcome = OutcomeHarnessError
			r.Message = fmt.Sprintf("@env %q is not `NAME=value`", d.Value)
			return
		}
		if rc.Env == nil {
			rc.Env = os.Environ()
		}
		rc.Env = append(rc.Env, d.Value)
	}
	var stdinBuf bytes.Buffer
	for _, d := range h.Directives {
		switch d.Key {
		case "stdin":
			stdinBuf.WriteString(d.Value)
			stdinBuf.WriteByte('\n')
		case "stdin-bytes":
			// Hex byte pairs, written as they are (finding #1145).
			for _, f := range strings.Fields(d.Value) {
				b, err := strconv.ParseUint(f, 16, 8)
				if err != nil {
					r.Outcome = OutcomeHarnessError
					r.Message = fmt.Sprintf("@stdin-bytes %q is not a hex byte", f)
					return
				}
				stdinBuf.WriteByte(byte(b))
			}
		case "stdin-repeat":
			// `<count> <text>`, the text count times (finding #1163).
			n, text, ok := strings.Cut(strings.TrimSpace(d.Value), " ")
			count, err := strconv.Atoi(n)
			if !ok || err != nil || count < 0 || count > 1<<24 || text == "" {
				r.Outcome = OutcomeHarnessError
				r.Message = fmt.Sprintf("@stdin-repeat %q is not `<count> <text>` (count 0..16777216)", d.Value)
				return
			}
			stdinBuf.WriteString(strings.Repeat(text, count))
		case "stdin-file":
			// A file beside the test, piped as it is (real-programs R0).
			data, err := os.ReadFile(filepath.Join(filepath.Dir(srcPath), strings.TrimSpace(d.Value)))
			if err != nil {
				r.Outcome = OutcomeHarnessError
				r.Message = fmt.Sprintf("@stdin-file: %v", err)
				return
			}
			stdinBuf.Write(data)
		}
	}
	if stdinBuf.Len() > 0 {
		rc.Stdin = &stdinBuf
	}
	rc.Stdout = &runStdout
	rc.Stderr = &runStderr
	memLimit, mlErr := testMemoryLimit(h)
	if mlErr != nil {
		r.Outcome = OutcomeHarnessError
		r.Message = mlErr.Error()
		return
	}
	if debugHeapAll {
		memLimit = debugHeapMemoryLimit(memLimit)
	}
	if _, capped := h.First("memory-limit"); capped {
		// The program runs with the limit as its memory budget
		// (BRAVA_MEMORY_BUDGET), and the budget decides: the operating system's cap is the backstop for what
		// the budget does not count (a task's stack, a runaway), and it holds the program's
		// whole memory region when its manifest declares one (a program of the
		// fixed mode commits it at start-up, R-16-REGION-1).
		memLimit = backstopMemoryLimit(memLimit, manifestMemoryRegion(srcPath))
	}
	// Finding #456: cap the test's committed memory so a runaway
	// allocation fails fast and identically on every host.
	limit := runTimeout
	if v, ok := h.First("run-seconds"); ok {
		n, err := strconv.Atoi(strings.TrimSpace(v))
		if err != nil || n < 1 || n > 120 {
			r.Outcome = OutcomeHarnessError
			r.Message = fmt.Sprintf("@run-seconds %q is not a whole number of seconds in 1..120", v)
			return
		}
		limit = time.Duration(n) * time.Second
	}
	if debugHeapAll {
		// the guarded runtime fills, checks and quarantines every block
		limit = debugHeapTimeScale * limit
	}
	timedOut, runErr := runGuarded(rc, limit, memLimit)
	if errors.Is(runErr, errJobSetup) {
		r.Outcome = OutcomeHarnessError
		r.Message = runErr.Error()
		return
	}
	r.Stdout = runStdout.String()
	r.Stderr += runStderr.String()
	if rc.ProcessState != nil {
		r.ExitCode = rc.ProcessState.ExitCode()
	}
	// Finding #2221: a killed program exits with the job object's code
	// (1 on Windows); say it was a timeout, whatever the fixture expects.
	if timedOut {
		r.Outcome = OutcomeRanFailUnexpected
		r.Message = runTimeoutMessage(limit, runErr)
		return
	}
	if debugHeapAll {
		// W7: the debug heap found a use after free, a double free, an
		// overflow or a pointer it never handed out. Whatever the
		// fixture expects, that fails it.
		if i := strings.Index(runStderr.String(), "debug-heap VIOLATION"); i >= 0 {
			r.Outcome = OutcomeRanFailUnexpected
			r.Message = firstLine(runStderr.String()[i:])
			return
		}
	}

	// `#@sched-seeds: 1 2 3` (R-13-DET-1, R-13-DET-2): the program is built
	// once per seed with bravac --sched-seed, which runs it on one worker
	// with a permuted choice among the ready tasks; every build must give
	// the stdout and exit code of the production-order run above.
	if seeds, ok := h.First("sched-seed" + "s"); ok && backend == "llvm" && r.ExitCode == 0 {
		seedProve, _ := h.First("prove")
		if msg := permutedSchedulesAgree(bravac, srcPath, stdlibPath, seedProve, seeds, execArgs, r.Stdout, r.ExitCode); msg != "" {
			r.Outcome = OutcomeRanFailUnexpected
			r.Message = msg
			return
		}
	}

	switch expect {
	case "run-pass":
		wantExit := 0
		if want, ok := h.First("expect-exit"); ok {
			wantExit, _ = strconv.Atoi(strings.TrimSpace(want))
		}
		if r.ExitCode != wantExit || (wantExit == 0 && runErr != nil) {
			r.Outcome = OutcomeRanFailUnexpected
			r.Message = fmt.Sprintf("exit=%d err=%v", r.ExitCode, runErr)
			return
		}
		if msg := stdoutMismatch(h, srcPath, r.Stdout); msg != "" {
			r.Outcome = OutcomeRanOKStdoutDiff
			r.Message = msg
			return
		}
		if msg, ok := heapLiveWithin(h, r.Stderr); !ok {
			r.Outcome = OutcomeRanFailUnexpected
			r.Message = msg
			return
		}
		if msg, ok := allocCountsMatch(h, r.Stderr); !ok {
			r.Outcome = OutcomeRanFailUnexpected
			r.Message = msg
			return
		}
		if msg, ok := wideFreed(r.Stderr); !ok {
			r.Outcome = OutcomeRanFailUnexpected
			r.Message = msg
			return
		}
		if msg, ok := stringFreedWithin(h, r.Stderr); !ok {
			r.Outcome = OutcomeRanFailUnexpected
			r.Message = msg
			return
		}
		r.Outcome = OutcomeRanOKStdoutMatch
		r.Pass = true
	case "run-fail":
		if runErr == nil && r.ExitCode == 0 {
			r.Outcome = OutcomeRanOKUnexpected
			r.Message = "expect=run-fail but program exited cleanly"
			return
		}
		if want, ok := h.First("expect-exit"); ok {
			n, _ := strconv.Atoi(strings.TrimSpace(want))
			if r.ExitCode != n {
				r.Outcome = OutcomeRanFailWrongPanic
				r.Message = fmt.Sprintf("expected exit=%d got=%d", n, r.ExitCode)
				return
			}
		}
		for _, want := range h.All("expect-panic") {
			if !strings.Contains(r.Stderr, want) {
				r.Outcome = OutcomeRanFailWrongPanic
				r.Message = fmt.Sprintf("expected panic %q not in stderr", want)
				return
			}
		}
		// Output produced before the failure is checked exactly as
		// for run-pass (finding #607: it was previously ignored).
		if msg := stdoutMismatch(h, srcPath, r.Stdout); msg != "" {
			r.Outcome = OutcomeRanOKStdoutDiff
			r.Message = msg
			return
		}
		r.Outcome = OutcomeRanFailExpectedPanic
		r.Pass = true
	}
}

// permutedSchedulesAgree builds and runs the program once per seed of
// `#@sched-seeds:` (bravac --sched-seed) and compares each run's stdout
// and exit code with the production-order run's. It returns "" when all
// agree, else the first difference.
func permutedSchedulesAgree(bravac, srcPath, stdlibPath, proveHdr, seeds string, execArgs []string, wantOut string, wantExit int) string {
	for _, f := range strings.Fields(seeds) {
		seed, err := strconv.ParseInt(f, 10, 64)
		if err != nil || seed == 0 {
			return fmt.Sprintf("@sched-seeds %q is not a non-zero integer", f)
		}
		exe, buildStderr, err := buildLLVM(bravac, srcPath, stdlibPath, proveHdr, false, "--sched-seed", f)
		if err != nil {
			return fmt.Sprintf("seed %d: build failed: %s", seed, firstLine(buildStderr))
		}
		var out bytes.Buffer
		rc := exec.Command(exe, execArgs...)
		rc.Stdout = &out
		timedOut, runErr := runGuarded(rc, runTimeout, defaultTestMemoryLimit)
		if timedOut {
			os.RemoveAll(filepath.Dir(exe))
			return fmt.Sprintf("seed %d: %s", seed, runTimeoutMessage(runTimeout, runErr))
		}
		code := 0
		if rc.ProcessState != nil {
			code = rc.ProcessState.ExitCode()
		}
		os.Remove(exe)
		os.RemoveAll(filepath.Dir(exe))
		if runErr != nil && code == 0 {
			return fmt.Sprintf("seed %d: run failed: %v", seed, runErr)
		}
		if out.String() != wantOut || code != wantExit {
			return fmt.Sprintf("seed %d: schedule-dependent result: exit %d (want %d), stdout %q (want %q)", seed, code, wantExit, firstLine(out.String()), firstLine(wantOut))
		}
	}
	return ""
}

// defaultTestMemoryLimit caps every spawned test process (finding #456);
// `#@memory-limit:` overrides it per fixture.
const defaultTestMemoryLimit = 2 << 30 // 2 GiB

// testMemoryLimit reads `#@memory-limit: <N>[KB|MB|GB]` (binary units),
// defaulting to defaultTestMemoryLimit.
func testMemoryLimit(h *headerparse.Header) (uint64, error) {
	v, ok := h.First("memory-limit")
	if !ok {
		return defaultTestMemoryLimit, nil
	}
	return parseByteSize(v)
}

// storeBudgetEnv is the environment entry that gives a fixture with a
// `#@memory-limit:` its memory budget (Runtime/budget.brava): the limit
// itself, so an acquire past it raises AllocationFailure at the same point
// on every host (finding #456). The program is the one built without a
// budget; the budget is an input of the run. A fixture linked with the
// guarded runtime gets the scaled limit, as its footprint is larger by
// design.
func storeBudgetEnv(h *headerparse.Header, guarded bool) (string, error) {
	if _, ok := h.First("memory-limit"); !ok {
		return "", nil
	}
	limit, err := testMemoryLimit(h)
	if err != nil {
		return "", err
	}
	if guarded {
		limit = debugHeapMemoryLimit(limit)
	}
	return fmt.Sprintf("BRAVA_MEMORY_BUDGET=%d", limit), nil
}

// backstopMemoryLimit is the operating system's cap for a fixture that has a
// budget: a multiple of the limit with a fixed allowance and the memory
// region its manifest declares (region, 0 for none: a program of the fixed
// mode commits it at start-up), never below the limit and never above the
// default cap. Platforms charge stacks and mappings in different ways
// (reserve or commit), so the cap is loose; the budget is the exact bound.
func backstopMemoryLimit(limit, region uint64) uint64 {
	loose := 4*limit + 64<<20 + region
	if loose > defaultTestMemoryLimit {
		loose = defaultTestMemoryLimit
	}
	if limit > loose {
		return limit
	}
	return loose
}

// manifestMemoryRegion is the `memory_region` bytes the manifest next to
// srcPath declares (R-14-MANIFEST-25), 0 when there is no manifest or no
// such key.
func manifestMemoryRegion(srcPath string) uint64 {
	dir := srcPath
	if info, err := os.Stat(srcPath); err != nil || !info.IsDir() {
		dir = filepath.Dir(srcPath)
	}
	text, err := os.ReadFile(filepath.Join(dir, "manifest.brava"))
	if err != nil {
		return 0
	}
	m := manifestRegionRe.FindSubmatch(text)
	if m == nil {
		return 0
	}
	n, err := strconv.ParseUint(strings.ReplaceAll(string(m[1]), "_", ""), 10, 64)
	if err != nil {
		return 0
	}
	return n
}

var manifestRegionRe = regexp.MustCompile(`(?m)^\s*memory_region\s*=\s*([0-9_]+)`)

// debugHeapTimeScale stretches a fixture's run timeout under --debug-heap.
const debugHeapTimeScale = 4

// runTimeoutMessage reports a test program killed at its run budget: the
// exit code of a killed process (1 on Windows, from the job object) says
// nothing, so the message names the timeout and the limit.
func runTimeoutMessage(limit time.Duration, err error) string {
	msg := fmt.Sprintf("timeout: the test program ran past its %v run budget and was killed with its process tree", limit)
	if err != nil {
		msg += fmt.Sprintf(" (%v)", err)
	}
	return msg
}

// debugHeapMemoryLimit is a fixture's memory cap under --debug-heap: the
// guarded runtime adds 176 bytes to every block (guards, its own header and
// the Store's) and keeps 64 MB of freed blocks in quarantine, so a bound
// stated for the production runtime's footprint is scaled, not applied as
// written (the instrument changes the footprint by design; do not benchmark
// under it, docs/debug_heap.md), up to the default cap.
func debugHeapMemoryLimit(limit uint64) uint64 {
	scaled := 8*limit + 128<<20
	if scaled > defaultTestMemoryLimit {
		scaled = defaultTestMemoryLimit
	}
	if limit > scaled {
		return limit
	}
	return scaled
}

func parseByteSize(v string) (uint64, error) {
	s := strings.ToUpper(strings.TrimSpace(v))
	mult := uint64(1)
	for _, u := range []struct {
		suffix string
		m      uint64
	}{{"GB", 1 << 30}, {"MB", 1 << 20}, {"KB", 1 << 10}} {
		if strings.HasSuffix(s, u.suffix) {
			s, mult = strings.TrimSpace(strings.TrimSuffix(s, u.suffix)), u.m
			break
		}
	}
	n, err := strconv.ParseUint(strings.ReplaceAll(s, "_", ""), 10, 64)
	if err != nil || n == 0 {
		return 0, fmt.Errorf("bad memory-limit %q (want e.g. 256MB)", v)
	}
	return n * mult, nil
}

// stdoutMismatch checks the run's stdout against the header and returns
// "" when it matches, else what differs. `#@expect-stdout-file:` demands
// the named sibling file exactly (CRLF read as LF on both sides) and
// reports the first differing line; otherwise the @expect-stdout
// substrings are checked in order.
func stdoutMismatch(h *headerparse.Header, srcPath, got string) string {
	name, ok := h.First("expect-stdout-file")
	if !ok {
		if !runStdoutMatches(h, got) {
			return "stdout did not match expect-stdout"
		}
		return ""
	}
	data, err := os.ReadFile(filepath.Join(filepath.Dir(srcPath), strings.TrimSpace(name)))
	if err != nil {
		return fmt.Sprintf("@expect-stdout-file: %v", err)
	}
	return firstStdoutDifference(strings.ReplaceAll(string(data), "\r\n", "\n"), strings.ReplaceAll(got, "\r\n", "\n"))
}

// firstStdoutDifference returns "" when want and got are equal, else the
// first line where they differ, with its byte offset in got.
func firstStdoutDifference(want, got string) string {
	if want == got {
		return ""
	}
	i := 0
	for i < len(want) && i < len(got) && want[i] == got[i] {
		i++
	}
	line := strings.Count(got[:i], "\n") + 1
	lineOf := func(s string) string {
		start := strings.LastIndex(s[:i], "\n") + 1
		end := strings.IndexByte(s[start:], '\n')
		if end < 0 {
			return s[start:]
		}
		return s[start : start+end]
	}
	return fmt.Sprintf("stdout differs from expect-stdout-file at line %d (byte %d): want %q, got %q", line, i, lineOf(want), lineOf(got))
}

// runStdoutMatches checks every @expect-stdout: substring is present in
// the captured stdout, in order. (Tests can list multiple lines.) When
// the header carries no @expect-stdout, any output is accepted.
func runStdoutMatches(h *headerparse.Header, got string) bool {
	wants := h.All("expect-stdout")
	cursor := 0
	for _, w := range wants {
		idx := strings.Index(got[cursor:], w)
		if idx < 0 {
			return false
		}
		cursor += idx + len(w)
	}
	return true
}

// compileBrava runs `bravac [--profile=…] <src>` and returns
// (stdout = Go source, stderr = diagnostics, exit code).
//
// Multi-file package tests (BRIEF 11.D): when the lead file carries
// `#@package-dir: true`, the input becomes the directory rather than
// the lead source file — bravac directory mode merges sibling files
// via parse.MergePackage.
// proveMode passes --prove to bravac (brava-verify --prove).
var proveMode bool

// extraBravacFlags are passed to every bravac invocation (--bravac-flag).
var extraBravacFlags []string

// proveArgs: the proof-layer flag for a fixture's `#@prove:` header (finding
// #776 stage g). The proof layer is on by default in bravac; `off` opts one
// fixture out (it tests a run-time panic or a construct the layer does not
// model yet: prover_phase2_plan.md lists them) and `on` is accepted for the
// older fixtures. brava-verify --prove forces it on for every fixture that
// does not carry `#@prove: off`; the opt-out is honoured in prove mode too
// (finding #1356, operator decision).
func proveArgs(hdr string) []string {
	extra := append([]string(nil), extraBravacFlags...)
	switch {
	case strings.EqualFold(hdr, "off"):
		return append(extra, "--prove=false")
	case proveMode || strings.EqualFold(hdr, "on"):
		return append(extra, "--prove")
	}
	return extra
}

// compileArgs returns the bravac argument list compileBrava runs for a
// fixture; extracted so a unit test can assert --single and a layer run
// build the same command (finding #741).
func compileArgs(src string, profile, stdlibPath, cteStepLimit string, proveHdr string) []string {
	args := proveArgs(proveHdr)
	if profile != "" {
		args = append(args, "--profile="+profile)
	}
	args = append(args, stdlibPathArgs(stdlibPath)...)
	// #@cte-step-limit: N overrides the CTE step budget so a fixture can
	// trip / clear E_CTE_STEP_LIMIT cheaply (R-12-CONST-7 clause b, #193).
	if cteStepLimit != "" {
		args = append(args, "-cte-step-limit", cteStepLimit)
	}
	target := src
	if isPackageDirTest(src) {
		target = filepath.Dir(src)
	}
	args = append(args, target)
	return args
}

// singleTestPath maps a --single argument onto the path form
// gatherTests yields for the same fixture in a layer run: absolute and
// cleaned. bravac's path-scoped gates (E_FUNCTION_NO_CONTRACT applies to
// files under /verification/tests/, finding #741) and every
// fixture-relative header (#@stdlib-path, #@package-dir) then see the
// same path whether the fixture runs alone, in a layer, or through the
// --incremental cache, so all three share one per-fixture pipeline.
func singleTestPath(p string) string {
	if a, err := filepath.Abs(p); err == nil {
		return a
	}
	return filepath.Clean(p)
}

func compileBrava(bravac, src string, profile, stdlibPath, cteStepLimit string, proveHdr string) (string, string, int) {
	args := compileArgs(src, profile, stdlibPath, cteStepLimit, proveHdr)
	var stdout, stderr bytes.Buffer
	cmd := exec.Command(bravac, args...)
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	timedOut, err := runGuarded(cmd, compileTimeout, 0)
	if timedOut {
		fmt.Fprintf(&stderr, "\nbrava-verify: bravac timed out after %v and was killed with its process tree: %v\n", compileTimeout, err)
	}
	exit := 0
	if cmd.ProcessState != nil {
		exit = cmd.ProcessState.ExitCode()
	}
	if err != nil && exit == 0 {
		exit = 1
	}
	return stdout.String(), stderr.String(), exit
}

// Per-step bounds on the processes the harness spawns. Each step runs in
// a kill-on-close job (runGuarded), so a timeout kills the step's whole
// process tree and a harness that dies takes its children with it.
const (
	compileTimeout = 60 * time.Second // bravac front end (diagnostics / IR)
	// A program that uses Net (TLS, PKIX, links) takes 25-90 s to build on a
	// busy host, most of it opt and llc over Core: the bound catches a
	// wedged build, not a slow one.
	buildTimeout = 180 * time.Second // bravac --link, go build
	// The three Display fixtures link in 32 s alone (one thread, 227 inputs)
	// and in 42 s at 12 workers: the bound catches a wedged tool, so it
	// leaves twice the slowest link's time.
	toolTimeout = 90 * time.Second // each opt/llc/lld-link inside bravac --link
	runTimeout  = 15 * time.Second // the built test program
)

// buildLLVMArgs returns the argument list buildLLVM passes to bravac.
// Extracted from buildLLVM so a unit test can verify --stdlib-path is
// threaded through (finding #84) without exec'ing the real bravac.
func buildLLVMArgs(dir, runtimeObj, exeName, stdlibPath, srcPath string) []string {
	args := []string{
		"--out", dir,
		"--opt", llvmTool("opt"),
		"--llc", llvmTool("llc"),
		"--link",
		"--linker", llvmTool(linkerName()),
		// bravac kills a wedged opt/llc/lld-link itself and reports
		// which one, inside the harness's own buildTimeout.
		"--tool-timeout", toolTimeout.String(),
		"--runtime", runtimeObj,
		"--exe", exeName,
	}
	args = append(args, stdlibPathArgs(stdlibPath)...)
	// A fixture states no callback count unless its directory carries a
	// manifest (which declares `callback_values` itself, R-14-MANIFEST-24):
	// the others build with a count large enough for any of them, as a
	// program with no manifest names one on the command line
	// (R-16-CB-18). A fixture's directory with a manifest is held to it.
	if !hasSiblingManifest(srcPath) {
		args = append(args, "--callback-values", strconv.Itoa(fixtureCallbackValues))
	}
	args = append(args, srcPath)
	return args
}

// fixtureCallbackValues is the callback count fixtures without a manifest
// build with (bravac --callback-values, R-16-CB-18).
const fixtureCallbackValues = 64

// hasSiblingManifest reports a source whose directory (the source itself
// when it is a directory) holds a manifest.brava: the file bravac reads
// for the build (R-14-MANIFEST-13).
func hasSiblingManifest(srcPath string) bool {
	dir := srcPath
	if info, err := os.Stat(srcPath); err != nil || !info.IsDir() {
		dir = filepath.Dir(srcPath)
	}
	_, err := os.Stat(filepath.Join(dir, "manifest.brava"))
	return err == nil
}

// buildLLVM invokes bravac in --link mode against srcPath, mirroring
// llvm_compiler/bcr.bat. The runtime object, opt/llc/lld-link paths,
// and exe-name flags are passed explicitly so the verifier does not
// depend on PATH. Returns the produced executable path on success.
//
// stdlibPath, when non-empty, is threaded through as --stdlib-path so
// fixture-local package imports (the same headers compileBrava already
// honours) bind during the link phase too. Without this, a
// compile-and-run test that imports a fixture-only stdlib package
// could pass the parse/check stage but fail to link.
func buildLLVM(bravac, srcPath, stdlibPath, proveHdr string, debugHeap bool, extra ...string) (string, string, error) {
	dir, err := os.MkdirTemp("", "verify-llvm-*")
	if err != nil {
		return "", "", err
	}
	seed := newCoreSeed(srcPath, stdlibPath, proveHdr, debugHeap, extra)
	seed.seedInto(dir)
	exe, stderr, err := buildLLVMIn(dir, nil, bravac, srcPath, stdlibPath, proveHdr, debugHeap, extra...)
	if err == nil {
		seed.publish(dir)
	}
	return exe, stderr, err
}

// buildLLVMTwice is the `#@build-twice: TRUE` build (finding #1352): the
// program is built into one directory twice, so the second build finds the
// first's .bravai interfaces current and reads every unit it can from them
// (cmd/bravac interface_unit.go) instead of from source. The second build's
// executable is returned.
func buildLLVMTwice(bravac, srcPath, stdlibPath, proveHdr string, debugHeap bool, extra ...string) (string, string, error) {
	dir, err := os.MkdirTemp("", "verify-llvm-*")
	if err != nil {
		return "", "", err
	}
	_, stderr1, err := buildLLVMIn(dir, nil, bravac, srcPath, stdlibPath, proveHdr, debugHeap, extra...)
	if err != nil {
		return "", "first build: " + stderr1, err
	}
	exe, stderr2, err := buildLLVMIn(dir, []string{"BRAVAC_TRACE_IFACE=1"}, bravac, srcPath, stdlibPath, proveHdr, debugHeap, extra...)
	if err != nil {
		return "", "second build: " + stderr2, err
	}
	if !strings.Contains(stderr2, "read from its interface") {
		os.RemoveAll(dir)
		return "", "second build read no unit from its .bravai interface: " + stderr2, fmt.Errorf("build-twice: no interface was read")
	}
	return exe, stderr2, nil
}

// runtimeObjectFor is the runtime object a build with bravac links, and the
// environment the build takes on this host (the Linux host builds for its
// own target).
func runtimeObjectFor(bravac string) (string, []string) {
	bravacDir := filepath.Dir(filepath.Dir(bravac))
	runtimeObj := filepath.Join(bravacDir, "runtime", "runtime.obj")
	var cmdEnv []string
	if runtime.GOOS == "linux" {
		// the Linux target's runtime (llvm_compiler/rt.sh)
		runtimeObj = filepath.Join(bravacDir, "Runtime", "linux-x86_64", "runtime.obj")
		cmdEnv = append(cmdEnv, "BRAVAC_FORCE_TARGET=x86_64-unknown-linux-gnu")
	}
	return runtimeObj, cmdEnv
}

// buildLLVMIn is buildLLVM into the existing directory dir; on failure it
// removes dir.
func buildLLVMIn(dir string, env []string, bravac, srcPath, stdlibPath, proveHdr string, debugHeap bool, extra ...string) (string, string, error) {
	runtimeObj, cmdEnv := runtimeObjectFor(bravac)
	exeName := "out"
	pre := proveArgs(proveHdr)
	if debugHeap {
		// `#@heap-live-max:` links the guarded debug runtime, whose
		// exit report heapLiveWithin reads (docs/debug_heap.md).
		pre = append(pre, "--debug-heap")
	}
	pre = append(pre, extra...)
	cmd := exec.Command(bravac, append(pre, buildLLVMArgs(dir, runtimeObj, exeName, stdlibPath, srcPath)...)...)
	if env = append(env, cmdEnv...); len(env) > 0 {
		cmd.Env = append(os.Environ(), env...)
	}
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	timedOut, err := runGuarded(cmd, buildTimeout, 0)
	exe := filepath.Join(dir, exeName+exeSuffix())
	if timedOut {
		// Lead with the timeout so the harness_error row names it.
		err = fmt.Errorf("bravac --link %s timed out after %v; process tree killed: %w", srcPath, buildTimeout, err)
		os.RemoveAll(dir)
		return "", "brava-verify: " + err.Error() + "\n" + stderr.String(), err
	}
	if err != nil {
		os.RemoveAll(dir)
		return "", stderr.String(), err
	}
	if _, ferr := os.Stat(exe); ferr != nil {
		os.RemoveAll(dir)
		return "", stderr.String(), fmt.Errorf("bravac --link produced no exe: %w", ferr)
	}
	return exe, stderr.String(), nil
}

// imageHoldsNot checks `#@expect-image-not:` (R-14-REACH-1): the linker's
// map of the image, written beside it, names no function of a listed
// symbol, nor a variant of one (`.leaf`, `.nr`, a clone `.<n>`). A map that
// is missing, or that does not name the entry, fails the check, so it cannot
// pass for want of evidence. It returns why the image fails, or "".
func imageHoldsNot(h *headerparse.Header, exe string) string {
	not := h.All("expect-image-not")
	if len(not) == 0 {
		return ""
	}
	data, err := os.ReadFile(strings.TrimSuffix(exe, filepath.Ext(exe)) + ".map")
	if err != nil {
		return "expect-image-not: the image has no linker map: " + err.Error()
	}
	syms := map[string]bool{}
	for _, ln := range strings.Split(string(data), "\n") {
		if f := strings.Fields(ln); len(f) >= 4 && strings.HasPrefix(f[1], "brava_") {
			syms[f[1]] = true
		}
	}
	if !syms["brava_main"] {
		return "expect-image-not: the linker map does not name brava_main"
	}
	var held []string
	for _, want := range not {
		want = strings.TrimSpace(want)
		for s := range syms {
			if s == want || strings.HasPrefix(s, want+".") {
				held = append(held, s)
			}
		}
	}
	if len(held) == 0 {
		return ""
	}
	sort.Strings(held)
	return "expect-image-not: the image holds " + strings.Join(held, ", ")
}

// debugHeapAll is --debug-heap: every compile-and-run fixture links the
// guarded debug runtime (W7 of docs/spec/design/rc_reliability.md).
var debugHeapAll bool

// heapLiveReport reads the debug heap's exit report `debug-heap live <n>`
// from a run's stderr; -1 when there is none (the production runtime, or
// main did not end normally).
func heapLiveReport(stderr string) int {
	const tag = "debug-heap live "
	at := strings.LastIndex(stderr, tag)
	if at < 0 {
		return -1
	}
	rest := stderr[at+len(tag):]
	if nl := strings.IndexAny(rest, "\r\n"); nl >= 0 {
		rest = rest[:nl]
	}
	n, err := strconv.Atoi(strings.TrimSpace(rest))
	if err != nil {
		return -1
	}
	return n
}

// debugHeapSummary writes runDir/debug_heap_live.txt (one line per fixture
// with an exit report: live blocks, then the fixture) and returns the
// one-line summary of a --debug-heap run.
func debugHeapSummary(runDir string, results []testResult) string {
	var b strings.Builder
	reported, total, max, violations := 0, 0, -1, 0
	maxAt := ""
	for _, r := range results {
		if strings.HasPrefix(r.Message, "debug-heap VIOLATION") {
			violations++
		}
		n := heapLiveReport(r.Stderr)
		if n < 0 {
			continue
		}
		reported++
		total += n
		if n > max {
			max, maxAt = n, filepath.ToSlash(r.Path)
		}
		fmt.Fprintf(&b, "%d %s\n", n, filepath.ToSlash(r.Path))
	}
	_ = os.WriteFile(filepath.Join(runDir, "debug_heap_live.txt"), []byte(b.String()), 0o644)
	return fmt.Sprintf("verify: debug-heap reported=%d live_total=%d live_max=%d (%s) violations=%d",
		reported, total, max, maxAt, violations)
}

// subsetTests keeps the tests under the directories listed in file (one
// per line, relative to verification/tests/<layer>/; blank lines and `#`
// comments ignored), less those a `!path` line names (a fixture file or a
// directory). A line that matches no fixture is an error, so the subset
// cannot silently shrink or an exclusion outlive its fixture.
func subsetTests(repo, layer, file string, tests []string) ([]string, error) {
	data, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	base := filepath.Join(repo, "verification", "tests", layer)
	under := func(t, rel string) bool {
		p := filepath.Clean(filepath.Join(base, filepath.FromSlash(rel)))
		t = filepath.Clean(t)
		return t == p || strings.HasPrefix(t, p+string(filepath.Separator))
	}
	var include, exclude []string
	for _, ln := range strings.Split(string(data), "\n") {
		ln = strings.TrimSpace(ln)
		if i := strings.Index(ln, "#"); i >= 0 {
			ln = strings.TrimSpace(ln[:i])
		}
		switch {
		case ln == "":
		case strings.HasPrefix(ln, "!"):
			exclude = append(exclude, strings.TrimSpace(ln[1:]))
		default:
			include = append(include, ln)
		}
	}
	for _, rel := range append(append([]string(nil), include...), exclude...) {
		n := 0
		for _, t := range tests {
			if under(t, rel) {
				n++
			}
		}
		if n == 0 {
			return nil, fmt.Errorf("--subset %s: %q matches no %s fixture", file, rel, layer)
		}
	}
	var keep []string
	for _, t := range tests {
		in := false
		for _, rel := range include {
			in = in || under(t, rel)
		}
		for _, rel := range exclude {
			in = in && !under(t, rel)
		}
		if in {
			keep = append(keep, t)
		}
	}
	return keep, nil
}

// wideFreed checks a debug-heap exit report (a fixture linked with the
// guarded runtime: `--debug-heap` or `#@heap-live-max:`) for Wide boxes
// still live when main ends: since phase P3 every Wide box (a 128-bit or
// optional value kept behind a word-sized slot) is counted and freed at its
// last drop, so one live at exit is a leak, whatever the fixture's bound.
// ok is true without a report or without a Wide line.
func wideFreed(stderr string) (string, bool) {
	return kindFreed(stderr, "Wide", "Wide boxes live at exit (every Wide box is counted since phase P3; a live one is a leak)")
}

// stringFreed is wideFreed for Strings: every String is counted in its
// Store header and freed at its last drop (a literal's storage is static,
// never in the report), so one live at exit is a leak. A String is a
// List(CodePoint) (R-03-STRING-4): the ones the program builds carry that
// List's descriptor record (`debug-heap type List(CodePoint) <n>`). The
// ones the runtime builds carry the raw-seq kind every runtime-built List
// of scalars carries (`raw-collection`), bounded with the rest of the
// heap by `#@heap-live-max`.
func stringFreed(stderr string) (string, bool) {
	n, msg, ok := stringLive(stderr)
	if !ok {
		return msg, false
	}
	if n > 0 {
		return fmt.Sprintf("debug-heap: %d Strings live at exit (every String is counted; a live one is a leak)", n), false
	}
	return "", true
}

// stringLive sums the exit report's live Strings (stringFreed's lines).
func stringLive(stderr string) (int, string, bool) {
	total := 0
	for _, tag := range []string{"debug-heap type List(CodePoint) "} {
		at := strings.LastIndex(stderr, tag)
		if at < 0 {
			continue
		}
		rest := stderr[at+len(tag):]
		if nl := strings.IndexAny(rest, "\r\n"); nl >= 0 {
			rest = rest[:nl]
		}
		n, err := strconv.Atoi(strings.TrimSpace(rest))
		if err != nil {
			return 0, fmt.Sprintf("debug-heap: unreadable String line %q", rest), false
		}
		total += n
	}
	return total, "", true
}

// stringFreedWithin is stringFreed, less the Strings a fixture's
// `#@string-live-max: <n> #<finding>` allows: the leak of an open finding
// whose value holds them (the directive must name it; the count may not
// exceed n).
func stringFreedWithin(h *headerparse.Header, stderr string) (string, bool) {
	want, has := h.First("string-live-max")
	if !has {
		return stringFreed(stderr)
	}
	f := strings.Fields(want)
	max, err := 0, error(nil)
	if len(f) >= 1 {
		max, err = strconv.Atoi(f[0])
	}
	if len(f) < 2 || err != nil || max < 0 || !strings.HasPrefix(f[1], "#") {
		return fmt.Sprintf("bad string-live-max %q (want a count and the finding that keeps them: `3 #1136`)", want), false
	}
	n, msg, ok := stringLive(stderr)
	if !ok {
		return msg, false
	}
	if n > max {
		return fmt.Sprintf("debug-heap: %d Strings live at exit, string-live-max %d (%s)", n, max, f[1]), false
	}
	return "", true
}

// kindFreed reads the exit report's `debug-heap kind <kind> <n>` line: ok
// without a report or without the line, or with n = 0; else what the
// message says, n first.
func kindFreed(stderr, kind, what string) (string, bool) {
	tag := "debug-heap kind " + kind + " "
	at := strings.LastIndex(stderr, tag)
	if at < 0 {
		return "", true
	}
	rest := stderr[at+len(tag):]
	if nl := strings.IndexAny(rest, "\r\n"); nl >= 0 {
		rest = rest[:nl]
	}
	n, err := strconv.Atoi(strings.TrimSpace(rest))
	if err != nil {
		return fmt.Sprintf("debug-heap: unreadable %s line %q", kind, rest), false
	}
	if n > 0 {
		return fmt.Sprintf("debug-heap: %d %s", n, what), false
	}
	return "", true
}

// guardedHeap reports whether the fixture's header asks for the guarded
// debug runtime (docs/debug_heap.md): `#@heap-live-max:` and
// `#@alloc-count:` read its exit report.
func guardedHeap(h *headerparse.Header) bool {
	return h.Has("heap-live-max") || h.Has("alloc-count")
}

// allocCountsMatch checks each `#@alloc-count: N Type` (the in-place
// guarantee's gate, R-00-MUTABLE-18): the guarded runtime's exit report
// writes `debug-heap acquired <Type> <n>` for every described type whose
// values the run acquired, n each construction and each copy, never a
// seq's growth; the fixture passes when n == N for every directive (a type
// without a line was acquired 0 times). ok is true without the header.
func allocCountsMatch(h *headerparse.Header, stderr string) (string, bool) {
	ds := h.All("alloc-count")
	if len(ds) == 0 {
		return "", true
	}
	if !strings.Contains(stderr, "debug-heap live ") {
		return "alloc-count: no debug-heap exit report on stderr (main did not end normally, or the debug runtime was not linked)", false
	}
	acquired := map[string]int{}
	for _, line := range strings.Split(stderr, "\n") {
		rest, ok := strings.CutPrefix(strings.TrimRight(line, "\r"), "debug-heap acquired ")
		if !ok {
			continue
		}
		sp := strings.LastIndexByte(rest, ' ')
		if sp < 0 {
			return fmt.Sprintf("alloc-count: unreadable report line %q", line), false
		}
		n, err := strconv.Atoi(rest[sp+1:])
		if err != nil {
			return fmt.Sprintf("alloc-count: unreadable report line %q", line), false
		}
		acquired[rest[:sp]] += n
	}
	var bad []string
	for _, d := range ds {
		a, err := headerparse.ParseAllocCount(d)
		if err != nil {
			return err.Error(), false
		}
		if got := acquired[a.Type]; got != a.N {
			bad = append(bad, fmt.Sprintf("%s acquired %d, want %d", a.Type, got, a.N))
		}
	}
	if len(bad) > 0 {
		return "alloc-count: " + strings.Join(bad, "; "), false
	}
	return "", true
}

// heapLiveWithin checks `#@heap-live-max: N` (W7 of docs/spec/design/rc_reliability.md): the
// guarded debug runtime writes `debug-heap live <n>` to stderr when main
// ends, n the heap blocks allocated and not freed; the fixture passes when
// n <= N. A fixture states N as a bound well under what its loop would
// leak, so a leak per iteration fails it whatever the fixed baseline (the
// runtime's own start-up allocations) is. ok is true without the header.
func heapLiveWithin(h *headerparse.Header, stderr string) (string, bool) {
	want, has := h.First("heap-live-max")
	if !has {
		return "", true
	}
	max, err := strconv.Atoi(strings.TrimSpace(want))
	if err != nil || max < 0 {
		return fmt.Sprintf("bad heap-live-max %q (want a count)", want), false
	}
	const tag = "debug-heap live "
	at := strings.LastIndex(stderr, tag)
	if at < 0 {
		return "heap-live-max: no `debug-heap live` exit report on stderr (main did not end normally, or the debug runtime was not linked)", false
	}
	rest := stderr[at+len(tag):]
	if nl := strings.IndexAny(rest, "\r\n"); nl >= 0 {
		rest = rest[:nl]
	}
	n, err := strconv.Atoi(strings.TrimSpace(rest))
	if err != nil {
		return fmt.Sprintf("heap-live-max: unreadable exit report %q", rest), false
	}
	if n > max {
		return fmt.Sprintf("heap-live-max: %d heap blocks live at exit, bound %d", n, max), false
	}
	return "", true
}

// llvmTool resolves the absolute path to an LLVM toolchain binary,
// preferring an explicit BRAVA_LLVM_BIN env var, then PATH, then the
// canonical Windows install location.
// linkerName is the platform's linker: lld-link for Windows, ld.lld for
// the Linux target; exeSuffix is its executables' extension.
func linkerName() string {
	if runtime.GOOS == "linux" {
		return "ld.lld"
	}
	return "lld-link"
}

func exeSuffix() string {
	if runtime.GOOS == "windows" {
		return ".exe"
	}
	return ""
}

func llvmTool(name string) string {
	if dir := os.Getenv("BRAVA_LLVM_BIN"); dir != "" {
		p := filepath.Join(dir, name+exeSuffix())
		if _, err := os.Stat(p); err == nil {
			return p
		}
	}
	if p, err := exec.LookPath(name); err == nil {
		return p
	}
	return filepath.Join(`C:\Program Files\LLVM\bin`, name+".exe")
}

// buildGo writes goSrc to a fresh temp dir, invokes `go build`, returns
// the produced executable path on success.
func buildGo(goSrc string) (string, string, error) {
	dir, err := os.MkdirTemp("", "verify-build-*")
	if err != nil {
		return "", "", err
	}
	goFile := filepath.Join(dir, "main.go")
	if err := os.WriteFile(goFile, []byte(goSrc), 0o644); err != nil {
		os.RemoveAll(dir)
		return "", "", err
	}
	exe := filepath.Join(dir, "out")
	if runtime.GOOS == "windows" {
		exe += ".exe"
	}
	var stderr bytes.Buffer
	cmd := exec.Command("go", "build", "-o", exe, goFile)
	cmd.Stderr = &stderr
	if timedOut, gerr := runGuarded(cmd, buildTimeout, 0); timedOut {
		err = fmt.Errorf("go build timed out after %v; process tree killed: %w", buildTimeout, gerr)
		fmt.Fprintf(&stderr, "brava-verify: %v\n", err)
	} else {
		err = gerr
	}
	if err != nil {
		os.RemoveAll(dir)
		return "", stderr.String(), err
	}
	return exe, stderr.String(), nil
}

type diag struct {
	Code string
	Line int
	Col  int
}

// posString renders an expected position: "L:C", or "L" for a
// line-only expectation.
func posString(d diag) string {
	if d.Col == 0 {
		return strconv.Itoa(d.Line)
	}
	return fmt.Sprintf("%d:%d", d.Line, d.Col)
}

// emittedPositions lists every position at which code was emitted.
func emittedPositions(emitted []diag, code string) string {
	var ps []string
	for _, e := range emitted {
		if e.Code == code {
			ps = append(ps, fmt.Sprintf("%d:%d", e.Line, e.Col))
		}
	}
	return strings.Join(ps, ", ")
}

func codePresent(emitted []diag, code string) bool {
	for _, e := range emitted {
		if e.Code == code {
			return true
		}
	}
	return false
}

func collectExpectedCodes(expected []diag) []string {
	seen := map[string]bool{}
	var out []string
	for _, d := range expected {
		if seen[d.Code] {
			continue
		}
		seen[d.Code] = true
		out = append(out, d.Code)
	}
	sort.Strings(out)
	return out
}

var diagPattern = regexp.MustCompile(`((?:E_[A-Z][A-Z0-9_]*|[EW][0-9]+))(?:\s+at\s+(\d+):(\d+))?`)

// emittedLinePattern matches diagnostic lines bravac emits in the form
//
//	path:LINE:COL: error CODE: message
//	path:LINE:COL: warning CODE: message
//
// (the bracketed `error [CODE]:` spelling is accepted too). Before
// finding #607 only the bracketed spelling matched, so every emitted
// diagnostic lost its position.
var emittedLinePattern = regexp.MustCompile(`:(\d+):(\d+):\s+(?:error|warning)\s+(?:\[((?:E_[A-Z][A-Z0-9_]*|[EW][0-9]+))\]|((?:E_[A-Z][A-Z0-9_]*|[EW][0-9]+)):)`)

// parseExpectedDiagnostics reads every #@expect-diagnostic: line. Value
// syntax (headerparse.ParseExpectDiagnostic): "E_RANGE" (code only),
// "E_RANGE @ 7:12" (exact line and column), "E_RANGE @ 7" (line only);
// "at" is accepted in place of "@". headerparse.Validate has already
// rejected malformed values, so a parse error here is unreachable.
func parseExpectedDiagnostics(h *headerparse.Header) []diag {
	var out []diag
	for _, line := range h.All("expect-diagnostic") {
		e, err := headerparse.ParseExpectDiagnostic(line)
		if err != nil {
			continue
		}
		out = append(out, diag{Code: e.Code, Line: e.Line, Col: e.Col})
	}
	return out
}

// parseEmittedDiagnostics scans bravac stderr for diagnostic codes,
// preferring the prefixed-line form so line:col are captured.
func parseEmittedDiagnostics(stderr string) []diag {
	var out []diag
	consumed := map[int]bool{}
	for _, m := range emittedLinePattern.FindAllStringSubmatchIndex(stderr, -1) {
		line, _ := strconv.Atoi(stderr[m[2]:m[3]])
		col, _ := strconv.Atoi(stderr[m[4]:m[5]])
		var code string
		if m[6] >= 0 {
			code = stderr[m[6]:m[7]]
		} else {
			code = stderr[m[8]:m[9]]
		}
		out = append(out, diag{Code: code, Line: line, Col: col})
		for i := m[0]; i < m[1]; i++ {
			consumed[i] = true
		}
	}
	for _, m := range diagPattern.FindAllStringSubmatchIndex(stderr, -1) {
		if consumed[m[0]] {
			continue
		}
		d := diag{Code: stderr[m[2]:m[3]]}
		if m[4] >= 0 {
			d.Line, _ = strconv.Atoi(stderr[m[4]:m[5]])
			d.Col, _ = strconv.Atoi(stderr[m[6]:m[7]])
		}
		out = append(out, d)
	}
	return out
}

func firstLine(s string) string {
	if i := strings.IndexByte(s, '\n'); i >= 0 {
		return s[:i]
	}
	return s
}

func errsToString(errs []error) string {
	parts := make([]string, len(errs))
	for i, e := range errs {
		parts[i] = e.Error()
	}
	return strings.Join(parts, "; ")
}

// writeRunArtefacts produces the §11 schema:
//
//	summary.csv: test_id, rule_ids, outcome, pass, layer, mode, path, duration_ms
//	summary.md:  human-readable per-test table
//	stderr/*.log, stdout/*.log: per-test capture
//	env.json:    GOOS/GOARCH/timestamp
func writeRunArtefacts(runDir, layer string, results []testResult) {
	// summary.csv (canonical, schema is normative).
	var csv bytes.Buffer
	fmt.Fprintln(&csv, "test_id,rule_ids,outcome,pass,layer,mode,path,duration_ms")
	for _, r := range results {
		fmt.Fprintf(&csv, "%s,%s,%s,%v,%s,%s,%s,%d\n",
			csvEscape(r.TestID),
			csvEscape(strings.Join(r.RuleIDs, " ")),
			r.Outcome,
			r.Pass,
			r.Layer,
			r.Mode,
			csvEscape(filepath.ToSlash(r.Path)),
			r.DurationMS,
		)
	}
	os.WriteFile(filepath.Join(runDir, "summary.csv"), csv.Bytes(), 0o644)

	// summary.md (human view).
	var md strings.Builder
	fmt.Fprintf(&md, "# verify run — layer=%s\n\n", layer)
	fmt.Fprintln(&md, "| test_id | outcome | pass | mode | duration_ms |")
	fmt.Fprintln(&md, "|---|---|---|---|---:|")
	for _, r := range results {
		fmt.Fprintf(&md, "| %s | %s | %v | %s | %d |\n",
			r.TestID, r.Outcome, r.Pass, r.Mode, r.DurationMS)
	}
	os.WriteFile(filepath.Join(runDir, "summary.md"), []byte(md.String()), 0o644)

	// pass_fail.json (used by some smoke checks).
	pf := map[string]bool{}
	for _, r := range results {
		pf[r.TestID] = r.Pass
	}
	b, _ := json.MarshalIndent(pf, "", "  ")
	os.WriteFile(filepath.Join(runDir, "pass_fail.json"), append(b, '\n'), 0o644)

	// Per-test logs.
	for _, r := range results {
		safeID := strings.NewReplacer("/", "_", string(filepath.Separator), "_").Replace(r.TestID)
		logText := r.Stderr
		if r.Outcome == OutcomeHarnessError && r.Message != "" {
			// A harness error's reason is otherwise lost (it is in no other
			// output); keep it with the test's stderr.
			logText += "\n[harness_error] " + r.Message + "\n"
		} else if !r.Pass && r.Message != "" {
			// So is a failed run's exit code (a crash prints nothing).
			logText += "\n[" + r.Outcome + "] " + r.Message + "\n"
		}
		if logText != "" {
			os.WriteFile(filepath.Join(runDir, "stderr", safeID+".log"), []byte(logText), 0o644)
		}
		if r.Stdout != "" {
			os.WriteFile(filepath.Join(runDir, "stdout", safeID+".log"), []byte(r.Stdout), 0o644)
		}
	}

	env := map[string]string{
		"goos":   runtime.GOOS,
		"goarch": runtime.GOARCH,
		"time":   time.Now().UTC().Format(time.RFC3339),
	}
	eb, _ := json.MarshalIndent(env, "", "  ")
	os.WriteFile(filepath.Join(runDir, "env.json"), append(eb, '\n'), 0o644)
}

// csvEscape quotes a CSV field if it contains a comma, quote, or newline.
func csvEscape(s string) string {
	if !strings.ContainsAny(s, ",\"\n") {
		return s
	}
	return `"` + strings.ReplaceAll(s, `"`, `""`) + `"`
}
