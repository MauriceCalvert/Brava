// irvalidate is the canonical IR translation validator for the Brava
// LLVM compiler. It walks every test/ir/*.brava file and runs two
// tiers of validation against the compiled IR:
//
//	Tier 1 — CHECK directives: each "-- CHECK:" line in the source file
//	is parsed and applied as a substring assertion against the IR. This
//	mirrors what the go test runner does via coverage_test.go, but runs
//	standalone without the test harness.
//
//	Tier 2 — Structural assertions: per-file extra checks registered in
//	checks.go that go beyond substring presence. These verify properties
//	the CHECK system cannot express: ordering of IR blocks, absence of
//	wrong instructions, specific phi operand values, and cross-block
//	sequences that span multiple lines.
//
// The goal: given a Brava source file and its spec section, prove that
// the emitted IR is not merely non-empty (cmd/astenumerate) and not
// merely containing the right substrings (go test), but structurally
// correct per the prescription in specs/07_lowering.md.
//
// Usage (from llvm_compiler directory):
//
//	go run ./cmd/irvalidate
//	go run ./cmd/irvalidate -v       -- print IR for every file
//	go run ./cmd/irvalidate -f       -- print IR only on failure
//	go run ./cmd/irvalidate -t1      -- tier 1 (CHECK) only
//	go run ./cmd/irvalidate -t2      -- tier 2 (structural) only
package main

import (
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"bravac/check"
	"bravac/diag"
	"bravac/lower"
	"bravac/parse"
)

const irTestDir = "test/ir"

const (
	statusPass = "PASS"
	statusFail = "FAIL"
	statusSkip = "SKIP"
)

// unhandledMarker is the comment the lowerer historically appended to a
// fabricated no-op default arm (e.g. `add i64 x, 0 ; unhandled KW_XOR`),
// the silent-miscompile class that produced finding #221 (boolean xor)
// and finding #222 (the class). #222 replaced every such default with a
// hard compile-time panic; this guard keeps the class permanently dead
// by failing any emitted IR that still carries the marker, so a future
// regression that reintroduces a fabricated no-op is caught immediately
// rather than shipping plausible-but-wrong output.
const unhandledMarker = "; unhandled"

// hasUnhandledMarker reports whether emitted IR contains the fabricated
// no-op marker. Factored out so it is unit-testable both ways (clean IR
// passes; IR carrying the marker fails) without compiling a real source
// that emits it — which, post-#222, no source can.
func hasUnhandledMarker(ir string) bool {
	return strings.Contains(ir, unhandledMarker)
}

func main() {
	verbose := flag.Bool("v", false, "print emitted IR for every file")
	failOnly := flag.Bool("f", false, "print emitted IR only on failure")
	tier1Only := flag.Bool("t1", false, "run CHECK directives only")
	tier2Only := flag.Bool("t2", false, "run structural assertions only")
	flag.Parse()

	entries, err := os.ReadDir(irTestDir)
	if err != nil {
		fmt.Fprintf(os.Stderr, "cannot read %s: %v\n", irTestDir, err)
		os.Exit(1)
	}

	type result struct {
		file     string
		spec     string
		status   string
		failures []string
		ir       string
	}

	var results []result
	pass, fail, skip := 0, 0, 0

	for _, e := range entries {
		if e.IsDir() || filepath.Ext(e.Name()) != ".brava" {
			continue
		}
		path := filepath.Join(irTestDir, e.Name())
		src, err := os.ReadFile(path)
		if err != nil {
			continue
		}
		// Honour -- SKIP: directives.
		if containsLine(src, "-- SKIP:") {
			results = append(results, result{
				file: e.Name(), spec: specFor(e.Name()),
				status: statusSkip,
			})
			skip++
			continue
		}

		ir, compErr := compile(src, path)
		if compErr != nil {
			results = append(results, result{
				file: e.Name(), spec: specFor(e.Name()),
				status:   statusFail,
				failures: []string{"compile: " + compErr.Error()},
			})
			fail++
			continue
		}

		var failures []string

		// Tier 0 — universal guard (finding #222): the lowerer must never
		// fabricate a no-op `; unhandled` instruction. Any IR still carrying
		// the marker is a silent miscompile and fails unconditionally,
		// independent of per-file CHECK/structural assertions.
		if hasUnhandledMarker(ir) {
			failures = append(failures,
				"[T0] FORBIDDEN: emitted IR contains \""+unhandledMarker+
					"\" (lowerer fabricated a no-op default; finding #222)")
		}

		// Tier 1 — CHECK directives from the source file.
		if !*tier2Only {
			for _, a := range parseCheckDirectives(src) {
				if ok := a.fn(ir); ok != a.want {
					if a.want {
						failures = append(failures, "[T1] MISSING: "+a.desc)
					} else {
						failures = append(failures, "[T1] UNEXPECTED: "+a.desc)
					}
				}
			}
		}

		// Tier 2 — structural assertions from checks.go.
		if !*tier1Only {
			if fc, ok := extraChecks[e.Name()]; ok {
				for _, a := range fc.asserts {
					if ok := a.fn(ir); ok != a.want {
						if a.want {
							failures = append(failures, "[T2] MISSING: "+a.desc)
						} else {
							failures = append(failures, "[T2] UNEXPECTED: "+a.desc)
						}
					}
				}
			}
		}

		r := result{
			file: e.Name(),
			spec: specFor(e.Name()),
			ir:   ir,
		}
		if len(failures) == 0 {
			r.status = statusPass
			pass++
		} else {
			r.status = statusFail
			r.failures = failures
			fail++
		}
		results = append(results, r)
	}

	// Sort: FAIL first, then SKIP, then PASS, alpha within each group.
	order := map[string]int{statusFail: 0, statusSkip: 1, statusPass: 2}
	sort.SliceStable(results, func(i, j int) bool {
		oi, oj := order[results[i].status], order[results[j].status]
		if oi != oj {
			return oi < oj
		}
		return results[i].file < results[j].file
	})

	fmt.Printf("%-42s %-6s %s\n", "File", "Spec", "Status")
	fmt.Println(strings.Repeat("-", 70))
	for _, r := range results {
		fmt.Printf("%-42s %-6s %s\n", r.file, r.spec, r.status)
		for _, f := range r.failures {
			fmt.Printf("    ! %s\n", f)
		}
		if r.ir != "" && (*verbose || (*failOnly && r.status == statusFail)) {
			fmt.Println("  --- IR ---")
			for _, line := range strings.Split(r.ir, "\n") {
				fmt.Println("  " + line)
			}
			fmt.Println("  ----------")
		}
	}
	fmt.Println(strings.Repeat("-", 70))
	fmt.Printf("PASS: %d   FAIL: %d   SKIP: %d   TOTAL: %d\n",
		pass, fail, skip, len(results))
	if fail > 0 {
		os.Exit(1)
	}
}

// compile runs the full Brava front-end pipeline on src and returns
// the emitted LLVM IR text, or an error if any pass fails.
func compile(src []byte, name string) (string, error) {
	f, pdiags := parse.Parse(src, name)
	if diag.HasErrors(pdiags) {
		return "", fmt.Errorf("%s", diag.Report(pdiags, src))
	}
	cr := check.NewCheckResult()
	parsePkg := parse.ProgramUnitPackage(f, "", name)
	pkg, rdiags := check.Resolve(parsePkg, check.BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		return "", fmt.Errorf("%s", diag.Report(rdiags, src))
	}
	if cdiags := check.Check(parsePkg, pkg, cr); diag.HasErrors(cdiags) {
		return "", fmt.Errorf("%s", diag.Report(cdiags, src))
	}
	return lower.Lower(parsePkg, cr), nil
}

// parseCheckDirectives extracts CHECK assertions from source lines.
//
//	-- CHECK: text      → must contain text
//	-- CHECK-LABEL: text → must contain text (treated same as CHECK)
//	-- CHECK-NOT: text  → must not contain text
func parseCheckDirectives(src []byte) []assertion {
	var out []assertion
	for _, raw := range strings.Split(string(src), "\n") {
		line := strings.TrimSpace(raw)
		switch {
		case strings.HasPrefix(line, "-- CHECK-NOT:"):
			pat := strings.TrimSpace(strings.TrimPrefix(line, "-- CHECK-NOT:"))
			out = append(out, mustNot("CHECK-NOT: "+pat, pat))
		case strings.HasPrefix(line, "-- CHECK-LABEL:"):
			pat := strings.TrimSpace(strings.TrimPrefix(line, "-- CHECK-LABEL:"))
			out = append(out, must("CHECK-LABEL: "+pat, pat))
		case strings.HasPrefix(line, "-- CHECK:"):
			pat := strings.TrimSpace(strings.TrimPrefix(line, "-- CHECK:"))
			out = append(out, must("CHECK: "+pat, pat))
		}
	}
	return out
}

// specFor maps a filename prefix to the most relevant spec section.
// Used purely for the report's Spec column.
func specFor(name string) string {
	switch {
	case strings.HasPrefix(name, "mod_"):
		return "§2"
	case strings.HasPrefix(name, "op_int_"):
		return "§6"
	case strings.HasPrefix(name, "op_real_"):
		return "§6"
	case strings.HasPrefix(name, "op_cmp_"):
		return "§6"
	case strings.HasPrefix(name, "op_bool_"):
		return "§6.4"
	case strings.HasPrefix(name, "op_rcmp_"):
		return "§6"
	case strings.HasPrefix(name, "op_exist"):
		return "§8"
	case strings.HasPrefix(name, "op_string_"):
		return "§6.5"
	case strings.HasPrefix(name, "expr_"):
		return "§6"
	case strings.HasPrefix(name, "stmt_if"):
		return "§7.1"
	case strings.HasPrefix(name, "stmt_while"):
		return "§7.2"
	case strings.HasPrefix(name, "stmt_for_range"):
		return "§7.3"
	case strings.HasPrefix(name, "stmt_for_seq"):
		return "§7.4"
	case strings.HasPrefix(name, "stmt_loop"):
		return "§7.6"
	case strings.HasPrefix(name, "stmt_case"):
		return "§7.2"
	case strings.HasPrefix(name, "stmt_return"):
		return "§4"
	case strings.HasPrefix(name, "stmt_mutable"):
		return "§7.9"
	case strings.HasPrefix(name, "stmt_compound"):
		return "§16.3"
	case strings.HasPrefix(name, "stmt_assert"):
		return "§16.2"
	case strings.HasPrefix(name, "stmt_panic"):
		return "§7"
	case strings.HasPrefix(name, "stmt_"):
		return "§7"
	case strings.HasPrefix(name, "decl_"):
		return "§4"
	case strings.HasPrefix(name, "flow_"):
		return "§7"
	case strings.HasPrefix(name, "type_"):
		return "§5"
	case strings.HasPrefix(name, "check_"):
		return "§14"
	}
	return "—"
}

// containsLine reports whether any line of src starts with (after
// trimming) the given prefix.
func containsLine(src []byte, prefix string) bool {
	for _, line := range strings.Split(string(src), "\n") {
		if strings.HasPrefix(strings.TrimSpace(line), prefix) {
			return true
		}
	}
	return false
}
