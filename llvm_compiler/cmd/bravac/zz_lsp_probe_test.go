package main

// Temporary measurement harness for docs/spec/design/language_server_design.md (§13):
// check latency with a warm Core cache, and how resolve/check behave on
// broken input. Skipped unless BRAVA_LSP_PROBE=1:
//   BRAVA_LSP_PROBE=1 go test ./cmd/bravac/ -run LSPProbe -v -count=1
// Results of 2026-12-15 are in docs/spec/design/language_server_design.md §13.

import (
	"fmt"
	"math/rand"
	"os"
	"path/filepath"
	"runtime/debug"
	"strings"
	"testing"
	"time"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

var lspProbeExamples = []string{"forex", "json", "orderbook", "astar", "graph", "flight", "database"}

func lspProbeCtx(t *testing.T, src string) *compileContext {
	t.Helper()
	stdlib, _ := filepath.Abs(filepath.Join("..", "..", "..", "standard_source"))
	f := flags{checkOnly: true, stdlibPath: stdlib}
	f.runner = toolRunner(f.toolTimeout)
	f.capture = toolCapture(f.toolTimeout)
	manifest, err := resolveManifest(f, src)
	if err != nil {
		t.Fatalf("manifest %s: %v", src, err)
	}
	libRoots, err := manifestRoots(manifest, src)
	if err != nil {
		t.Fatalf("roots %s: %v", src, err)
	}
	if len(libRoots) > 0 {
		f.extraStdlibPaths = append(f.extraStdlibPaths, libRoots...)
	}
	return &compileContext{
		stdlibPath:    f.stdlibPath,
		stdlibRoots:   buildStdlibRoots(f),
		flags:         f,
		compiledFiles: make(map[string]*compiledFile),
		inProgress:    make(map[string]bool),
		Manifest:      manifest,
	}
}

func lspProbeSrc(name string) string {
	p, _ := filepath.Abs(filepath.Join("..", "..", "..", "examples", name, name+".brava"))
	return p
}

// dropUser removes the program's own units (not Core) from the cache;
// entryOnly keeps the program's packages and drops only the entry file.
func dropUser(ctx *compileContext, entry string, entryOnly bool) {
	for k, cf := range ctx.compiledFiles {
		if entryOnly {
			if k == entry {
				delete(ctx.compiledFiles, k)
			}
			continue
		}
		_ = cf
		if !strings.Contains(strings.ToLower(k), "standard_source") {
			delete(ctx.compiledFiles, k)
		}
	}
}

func lspProbeGate(t *testing.T) {
	if os.Getenv("BRAVA_LSP_PROBE") != "1" {
		t.Skip("set BRAVA_LSP_PROBE=1 to run the language-server measurements")
	}
}

func TestLSPProbeLatency(t *testing.T) {
	lspProbeGate(t)
	for _, name := range lspProbeExamples {
		src := lspProbeSrc(name)
		ctx := lspProbeCtx(t, src)
		t0 := time.Now()
		if _, err := compileOne(src, ctx, false); err != nil {
			t.Fatalf("%s cold: %v", name, err)
		}
		cold := time.Since(t0)
		users, core := 0, 0
		for k, cf := range ctx.compiledFiles {
			_ = k
			if cf.isStdlib && strings.Contains(strings.ToLower(cf.srcPath), "standard_source") {
				core++
			} else {
				users++
			}
		}
		var entry, whole time.Duration
		for i := 0; i < 3; i++ {
			dropUser(ctx, src, true)
			t1 := time.Now()
			if _, err := compileOne(src, ctx, false); err != nil {
				t.Fatalf("%s warm entry: %v", name, err)
			}
			if d := time.Since(t1); i == 0 || d < entry {
				entry = d
			}
			dropUser(ctx, src, false)
			t2 := time.Now()
			if _, err := compileOne(src, ctx, false); err != nil {
				t.Fatalf("%s warm whole: %v", name, err)
			}
			if d := time.Since(t2); i == 0 || d < whole {
				whole = d
			}
		}
		t.Logf("LATENCY %-10s units: user=%d core=%d  cold=%v  warm(entry only)=%v  warm(all user units)=%v",
			name, users, core, cold.Round(time.Millisecond), entry.Round(time.Millisecond), whole.Round(time.Millisecond))
	}
}

type probeOutcome struct {
	parseErrs, otherErrs int
	refs                 int
	panicked             string
	elapsed              time.Duration
}

// checkBroken runs parse, resolve and check on text the way a server
// would: every pass runs whatever the earlier ones reported.
func checkBroken(ctx *compileContext, src string, text []byte) (out probeOutcome) {
	start := time.Now()
	defer func() {
		out.elapsed = time.Since(start)
		if r := recover(); r != nil {
			stack := string(debug.Stack())
			loc := ""
			for _, line := range strings.Split(stack, "\n") {
				l := strings.TrimSpace(line)
				if strings.Contains(l, "llvm_compiler/check/") || strings.Contains(l, "llvm_compiler/parse/") {
					loc = l
					break
				}
			}
			out.panicked = fmt.Sprintf("%v @ %s", r, loc)
		}
	}()
	file, pdiags := parse.Parse(text, src)
	for _, d := range pdiags {
		if d.Severity == diag.Error {
			out.parseErrs++
		}
	}
	stem := strings.TrimSuffix(filepath.Base(src), filepath.Ext(src))
	pkg, werr := wrapAsPackage(file, src, stem)
	if werr != nil {
		out.otherErrs++
		return
	}
	cr := check.NewCheckResult()
	cr.Effects = ctx.effectTable()
	universe := check.BuildUniverse()
	scope, rdiags := check.ResolveWithLoader(pkg, universe, cr, &driverLoader{ctx: ctx})
	cdiags := check.CheckWithOptions(pkg, scope, cr, false)
	for _, d := range append(rdiags, cdiags...) {
		if d.Severity == diag.Error {
			out.otherErrs++
		}
	}
	out.refs = len(cr.Refs)
	return
}

func mutate(r *rand.Rand, text []byte) (string, []byte) {
	s := string(text)
	switch r.Intn(4) {
	case 0: // truncate (typing at the end of a half-written file)
		at := r.Intn(len(s))
		return fmt.Sprintf("truncate@%d", at), []byte(s[:at])
	case 1: // delete one line
		lines := strings.Split(s, "\n")
		i := r.Intn(len(lines))
		return fmt.Sprintf("delete line %d", i+1), []byte(strings.Join(append(lines[:i:i], lines[i+1:]...), "\n"))
	case 2: // delete a short run of characters (mid-edit)
		at := r.Intn(len(s))
		n := 1 + r.Intn(12)
		if at+n > len(s) {
			n = len(s) - at
		}
		return fmt.Sprintf("cut %d@%d", n, at), []byte(s[:at] + s[at+n:])
	default: // insert a half-typed token
		at := r.Intn(len(s))
		frag := []string{"found.", "x(", "if ", "end", ")", "@", "\"", "group(m, "}[r.Intn(8)]
		return fmt.Sprintf("insert %q@%d", frag, at), []byte(s[:at] + frag + s[at:])
	}
}

func TestLSPProbeBroken(t *testing.T) {
	lspProbeGate(t)
	const perExample = 300
	total, panics, noRefs := 0, 0, 0
	seen := map[string]int{}
	for _, name := range lspProbeExamples {
		src := lspProbeSrc(name)
		ctx := lspProbeCtx(t, src)
		if _, err := compileOne(src, ctx, false); err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		text, err := os.ReadFile(src)
		if err != nil {
			t.Fatal(err)
		}
		base := checkBroken(ctx, src, text)
		if base.panicked != "" || base.otherErrs+base.parseErrs != 0 {
			t.Fatalf("%s: clean text not clean: %+v", name, base)
		}
		r := rand.New(rand.NewSource(int64(len(name)) * 7919))
		var slowest time.Duration
		kept := map[string][2]int{}
		for i := 0; i < perExample; i++ {
			what, broken := mutate(r, text)
			o := checkBroken(ctx, src, broken)
			total++
			if o.elapsed > slowest {
				slowest = o.elapsed
			}
			if o.panicked != "" {
				panics++
				seen[o.panicked]++
				if seen[o.panicked] == 1 {
					t.Logf("PANIC %s [%s]: %s", name, what, o.panicked)
				}
			} else if o.refs == 0 {
				noRefs++
			}
			kind := strings.SplitN(strings.Fields(what)[0], "@", 2)[0]
			k := kept[kind]
			k[0] += o.refs * 100 / base.refs
			k[1]++
			kept[kind] = k
		}
		parts := []string{}
		for kind, k := range kept {
			parts = append(parts, fmt.Sprintf("%s=%d%%", kind, k[0]/k[1]))
		}
		t.Logf("BROKEN %-10s clean refs=%d  slowest broken check=%v  mean refs kept: %s", name, base.refs, slowest.Round(time.Millisecond), strings.Join(parts, " "))
	}
	t.Logf("BROKEN total=%d panics=%d (distinct %d) no-refs=%d", total, panics, len(seen), noRefs)
}
