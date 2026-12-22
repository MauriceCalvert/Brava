// bravac is the Brava LLVM compiler driver. It orchestrates the full
// pipeline: scan → parse → resolve → check → lower → opt → llc →
// lld-link → .bravai. The design is specified in llvm_compiler/10_driver.md.
//
// Usage:
//
//	bravac [flags] source.brava
//
// With no flags, bravac emits the LLVM IR text to standard output.
// --check-only stops after type checking. --out writes .ll, .bc, .o,
// and .bravai files into the given directory. --link invokes lld-link
// against the runtime library to produce an executable.
package main

import (
	"bravac/oir/census"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"runtime/pprof"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"bravac/check"
	"bravac/core"
	"bravac/diag"
	"bravac/lower"
	"bravac/lower/facts"
	"bravac/lower/ir"
	"bravac/parse"
	pkgiface "bravac/pkg"
)

func main() {
	// BRAVAC_CPUPROFILE=FILE writes a CPU profile of this run (go tool pprof)
	if path := os.Getenv("BRAVAC_CPUPROFILE"); path != "" {
		if f, err := os.Create(path); err == nil {
			if pprof.StartCPUProfile(f) == nil {
				defer pprof.StopCPUProfile()
			}
		}
	}
	if err := run(os.Args[1:]); err != nil {
		pprof.StopCPUProfile()
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

type flags struct {
	serve       bool // --serve: the language-server query loop (serve.go)
	serveTrace  bool // --serve-trace: per-request timings on stderr
	checkOnly   bool
	dumpLayouts bool   // -dump-layouts: print check.LayoutOf of every declared group, class and union
	oirSpike    bool   // ownership-only census of the old spike (oir/census)
	oirStats    string // -oir-stats: per-function OIR records (JSON lines)
	oirCoverage bool   // -oir-coverage: the P4 OIR's per-function coverage (replaces -rc-coverage)
	oirExport   string // -oir-export: the Lean export of the unit's functions inside the fragment (W4)
	stopAfterIR bool
	// emitCore stops after checking and writes the program as Featherweight
	// core terms in JSON for the Lean reference interpreter (rationale 27 §8
	// plan stage 4; package core). Imported packages are only checked.
	emitCore bool
	// prove runs the proof layer (package prove, R-00-VERIFY-4/-7) after
	// checking and reports every undischarged obligation as E_UNPROVEN.
	// Off by default in phase 1 of finding #427. proveStdlib also proves
	// the stdlib packages the program loads; proveCore proves a core JSON
	// file (the agreement check against lean/featherweight).
	prove        bool
	proveStdlib  bool
	provePending string // --prove-pending: file listing units whose proof failures are warnings (#895)
	proveCore    string
	proveDump    bool
	proveReport  bool // --prove-report: one stdout line per proven or unproven function
	// emitProofCore: a directory; each proven unit's proof-mode core term
	// (the term the Go proof layer proves) is written there as
	// <stem>.<hash>.proof.json, for the agreement check against the Lean
	// reference (verification/tools/prove_agree.py, finding #910)
	emitProofCore string
	emitIR        bool
	cteStepLimit  int64
	out           string
	optLevel      string
	debugInfo     bool
	debugMode     bool
	keepChecks    bool
	loopReport    string
	loops         string
	// coreCache: a directory shared by every build, where each Core unit
	// is compiled and proven once (R-00-VERIFY-9) and reused by every
	// program built with the same configuration (coreCacheDir).
	coreCache string
	// buildRuntime: --build-runtime NAME (rtbuild.go)
	buildRuntime     string
	debugExpression  string
	debugAssignment  string
	debugValues      string
	debugFile        string
	debugLine        int
	debugColumn      int
	optPath          string
	llcPath          string
	link             bool
	linker           string
	exe              string
	runtime          string
	stdlibPath       string
	extraStdlibPaths []string
	// manifest is the explicit path passed via --manifest. Empty
	// triggers the default-discovery + in-memory-synthesis path in
	// resolveManifest (finding #63 M4 / R-14-MANIFEST-5).
	manifest string
	// target is the optional target-triple override applied when the
	// manifest is synthesised (no file present). When both --target
	// and a manifest file are supplied, the manifest's
	// `target_triple` field wins — the flag is a default, not a
	// post-load override.
	target string
	// warnLowering, when set, downgrades the lowerer's accumulated
	// diagnostics (l.errors) from the default hard E_LOWER to W_LOWER
	// warnings on stderr (an opt-out, finding #289; a refusal stays an
	// error). Off by default.
	warnLowering bool
	// debugHeap, when set, links the guarded debug runtime
	// (runtime_debug.obj) instead of runtime.obj — the -debug-heap
	// instrument (BRIEF 2026-87, Option B). It only affects the --link
	// step: the user/stdlib objects are runtime-agnostic, so the flag
	// simply redirects the runtime object the linker pulls in. Off by
	// default; the default build and ci.bat never set it, so the gate
	// always links the production runtime. The redirected object is
	// `runtime_debug.obj` sitting next to the `--runtime runtime.obj`
	// path (built by llvm_compiler/rt_debug.bat). See docs/debug_heap.md.
	debugHeap bool
	// testCellAlign: lower.Options.TestCellAlign (-test-cell-align)
	testCellAlign int
	// testInlineValues: lower.Options.TestInlineValues (-test-inline-values)
	testInlineValues int
	// testKeep: lower.Options.TestKeep (-test-keep)
	testKeep string
	// rcFree: the kinds whose storage is freed at the last drop
	// (-rc-free, docs/implement/rc_migration_plan.md 3.1): "counted,wide" (the default)
	// or "counted" (128-bit collection element boxes kept, P3's revert).
	rcFree string
	// promises: -promises, the program's promise mode
	// (docs/spec/design/llvm_facts_design.md 5.4): normal, none or check. A whole-program
	// setting: every unit, Core and the runtime included, is built in it.
	promises string
	// runtimeLibs: the directory of the import libraries the runtime
	// links with (kernel32.lib, ntdll.lib): --runtime's own, also when the
	// link takes another mode's runtime from a subdirectory
	runtimeLibs string
	// runtimeFacts: --runtime-facts, the runtime facts record to lower
	// against, instead of the one beside the runtime the link takes
	// (runtimeRecord)
	runtimeFacts string
	// instructionSet: -instruction-set, the x86-64 level of the build (B2;
	// a program's manifest `instruction_set`, R-14-MANIFEST-23, names it
	// otherwise); resolved by compile, "" until then. printTargetFlags:
	// --print-target-flags, print the level's opt and llc features (the
	// runtime scripts) and exit.
	instructionSet   string
	printTargetFlags bool
	// storeCheck, when set, scans that LLVM IR file (the whole runtime
	// module, after rt.bat splices in the hand-written runtime_*.ll) for
	// W1 and W2 of docs/spec/design/rc_reliability.md (lower.CheckStore) and exits; a
	// violation fails rt.bat.
	storeCheck string
	// stackProfile, when set, is an optimised runtime module (FILE.bc):
	// write its frame sizes and call graph to stackProfileOut and exit
	// (rt.bat, rt_debug.bat; the link-time stack bound reads the sidecar).
	stackProfile    string
	stackProfileOut string
	// runtimeUnit: the entry unit is the language runtime itself
	// (llvm_compiler/Runtime, or rt_debug.bat's overlay of it). Set only
	// by rt.bat and rt_debug.bat. The checker's runtime carve-outs
	// (CheckResult.RuntimeUnit) and the lowerer's runtime decisions
	// (lower.Options.Runtime: the `@brava_rt_` symbol prefix, no stack
	// check or panic site) follow this flag, never a package name
	// (finding #904).
	runtimeUnit bool
	// schedSeed: test-only scheduler seed (R-13-DET-1 fixtures): non-zero
	// forces one worker and makes the scheduler choose among the ready
	// tasks pseudo-randomly from the seed; 0 is the production order.
	schedSeed int64
	// callbackValues: the number of callback values the program may
	// construct (-callback-values, R-14-MANIFEST-24, R-16-CB-18); when
	// positive it wins over the manifest's `callback_values`.
	callbackValues int
	// memoryRegion: the bytes of memory region the program asks the
	// operating system for at start-up (-memory-region, R-14-MANIFEST-25,
	// R-16-REGION-1); when positive it wins over the manifest's
	// `memory_region`.
	memoryRegion int64
	// runner is the hook used to invoke external tools. It defaults
	// to runToolIfAvailable but tests can override it with a fake
	// that records invocations and returns canned results. This is
	// the only knob that separates production builds from tests.
	runner func(tool string, args ...string) error
	// capture runs an external tool and returns its standard error and output (the
	// stack bound reads llc's remarks, stackbound.go). It defaults to the
	// guarded production runner.
	capture func(tool string, args ...string) (string, error)
	// fakeTools: runner is a test's fake, which runs no tool and prints
	// nothing, so the link's frame remarks are absent by construction
	// (checkFrames refuses a link without them otherwise).
	fakeTools bool
	// toolTimeout bounds each external tool run (opt, llc, lld-link,
	// llvm-dlltool) when runner is the default. On expiry the tool's
	// whole process tree is killed and the run fails naming the tool
	// and its arguments. 0 disables the bound.
	toolTimeout time.Duration
}

// buildStdlibRoots returns the ordered list of stdlib search roots
// the loader consults. --stdlib-path entries come first (in flag
// order), then the default --stdlib root. Used by driverLoader for
// per-test fixture packages (BRIEF 15 stage 2.4 — file-or-directory
// probe on each root in turn).
func buildStdlibRoots(f flags) []string {
	roots := make([]string, 0, len(f.extraStdlibPaths)+1)
	roots = append(roots, f.extraStdlibPaths...)
	if f.stdlibPath != "" {
		roots = append(roots, f.stdlibPath)
	}
	return roots
}

// stringList collects repeated --stdlib-path flag values.
type stringList []string

func (sl *stringList) String() string { return strings.Join(*sl, string(os.PathListSeparator)) }
func (sl *stringList) Set(v string) error {
	if v == "" {
		return nil
	}
	abs, err := filepath.Abs(v)
	if err == nil {
		v = abs
	}
	*sl = append(*sl, v)
	return nil
}

// defaultStdlibPath returns the stdlib path bravac assumes when
// `--stdlib` is not supplied. The lookup walks up the directory
// chain starting at bravac.exe's directory, returning the first
// ancestor that contains a `standard_source/` sub-directory. If
// no ancestor has one, returns the immediate-sibling guess (so
// the eventual error message points somewhere reasonable).
//
// In a typical install bravac.exe is at
// `<repo>/llvm_compiler/bin/bravac.exe` and standard_source lives
// at `<repo>/standard_source/` — three levels up.
func defaultStdlibPath(argv0 string) string {
	abs, err := filepath.Abs(argv0)
	if err != nil {
		abs = argv0
	}
	dir := filepath.Dir(abs)
	for i := 0; i < 8; i++ {
		candidate := filepath.Join(dir, "standard_source")
		if info, err := os.Stat(candidate); err == nil && info.IsDir() {
			return candidate
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			break
		}
		dir = parent
	}
	return filepath.Join(filepath.Dir(abs), "standard_source")
}

// lowerWarningLines formats the lowerer's accumulated diagnostics as
// W_LOWER warning lines for --warn-lowering (finding #265). The lowerer
// carries no source positions, so each line is path-only. Kept separate
// from the emit loop so the format is unit-testable without a folding
// compile.
//
// As of the finding #289 flip, W_LOWER is the *opt-out* shape: the
// default surfacing is the hard E_LOWER below; --warn-lowering downgrades
// to these non-fatal warnings (used by the fold-enumeration sweep).
func lowerWarningLines(modPath string, diags []string) []string {
	if len(diags) == 0 {
		return nil
	}
	lines := make([]string, len(diags))
	for i, msg := range diags {
		lines[i] = fmt.Sprintf("%s: warning [W_LOWER]: %s", modPath, msg)
	}
	return lines
}

// lowerErrorLines formats the lowerer's accumulated diagnostics as hard
// E_LOWER error lines — the finding #289 default surfacing. A
// lowering fold (unknown call/ident, missing layout, …) is not a
// silent zero/null placeholder but a compile failure (§0
// verifiability). Path-only, like the warning shape.
func lowerErrorLines(modPath string, diags []string) []string {
	if len(diags) == 0 {
		return nil
	}
	lines := make([]string, len(diags))
	for i, msg := range diags {
		lines[i] = fmt.Sprintf("%s: error [E_LOWER]: %s", modPath, msg)
	}
	return lines
}

// readSourceFile reads one source file of a unit. The language server
// (--serve) points it at its document overlay so open, unsaved documents
// are what the compiler sees (docs/spec/design/language_server_design.md section 5.2); every
// other mode reads the disk.
var readSourceFile = os.ReadFile

// defaultInlineValues is the level of -test-inline-values a build gets when
// the flag is not given (value-representation step 7.8): everything the
// by-value passes hold. The flag keeps its name; 0 is the by-reference form.
const defaultInlineValues = 3

func run(args []string) error {
	var f flags
	fs := flag.NewFlagSet("bravac", flag.ContinueOnError)
	fs.BoolVar(&f.serve, "serve", false, "run the language-server query loop: one JSON request per line on stdin, one response per line on stdout")
	fs.BoolVar(&f.serveTrace, "serve-trace", false, "with --serve: write per-request timings to stderr")
	fs.BoolVar(&f.checkOnly, "check-only", false, "run through type checking only")
	fs.BoolVar(&f.dumpLayouts, "dump-layouts", false, "after checking, print the layout (docs/spec/design/value_representation_design.md) of every group, class and union each user unit declares")
	fs.BoolVar(&f.oirSpike, "oir-spike", false, "after checking, build the ownership IR of each function and print OIR JSON lines (read-only spike)")
	fs.StringVar(&f.oirStats, "oir-stats", "", "append one JSON record per function (accepted or refused, sizes, W3 results) to this file; \"{pid}\" expands")
	fs.StringVar(&f.oirExport, "oir-export", "", "write each unit's functions inside the Lean fragment as Counted programs (a JSON array) to this file; \"{unit}\" and \"{pid}\" expand (the W4 agreement test)")
	fs.BoolVar(&f.oirCoverage, "oir-coverage", false, "after checking, build the P4 OIR of every function of every unit (user and standard library) and print one OIRCOV JSON line per function: accepted, or the refusal's reason (replaces -rc-coverage)")
	fs.BoolVar(&f.stopAfterIR, "stop-after-ir", false, "emit .ll and .bravai then stop (skip opt/llc/link)")
	fs.BoolVar(&f.emitCore, "emit-core", false, "check, then write the program as Featherweight core JSON for lean/featherweight (to --out/<stem>.core.json, else stdout)")
	fs.BoolVar(&f.prove, "prove", true, "after checking, prove the absence of logic panics (R-00-VERIFY-4/-7) and report each undischarged obligation as E_UNPROVEN (on by default; --prove=false disables it)")
	fs.BoolVar(&f.proveStdlib, "prove-stdlib", false, "with --prove: also prove the stdlib packages the program loads")
	fs.StringVar(&f.provePending, "prove-pending", "", "with --prove: a file of package directories (one per line, relative to the repository root) whose unproven obligations are reported as warnings")
	fs.BoolVar(&f.proveReport, "prove-report", false, "with the proof layer: print `brava-prove: <file>:<line>:<col>: proven|unproven <function>` for every function of the unit on stdout (language-server proof status)")
	fs.BoolVar(&f.proveDump, "prove-dump", false, "with --prove: write the proof-mode core term of each proven unit to stdout (debugging the proof layer)")
	fs.StringVar(&f.emitProofCore, "emit-proof-core", "", "with --prove: write the proof-mode core term of each proven unit (the term the proof layer proves) to DIR/<stem>.<hash>.proof.json, for the Lean agreement check")
	fs.StringVar(&f.proveCore, "prove-core", "", "prove a Featherweight core JSON file (as `bravac --emit-core` writes it) and print the verdict as `featherweight run` does; no source file")
	fs.BoolVar(&f.emitIR, "emit-ir", false, "keep .ll file alongside .obj output")
	fs.Int64Var(&f.cteStepLimit, "cte-step-limit", 0, "compile-time-evaluation step budget for constant folding (0 = default 10,000,000; §12.9.1 R-12-CONST-7)")
	fs.StringVar(&f.out, "out", "", "output directory for .ll / .bc / .obj / .bravai files")
	fs.StringVar(&f.optLevel, "O", "2", "opt optimisation level (0,1,2,3)")
	for _, level := range []string{"0", "1", "2", "3"} {
		fs.Var(optFlag{level, &f.optLevel}, "O"+level, "set optimisation level to "+level)
	}
	fs.BoolVar(&f.debugInfo, "g", false, "emit DWARF source locations")
	fs.BoolVar(&f.debugMode, "debug-mode", false, "emit DWARF at -O0 and retain additional run-time checks")
	fs.StringVar(&f.buildRuntime, "build-runtime", "", "bring the runtime variant NAME (default, dwarf, linux-x86_64, none, check, avxfma, debug-heap, all) beside this bravac up to date and exit; a build that links a variant builds it on demand")
	fs.StringVar(&f.coreCache, "core-cache", "", "a directory shared by every build where each Core unit is compiled and proven once, keyed by the build configuration, and reused by every program (R-00-VERIFY-9)")
	fs.BoolVar(&f.keepChecks, "keep-checks", false, "keep the run-time check of every binding a proof discharged (the proof soundness sweep): a logic panic of a proven program is a missing obligation")
	fs.Var(reportFlag{&f.loopReport}, "loop-report", "report on stderr each `for` loop kept as specified by the loop pass, with the reason (`file:line: loop kept as specified: <code>`); \"all\" lists the versioned loops too")
	fs.StringVar(&f.loops, "loops", "on", "\"on\" versions the counted loops (oir/loops.go: a fast copy whose checks are decided before and after the loop, the loop as specified as its replay); \"shapes\" is \"on\" without the interval analysis (LR8); \"off\" keeps every loop as built")
	fs.StringVar(&f.debugExpression, "debug-expression", "", "check a read-only Brava expression and emit its JSON evaluation plan")
	fs.StringVar(&f.debugAssignment, "debug-check-assignment", "", "check one Brava assignment at a source location and emit a dry-run plan")
	fs.StringVar(&f.debugValues, "debug-values", "", "evaluate --debug-expression over the JSON frame values in this file (- reads standard input)")
	fs.StringVar(&f.debugFile, "debug-file", "", "source file at the stop location within a multi-file package")
	fs.IntVar(&f.debugLine, "debug-line", 0, "line at the debugger stop, starting from 1")
	fs.IntVar(&f.debugColumn, "debug-column", 1, "byte column at the debugger stop, starting from 1")
	fs.StringVar(&f.optPath, "opt", "opt", "path to LLVM opt binary")
	fs.StringVar(&f.llcPath, "llc", "llc", "path to LLVM llc binary")
	fs.BoolVar(&f.link, "link", false, "invoke lld-link to produce an executable")
	fs.StringVar(&f.linker, "linker", "lld-link", "override the linker path (default: lld-link)")
	fs.StringVar(&f.exe, "exe", "", "executable name without extension (default: source stem)")
	fs.StringVar(&f.runtime, "runtime", "", "path to runtime.obj (required for --link)")
	fs.StringVar(&f.instructionSet, "instruction-set", "", "the x86-64 instruction set: Level3 (default) or AvxFma; a program's manifest field instruction_set names it otherwise (R-14-MANIFEST-23)")
	fs.BoolVar(&f.printTargetFlags, "print-target-flags", false, "print the -mattr argument opt and llc take for -instruction-set and exit (the runtime scripts)")
	fs.StringVar(&f.runtimeFacts, "runtime-facts", "", "the runtime facts record to lower against (default: the one beside the runtime the link takes)")
	fs.StringVar(&f.stdlibPath, "stdlib", "", "path to standard_source/ directory (defaults to standard_source/ next to bravac.exe)")
	fs.Var((*stringList)(&f.extraStdlibPaths), "stdlib-path", "additional stdlib search root, consulted before --stdlib (repeatable)")
	fs.StringVar(&f.manifest, "manifest", "", "path to manifest.brava (default: ./manifest.brava if present, else synthesised in-memory)")
	fs.StringVar(&f.target, "target", "", "target triple for the default-synthesised manifest (ignored when a manifest file is loaded)")
	fs.BoolVar(&f.warnLowering, "warn-lowering", false, "downgrade lowering diagnostics (l.errors) from the default hard E_LOWER to non-fatal W_LOWER warnings on stderr")
	fs.DurationVar(&f.toolTimeout, "tool-timeout", defaultToolTimeout, "kill an external tool (opt, llc, lld-link, llvm-dlltool) and its process tree after this long, failing the build (0 = no limit)")
	fs.StringVar(&f.promises, "promises", "normal", "what bravac promises LLVM: \"normal\" (every promise of its section 3), \"none\" (only the irreducible ones) or \"check\" (every promise, the checkable ones asserted)")
	fs.StringVar(&f.rcFree, "rc-free", "counted,wide", "the kinds freed at their last drop: \"counted,wide\" (default) or \"counted\" (the heap boxes of 128-bit collection elements are kept, a fallback setting)")
	fs.IntVar(&f.testInlineValues, "test-inline-values", defaultInlineValues, "hold inline values by value up to this level (default 3: groups with no reference, groups with one reference, data unions, Result, member unions, optionals, mutable parameters; 2 stops before the unions; 1 before the groups with a reference; 0 holds every value by reference)")
	registerTestKnobs(fs, &f)
	fs.BoolVar(&f.debugHeap, "debug-heap", false, "link the guarded debug runtime (runtime_debug.obj) for heap over-read/overflow detection (off by default)")
	fs.BoolVar(&f.runtimeUnit, "runtime-unit", false, "the entry unit is the language runtime (rt.bat, rt_debug.bat): it gets the runtime's checker carve-outs, the runtime-only intrinsics (R-16-INTR-16) and the brava_rt_ symbol prefix")
	fs.Int64Var(&f.schedSeed, "sched-seed", 0, "test-only: run the program on one worker and pick among ready tasks pseudo-randomly from this seed (permuted schedules for the Core determinism fixtures, R-13-DET-1); 0 keeps the production scheduling order")
	fs.IntVar(&f.callbackValues, "callback-values", 0, "the most callback values the program constructs over its whole run (the size of the image's table of callback entry points, R-16-CB-18); wins over the manifest's callback_values (R-14-MANIFEST-24), for a build without a manifest")
	fs.Int64Var(&f.memoryRegion, "memory-region", 0, "the bytes of memory a hosted program may hold: the ceiling of an elastic program, the size of the one region of a Static one (R-16-REGION-1); wins over the manifest's memory_region (R-14-MANIFEST-25), for a build without a manifest")
	fs.StringVar(&f.storeCheck, "store-check", "", "scan the runtime module FILE.ll for W1 (platform allocator outside the Store), W2 (header access outside the Store) and W6 (the module is bravac's sealed output: no hand-written .ll) and exit (rt.bat, rt_debug.bat)")
	fs.StringVar(&f.stackProfile, "stack-profile", "", "write the frame sizes and call graph of the optimised module FILE.bc to --stack-profile-out and exit (rt.bat, rt_debug.bat: the runtime's side of the steady-state stack bound, R-14-NOALLOC-9)")
	fs.StringVar(&f.stackProfileOut, "stack-profile-out", "", "with --stack-profile: the sidecar file to write")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if f.callbackValues < 0 || f.callbackValues > pkgiface.MaxCallbackValues {
		return fmt.Errorf("bravac -callback-values: %d is outside 0..%d", f.callbackValues, pkgiface.MaxCallbackValues)
	}
	if f.memoryRegion < 0 || f.memoryRegion > pkgiface.MaxMemoryRegion {
		return fmt.Errorf("bravac -memory-region: %d is outside 0..%d", f.memoryRegion, int64(pkgiface.MaxMemoryRegion))
	}
	if _, err := facts.ParseInstructionSet(f.instructionSet); err != nil {
		return fmt.Errorf("bravac -instruction-set: %v", err)
	}
	if f.printTargetFlags {
		fmt.Println(f.targetRecord().Mattr())
		return nil
	}
	if f.stackProfile != "" {
		if f.stackProfileOut == "" {
			return fmt.Errorf("bravac --stack-profile: --stack-profile-out is required")
		}
		return writeRuntimeStackProfile(f, f.stackProfile, f.stackProfileOut)
	}
	if f.stdlibPath == "" {
		f.stdlibPath = defaultStdlibPath(os.Args[0])
	} else if abs, err := filepath.Abs(f.stdlibPath); err == nil {
		f.stdlibPath = abs
	}
	if f.proveCore != "" {
		return proveCoreFile(f.proveCore)
	}
	if f.storeCheck != "" {
		// one module, or a runtime's unit list (runtime.units): each unit's
		modules := []string{f.storeCheck}
		if strings.HasSuffix(f.storeCheck, runtimeUnitsName) {
			bcs, err := readRuntimeUnits(f.storeCheck)
			if err != nil {
				return err
			}
			modules = modules[:0]
			for _, bc := range bcs {
				modules = append(modules, sealedModuleOf(bc))
			}
		}
		n := 0
		for _, mod := range modules {
			data, err := os.ReadFile(mod)
			if err != nil {
				return err
			}
			v := lower.CheckStore(string(data), true)
			// W6: the runtime's module is bravac's own output, nothing spliced
			// in (lower/seal.go)
			if err := lower.CheckSeal(string(data)); err != nil {
				v = append(v, err.Error())
			}
			for _, m := range v {
				fmt.Fprintf(os.Stderr, "%s: %s\n", mod, m)
			}
			n += len(v)
		}
		if n > 0 {
			return fmt.Errorf("bravac --store-check: %d violation(s) of the Store principle and W6 (docs/spec/design/rc_reliability.md section 3)", n)
		}
		return nil
	}
	if f.serve {
		return serve(os.Stdin, os.Stdout, os.Stderr, f)
	}
	if f.buildRuntime != "" {
		return buildRuntimeCommand(f, f.buildRuntime)
	}
	if err := selectModeRuntime(&f); err != nil {
		return err
	}
	rest := fs.Args()
	if len(rest) == 0 {
		return fmt.Errorf("bravac: no source file")
	}
	src := rest[0]
	return compile(src, f)
}

// compiledFile carries the artefacts produced by one invocation of
// compileOne: the parsed AST, the populated CheckResult, and (when
// the pipeline reaches llc) the path of the .obj file. publicSymbols
// will be populated once stage 2 wires the resolver — for stage 1
// it is the empty zero value.
//
// Brief 15 stage 2.1: pkg holds the *parse.Package that drives Lower;
// file is the synthesized *parse.File used by Resolve/Check and by
// pkg.FromCheckResult for .bravai emission until those passes thread
// *parse.Package directly (stage 2.2 onwards).
// languageVersion is the language version recorded in the `proved` line of a
// .bravai. build.bat and ci.bat set it from the top-level VERSION file with
// -ldflags -X; any other build (go test) keeps the default.
var languageVersion = "unversioned"

// reportFlag is -loop-report: a switch that also takes a value (`all`).
type reportFlag struct{ v *string }

func (r reportFlag) String() string {
	if r.v == nil {
		return ""
	}
	return *r.v
}

func (r reportFlag) Set(s string) error {
	if s == "true" {
		s = "on"
	}
	*r.v = s
	return nil
}

func (r reportFlag) IsBoolFlag() bool { return true }

type optFlag struct {
	level string
	dest  *string
}

func (f optFlag) String() string   { return "" }
func (f optFlag) IsBoolFlag() bool { return true }
func (f optFlag) Set(value string) error {
	if value != "true" {
		return fmt.Errorf("-O%s takes no value", f.level)
	}
	*f.dest = f.level
	return nil
}

type compiledFile struct {
	proved bool // the proof ran on this unit and found nothing
	// proofPure: the proof layer's pure set over the unit's functions, when
	// its proof ran (the interface's `proof_pure` records)
	proofPure     map[*parse.FunctionDecl]bool
	srcPath       string
	stem          string
	pkg           *parse.Package
	file          *parse.File
	cr            *check.CheckResult
	bcPath        string // the unit's pre-link bitcode, the link input; empty when the pipeline stopped before opt
	bravaiPath    string // empty when the pipeline stopped before .bravai emission
	isStdlib      bool
	publicSymbols map[string][]*check.Symbol // populated in stage 2; list preserves function overloads
	// fromInterface: the unit was read from its interface (no function
	// bodies; tryCacheHitSkip)
	fromInterface bool
	// refs is the reference list of a unit read from its interface
	// (R-12-MULTIFILE-13); a unit compiled from source has it from its
	// CheckResult (referenceList)
	refs []pkgiface.RefDef
	// storeT is when the unit was stored in compiledFiles and lowerT when it
	// finished its checks and proofs, on the compile's clock (compileContext.clock):
	// a unit is lowered against the units stored before lowerT
	// (collectStdlibExterns)
	storeT, lowerT int
}

// compileContext is the per-invocation cache + flags shared by the
// user program's compileOne call and any stdlib compileOne calls it
// triggers (stage 2 onwards). Stage 1 plumbs the structure but the
// resolver does not consult it yet.
//
// Brief 15 stage 2.4: stdlibRoots holds the ordered search-path list
// consulted by the loader. Extra roots (from --stdlib-path) come
// first, then the default stdlibPath. Per-test fixture packages
// resolve from a --stdlib-path root without polluting standard_source/.
type compileContext struct {
	// runtimeDir: in a --runtime-unit build, the runtime's directory (the
	// entry). Every package under it is a unit of the runtime (runtimeUnitAt)
	runtimeDir string
	// rtUnits: the merged facts record of the runtime units lowered or
	// reused so far, which the next runtime unit lowers against
	rtUnits *facts.RuntimeRecord
	// rtEntries: the runtime's platform entries (platformEntries), scanned once
	rtEntries         map[string]bool
	stdlibPath        string
	stdlibRoots       []string
	flags             flags
	compiledFiles     map[string]*compiledFile                  // keyed by absolute source path
	coreProviderSlots map[*parse.FunctionDecl]core.ProviderBody // checked separately bound sources for Core emission
	// forceSource > 0 while a unit whose package constants may call a
	// function is being loaded: every unit it uses is read from its
	// source, not its interface (R-12-CONST-13, unitConstantsMayCall)
	forceSource int
	inProgress  map[string]bool // cycle detection during stdlib load
	// loadFailed: the package directories whose load failed. A unit that
	// failed is not compiled again by each package that uses it, and its
	// diagnostics are reported once, under its first use: in a layered
	// package tree (the runtime's 128 units) the retries, and the
	// diagnostics each repeats, multiply along every path to the failing
	// unit, and the build never ended (finding #2770).
	loadFailed map[string]bool
	// Manifest is the resolved build manifest for this invocation —
	// either loaded from `--manifest <path>` / `./manifest.brava`, or
	// synthesised in-memory per R-14-MANIFEST-5 when neither is
	// available. Always non-nil after compile() initialises it.
	// Finding #63 M4: the link step (M5) consumes Manifest.PanicSink
	// to select the floor-sink symbol; the target triple here is
	// authoritative for the bravai's stamped triple field.
	Manifest *pkgiface.Manifest
	// rtRecord / rtRecordErr: the runtime facts record every unit but the
	// runtime is lowered against, read once (runtimeRecord)
	rtRecord    *facts.RuntimeRecord
	rtRecordErr error
	// programRoot / entryFile name the program's source root and its
	// entry-point file (R-12-HIER-4, R-12-DISK-8); empty when the build
	// is not a program build. roots is the lazily-scanned root set
	// (R-12-DISK-9, roots.go).
	programRoot string
	entryFile   string
	roots       *rootSet
	// pendingUse / loadStack / importCycle trace the `use` chain of the
	// packages being loaded so an import cycle is reported as
	// E_IMPORT_CYCLE listing every edge with the file and line of its
	// `use` (R-12-USE-6). pendingUse is the site the resolver recorded
	// just before its LoadPackage call (check.UseSiteRecorder).
	pendingUse  useSite
	loadStack   []loadFrame
	importCycle string
	// effects is the allocation-summary table every package checked in
	// this invocation publishes into and reads its used packages' records
	// from (R-12-MULTIFILE-9, R-14-NOALLOC-3); see effectTable.
	effects *check.EffectTable
	// extraBCs are link inputs made by the driver itself rather than
	// compiled from a source: the stub definitions for a consumer's
	// unreached, unbound `is separate` slots (stubUnreachedSlots).
	extraBCs []string
	// interfaceTexts: the Brava text each unit read from its interface
	// file was checked from, by that text's file name (the .bravai path),
	// with the map from its recorded blocks to the unit's source: a
	// position in a generic body read from an interface names the line of
	// the unit's source (interfaceUnit, compileContext.place).
	interfaceTexts map[string]interfaceText
	// deferCodegen: while the program's units are being checked (and proven),
	// a unit that passed does not go on to lowering and optimisation: it joins
	// pending, and runPending lowers them in the order they were checked once
	// every unit has passed, so a build that fails in one stage does no work of
	// a later stage for any unit (BL-2)
	deferCodegen bool
	pending      []*compiledFile
	// clock orders the units' stores and completions; ordered is set once
	// the pending units are being lowered
	clock   int
	ordered bool
}

// store records a checked unit in compiledFiles under key.
func (ctx *compileContext) store(key string, cf *compiledFile) {
	ctx.clock++
	cf.storeT = ctx.clock
	ctx.compiledFiles[key] = cf
}

// runPending lowers, optimises and writes every unit that passed the checks
// and proofs, in the order they were checked.
func (ctx *compileContext) runPending() error {
	ctx.deferCodegen = false
	ctx.ordered = true
	pending := ctx.pending
	ctx.pending = nil
	for _, cf := range pending {
		if err := ctx.codegenLocked(cf); err != nil {
			return err
		}
	}
	return nil
}

// codegenLocked is codegenUnit for a unit whose checks ended earlier: a Core
// unit in the shared cache is built by one compile at a time, and what
// another compile made meanwhile is reused (reuseCachedObject).
func (ctx *compileContext) codegenLocked(cf *compiledFile) error {
	f := ctx.flags
	if cf.isStdlib && f.coreCache != "" && f.out != "" && !f.checkOnly && !f.emitCore && !f.stopAfterIR {
		unlock, err := coreCacheLock(stdlibOutDir(ctx), cf.stem)
		if err != nil {
			return err
		}
		defer unlock()
	}
	_, err := codegenUnit(cf, ctx)
	return err
}

// interfaceText is the Brava text interfaceUnit checked a unit from.
type interfaceText struct {
	text    string
	origins []pkgiface.Origin
}

// effectTable returns the invocation's shared allocation-summary table.
func (ctx *compileContext) effectTable() *check.EffectTable {
	if ctx.effects == nil {
		ctx.effects = check.NewEffectTable()
	}
	return ctx.effects
}

// useSite is the location of one `use` clause.
type useSite struct {
	file   string
	offset int
	path   string
}

// loadFrame is one package on the in-progress load chain, with the
// `use` that started loading it.
type loadFrame struct {
	key  string
	name string
	site useSite
}

// RecordUseSite implements check.UseSiteRecorder.
func (l *driverLoader) RecordUseSite(file string, offset int, path []string) {
	l.ctx.pendingUse = useSite{file: file, offset: offset, path: strings.Join(path, ".")}
}

// pushLoad records that the package keyed key (named name) is being
// loaded by the pending `use`; the returned func pops it.
func (ctx *compileContext) pushLoad(key, name string) func() {
	ctx.loadStack = append(ctx.loadStack, loadFrame{key: key, name: name, site: ctx.pendingUse})
	n := len(ctx.loadStack)
	return func() {
		if len(ctx.loadStack) >= n {
			ctx.loadStack = ctx.loadStack[:n-1]
		}
	}
}

// siteText renders a use site as `use P at file:line`.
func siteText(s useSite) string {
	loc := filepath.Base(s.file)
	if s.file != "" {
		if src, err := os.ReadFile(s.file); err == nil {
			line, _ := diag.LineCol(src, s.offset)
			loc = fmt.Sprintf("%s:%d", s.file, line)
		}
	} else {
		loc = "?"
	}
	return fmt.Sprintf("`use %s` at %s", s.path, loc)
}

// cycleError builds the E_IMPORT_CYCLE error for a `use` that reaches
// the in-progress package keyed key (R-12-USE-6). The message lists
// the whole cycle, each edge with the file and line of its `use`.
func (ctx *compileContext) cycleError(key, name string) error {
	start := -1
	for i, fr := range ctx.loadStack {
		if fr.key == key {
			start = i
			break
		}
	}
	var b strings.Builder
	b.WriteString("import cycle: ")
	if start < 0 {
		fmt.Fprintf(&b, "%s -> %s (%s)", name, name, siteText(ctx.pendingUse))
	} else {
		b.WriteString(ctx.loadStack[start].name)
		for j := start + 1; j < len(ctx.loadStack); j++ {
			fmt.Fprintf(&b, " -> %s (%s)", ctx.loadStack[j].name, siteText(ctx.loadStack[j].site))
		}
		fmt.Fprintf(&b, " -> %s (%s)", ctx.loadStack[start].name, siteText(ctx.pendingUse))
	}
	b.WriteString("; the `use` graph between packages must be acyclic (R-12-USE-6)")
	if ctx.importCycle == "" {
		ctx.importCycle = b.String()
	}
	return &check.LoadError{Code: "E_IMPORT_CYCLE", Message: b.String()}
}

// cycleFailure returns the E_IMPORT_CYCLE error when a nested load
// failed because of an import cycle, so the cycle surfaces under its
// own code at every enclosing `use` rather than as E_USE_FAILED.
func (ctx *compileContext) cycleFailure() error {
	if ctx.importCycle == "" {
		return nil
	}
	return &check.LoadError{Code: "E_IMPORT_CYCLE", Message: ctx.importCycle}
}

// rootSet returns the build's root set, scanning it on first use.
func (ctx *compileContext) rootSet() *rootSet {
	if ctx.roots == nil {
		ctx.roots = buildRootSet(ctx, ctx.programRoot, ctx.entryFile)
	}
	return ctx.roots
}

// compile executes the full pipeline for one user source path. The
// path may be a `.brava` file (single-file package or program-unit)
// or a directory (multi-file package per BRIEF 2026-10).
//
// The pipeline stages and their outputs:
//
//	parse → ast
//	resolve/check → CheckResult
//	lower → .ll text
//	opt → .bc (optimised bitcode)
//	llc → .o  (object code)
//	lld-link → .exe (if --link)
//
// Each external tool is optional: missing tools are reported as
// warnings and the pipeline emits whatever artefacts it could produce.
func compile(srcPath string, f flags) error {
	if f.debugMode {
		f.debugInfo, f.optLevel = true, "0"
	}
	if f.debugExpression != "" && f.debugAssignment != "" {
		return fmt.Errorf("choose either --debug-expression or --debug-check-assignment")
	}
	if f.debugExpression != "" || f.debugAssignment != "" {
		f.checkOnly, f.prove, f.link = true, false, false
	}
	if f.capture == nil {
		if r := f.runner; r != nil {
			// a test's fake runner runs the captured tools too (the link)
			f.capture = func(tool string, args ...string) (string, error) { return "", r(tool, args...) }
			f.fakeTools = true
		} else {
			f.capture = toolCapture(f.toolTimeout)
		}
	}
	if f.runner == nil {
		f.runner = toolRunner(f.toolTimeout)
	}
	manifest, err := resolveManifest(f, srcPath)
	if err != nil {
		return err
	}
	// R-14-MANIFEST-18: the manifest's library roots join the root set
	// (R-12-DISK-9) beside the source root and the standard library.
	libRoots, err := manifestRoots(manifest, srcPath)
	if err != nil {
		return err
	}
	if len(libRoots) > 0 {
		f.extraStdlibPaths = append(append([]string{}, f.extraStdlibPaths...), libRoots...)
	}
	// R-14-MANIFEST-23: the manifest's instruction set, which the
	// -instruction-set flag may only repeat; the runtime of the set.
	if manifest != nil && manifest.InstructionSet != "" {
		if f.instructionSet != "" && !strings.EqualFold(f.instructionSet, manifest.InstructionSet) {
			return fmt.Errorf("bravac: -instruction-set %s disagrees with the manifest's instruction_set %s", f.instructionSet, manifest.InstructionSet)
		}
		f.instructionSet = manifest.InstructionSet
	}
	if err := selectSetRuntime(&f); err != nil {
		return err
	}
	// R-14-MANIFEST-12: the manifest's compile-time-evaluation limits.
	if manifest != nil && manifest.CteStepLimit > 0 && f.cteStepLimit == 0 {
		f.cteStepLimit = manifest.CteStepLimit
	}
	ctx := &compileContext{
		runtimeDir:    runtimeDirOf(f, srcPath),
		stdlibPath:    f.stdlibPath,
		stdlibRoots:   buildStdlibRoots(f),
		flags:         f,
		compiledFiles: make(map[string]*compiledFile),
		inProgress:    make(map[string]bool),
		Manifest:      manifest,
	}
	user, err := compileProgram(srcPath, ctx)
	if err != nil {
		return err
	}
	if user == nil {
		return nil
	}
	if f.debugExpression != "" || f.debugAssignment != "" {
		return emitDebugExpression(user, ctx.flags, os.Stdout)
	}
	if ctx.runtimeDir != "" && !f.checkOnly && !f.stopAfterIR {
		// the runtime's units, the link's runtime inputs (runtime_units.go)
		if err := writeRuntimeUnits(user, ctx); err != nil {
			return err
		}
	}
	if f.emitCore {
		ctx.flags.checkOnly = true
		if err := checkBoundProviders(ctx); err != nil {
			return err
		}
		return emitCoreJSON(user, f, ctx)
	}
	// A --link build compiles each manifest-bound provider in
	// bindProviders below. Every other build (-check-only, IR-only,
	// --out without --link) must run the same checker passes over those
	// providers, or a diagnostic in a provider body surfaces only at
	// link time. The providers are checked, not lowered: no build but a
	// link consumes their objects.
	if !f.link {
		ctx.flags.checkOnly = true
		return checkBoundProviders(ctx)
	}
	// Brief 80 §12.14: bind one provider per consumer that has `is
	// separate` slots, compiling each provider's object into the link
	// set; an unbound reached slot is E_SEPARATE_UNBOUND.
	if err := bindProviders(ctx); err != nil {
		return err
	}
	return linkAll(user, ctx, f)
}

// compileProgram checks and proves the program's units, the entry unit and
// those it uses, then lowers and optimises them: a failure of one stage stops
// the build before any unit reaches the next, the costlier one (BL-2).
func compileProgram(srcPath string, ctx *compileContext) (*compiledFile, error) {
	f := ctx.flags
	info, err := os.Stat(srcPath)
	if err != nil {
		return nil, err
	}
	var user *compiledFile
	ctx.deferCodegen = !f.checkOnly && !f.emitCore && !f.oirSpike && !f.oirCoverage && !f.runtimeUnit && ctx.runtimeDir == ""
	if info.IsDir() {
		user, err = compilePackageDir(srcPath, ctx, false)
	} else {
		user, err = compileOne(srcPath, ctx, false)
	}
	if err != nil {
		return nil, err
	}
	if err := ctx.runPending(); err != nil {
		return nil, err
	}
	return user, nil
}

// enumerateBravaSources lists every `.brava` file directly in dirPath
// (non-recursive), sorted by absolute path for deterministic merge.
func enumerateBravaSources(dirPath string) ([]string, error) {
	entries, err := os.ReadDir(dirPath)
	if err != nil {
		return nil, err
	}
	var out []string
	for _, e := range entries {
		if e.IsDir() {
			continue
		}
		name := e.Name()
		if !strings.HasSuffix(name, ".brava") {
			continue
		}
		abs, aerr := filepath.Abs(filepath.Join(dirPath, name))
		if aerr != nil {
			abs = filepath.Join(dirPath, name)
		}
		out = append(out, abs)
	}
	sort.Slice(out, func(i, j int) bool { return strings.ToLower(out[i]) < strings.ToLower(out[j]) })
	return out, nil
}

// The runtime's platform layer is one source file per operating system and
// concern (R-16-INTR-16, "One platform file per operating system"): the
// system-call bindings in Runtime/kernel32.brava (Windows) or
// Runtime/linux.brava (Linux), and each concern whose implementation differs
// by OS (the command line, the environment) as `<concern>_windows.brava` and
// `<concern>_linux.brava` beside the shared `<concern>.brava`. A runtime
// build compiles the files of its target triple's operating system and none
// of the other's.
const (
	osWindows = "windows"
	osLinux   = "linux"
)

// platformOf is the operating system a runtime source file belongs to, or
// "" for a file every target compiles.
func platformOf(path string) string {
	name := strings.ToLower(filepath.Base(path))
	switch {
	case name == "kernel32.brava", strings.HasSuffix(name, "_windows.brava"):
		return osWindows
	case name == "linux.brava", strings.HasSuffix(name, "_linux.brava"):
		return osLinux
	}
	return ""
}

func targetTriple(ctx *compileContext) string {
	if ctx.Manifest != nil && ctx.Manifest.TargetTriple != "" {
		return ctx.Manifest.TargetTriple
	}
	return ctx.flags.target
}

// targetIsLinux reports whether the build's target triple names Linux.
func targetIsLinux(ctx *compileContext) bool {
	return strings.Contains(strings.ToLower(targetTriple(ctx)), "linux")
}

// selectPlatformSources drops the files of the other operating system from
// the runtime's sources.
func selectPlatformSources(sources []string, linux bool) []string {
	want := osWindows
	if linux {
		want = osLinux
	}
	out := sources[:0:0]
	for _, s := range sources {
		if p := platformOf(s); p != "" && p != want {
			continue
		}
		out = append(out, s)
	}
	return out
}

// compilePackageDir compiles a directory-form multi-file package. It
// enumerates `*.brava` siblings, parses each, calls parse.MergePackage
// to validate the merge, then hands the resulting *parse.Package to
// compileParsed. Output is named after the directory leaf (the package
// name).
//
// Brief 15 stage 2.1: synthesizeMergedFile is retired; *parse.Package
// flows through to Lower directly. Resolve/Check still consume a
// synthesized *parse.File built via pkg.Synthesize() — stage 2.2 will
// thread *parse.Package through those passes too.
func compilePackageDir(dirPath string, ctx *compileContext, isStdlib bool) (*compiledFile, error) {
	leaf := filepath.Base(dirPath)
	if abs, err := filepath.Abs(dirPath); err == nil {
		leaf = filepath.Base(abs)
	}
	return compilePackageDirAs(dirPath, ctx, isStdlib, leaf, leaf)
}

// compilePackageDirAs is compilePackageDir with the package's expected
// full name (its directory path from its source root, dotted:
// R-12-HIER-4) and the artefact stem given explicitly. The loader
// passes the `use` path, so the header must state the full dotted name
// exactly (R-12-DISK-6).
func compilePackageDirAs(dirPath string, ctx *compileContext, isStdlib bool, expected, stem string) (*compiledFile, error) {
	absDir, err := filepath.Abs(dirPath)
	if err != nil {
		absDir = dirPath
	}
	leaf := stem
	sources, err := enumerateBravaSources(absDir)
	if err != nil {
		return nil, err
	}
	if ctx.flags.runtimeUnit && (!isStdlib || ctx.runtimeUnitAt(absDir)) {
		sources = selectPlatformSources(sources, targetIsLinux(ctx))
	}
	if len(sources) == 0 {
		return nil, fmt.Errorf("E_PACKAGE_EMPTY_DIRECTORY: %s contains no .brava files", absDir)
	}
	if err := checkSourceFileNames(absDir, sources); err != nil {
		return nil, err
	}
	if cached, ok := ctx.compiledFiles[absDir]; ok && !(cached.fromInterface && ctx.forceSource > 0) {
		return cached, nil
	}
	if ctx.inProgress[absDir] {
		return nil, fmt.Errorf("E_IMPORT_CYCLE: import cycle through %s (R-12-USE-6)", absDir)
	}
	ctx.inProgress[absDir] = true
	defer delete(ctx.inProgress, absDir)

	files := make([]*parse.File, 0, len(sources))
	for _, src := range sources {
		bytes, rerr := readSourceFile(src)
		if rerr != nil {
			return nil, rerr
		}
		file, pdiags := parse.Parse(bytes, src)
		if diag.HasErrors(pdiags) {
			return nil, fmt.Errorf("%s", diag.Report(pdiags, bytes))
		}
		files = append(files, file)
	}
	// A gateway (§16) lives in its directory like a package
	// (R-12-HIER-4): a one-file directory holding a gateway_decl whose
	// name is the directory's compiles through the single-file path.
	if len(files) == 1 {
		if gd := fileGatewayDecl(files[0]); gd != nil {
			got := identsDotted(gd.Name)
			if !strings.Contains(expected, ".") && len(gd.Name) > 0 {
				got = gd.Name[len(gd.Name)-1].Name
			}
			if got != expected {
				return nil, fmt.Errorf("E_PACKAGE_DIRECTORY_MISMATCH: gateway %q does not match its directory %q (directory %s; R-12-HIER-4, R-12-DISK-6)",
					got, expected, filepath.Base(absDir))
			}
			delete(ctx.inProgress, absDir)
			return compileOne(sources[0], ctx, isStdlib)
		}
	}

	pkg, mErr := parse.MergePackage(files, absDir, expected)
	if mErr != nil {
		return nil, mErr
	}
	return compileParsed(absDir, leaf, pkg, ctx, isStdlib)
}

// loopOptions sets the loop pass's options from -loop-report and -loops.
func loopOptions(f flags, lopts *lower.Options) error {
	switch f.loopReport {
	case "", "on", "all":
		lopts.LoopReport = f.loopReport
	default:
		return fmt.Errorf("bravac: -loop-report=%q (want on or all)", f.loopReport)
	}
	switch f.loops {
	case "", "on":
	case "off":
		lopts.NoLoops = true
	case "shapes":
		lopts.NoIntervals = true
	default:
		return fmt.Errorf("bravac: -loops=%q (want on, shapes or off)", f.loops)
	}
	return nil
}

// compileParsed runs the post-parse pipeline (resolve / check / lower /
// opt / llc) on an already-parsed *parse.Package. It mirrors the back
// end of compileOne so single-file (file-path) and multi-file
// (directory) drivers share code. cacheKey identifies the compilation
// unit in ctx.compiledFiles (absolute file path for single-file,
// absolute directory path for multi-file).
//
// Brief 15 stage 2.1: signature takes *parse.Package directly. Lower
// consumes the package. Brief 17 stage 2: Resolve/ResolveWithLoader
// now take *parse.Package too. Check still consumes the synthesized
// *parse.File until stage 6 retires the zone-slice path; the
// synthesized file is memoised on pkg, so the resolver and Check see
// the same *File pointer (cr.Scopes is keyed on it).
func compileParsed(cacheKey, stem string, pkg *parse.Package, ctx *compileContext, isStdlib bool) (*compiledFile, error) {
	f := ctx.flags
	if os.Getenv("BRAVAC_TRACE_UNITS") != "" {
		fmt.Fprintf(os.Stderr, "bravac: unit %s\n", stem)
	}
	// a Core unit in the shared cache is built by one compile at a time;
	// the others wait and then reuse it (coreCacheLock)
	if isStdlib && f.coreCache != "" && f.out != "" && !f.checkOnly && !f.emitCore && !f.stopAfterIR {
		unlock, err := coreCacheLock(stdlibOutDir(ctx), stem)
		if err != nil {
			return nil, err
		}
		defer unlock()
	}
	// Finding #80 M3b — incremental-compile cache hit that also skips
	// resolve / check / lower. Eligible only for an already-compiled used
	// package that emits an .obj (the user program is never cached; the
	// check-only / stdout / IR-only modes have no reusable .obj). On a hit
	// the cached .obj is reused and the unit is read from its interface
	// (interfaceUnit, R-12-MULTIFILE-9), so the importer's resolver, its
	// proof and the cross-package extern registration see what the source
	// gives them without re-checking it. tryCacheHitSkip returns nil for
	// every uncertain case (missing artefact, hash drift, a dep that will
	// not load, an interface of another format version, or one that lacks
	// what a consumer reads — under the proof, the unit's `proved` record
	// among it), falling through to the full pipeline below — M3a's
	// opt/llc-only skip still applies on that path.
	if isStdlib && f.out != "" && !f.checkOnly && !f.emitCore && !f.stopAfterIR && ctx.forceSource == 0 {
		cf, err := tryCacheHitSkip(cacheKey, stem, pkg, ctx)
		if err != nil {
			return nil, err
		}
		if cf != nil && (!ctx.runtimeUnitAt(cacheKey) || ctx.reuseUnitFacts(stdlibOutDir(ctx), stem)) {
			ctx.store(cacheKey, cf)
			return cf, nil
		}
	}
	// R-12-CONST-13: the packages this unit uses are read from source when
	// one of its constants may call a function
	if unitConstantsMayCall(pkg) {
		ctx.forceSource++
		defer func() { ctx.forceSource-- }()
	}
	cr := check.NewCheckResult()
	cr.RuntimeUnit = ctx.isRuntimeUnit(cacheKey, pkg.Name, !isStdlib)
	cr.Effects = ctx.effectTable()
	cr.CTEStepLimit = ctx.flags.cteStepLimit // 0 => default 10M (R-12-CONST-7, #193)
	if ctx.Manifest != nil {
		triple := ctx.Manifest.TargetTriple
		cr.TargetTriple = triple
		cr.PlatformFact = func(member string) (check.PlatformValue, bool) { return lower.PlatformFact(triple, member) }
	}
	if ctx.Manifest != nil {
		cr.CTEAllocationLimit = ctx.Manifest.CteAllocationLimit // 0 => default 2^26 (R-12-CONST-10)
		if !isStdlib {
			cr.SteadyStateFunction = ctx.Manifest.SteadyStateFunction   // §14.5
			cr.LibraryAxiomsRefused = ctx.Manifest.LibraryAxiomsRefused // §14.6
		}
	}
	if !isStdlib {
		if err := checkNoManifestContent(pkg); err != nil {
			return nil, err
		}
	}
	universe := check.BuildUniverse()
	loader := &driverLoader{ctx: ctx}
	pkgScope, rdiags := check.ResolveWithLoader(pkg, universe, cr, loader)
	if diag.HasErrors(rdiags) {
		return nil, fmt.Errorf("%s", diag.Report(rdiags, nil))
	}
	// The checker's standard-library flag is where the unit's source
	// lies, under the --stdlib root, not isStdlib: isStdlib marks every
	// dependency unit, the program's own packages among them, which are
	// checked as user code (finding #2094). A stdlib source compiled
	// directly as the entry unit (the stdlib gate's compile-clean sweep) is
	// still the stdlib to the checker: its runtime-bound `is external`
	// bindings are not gateway-only user code (R-16-CIF-3, finding #438).
	if cdiags := check.CheckWithOptions(pkg, pkgScope, cr, underStdlibRoot(cacheKey, []string{f.stdlibPath})); diag.HasErrors(cdiags) {
		return nil, fmt.Errorf("%s", diag.Report(cdiags, nil))
	}
	// Brief 80 §12.14: a provider unit must supply exactly the consumer's
	// `is separate` slot set. Conformance is checked here, at provider
	// compile time, against the consumer loaded by name. Additive — runs
	// for a package-form provider (`package X provides P`) and, since
	// finding #210, a gateway-form provider (`gateway X provides P`).
	if providerProvides(pkg) != nil {
		if pdiags := checkProviderConformance(pkg, cr, ctx); diag.HasErrors(pdiags) {
			return nil, fmt.Errorf("%s", diag.Report(pdiags, nil))
		}
	}
	file := pkg.Synthesize()

	cf := &compiledFile{
		srcPath:       cacheKey,
		stem:          stem,
		pkg:           pkg,
		file:          file,
		cr:            cr,
		isStdlib:      isStdlib,
		publicSymbols: extractPublicSymbols(pkgScope, cr),
	}
	ctx.store(cacheKey, cf)

	// A Core unit compiled into the shared cache is proven there, once
	// (R-00-VERIFY-9): every program reusing it reads its record.
	// A unit proven before under the same key is not proven again
	// (proof_cache.go). A runtime build proves every unit it compiles, the
	// shipped RuntimeCollections among them: each is linked into every image
	// (R-00-TIER-4).
	if f.prove && !f.emitCore && (f.proveStdlib || f.runtimeUnit || (isStdlib && f.coreCache != "") || !underStdlibRoot(cacheKey, []string{f.stdlibPath})) {
		cached := proofCacheUsable(ctx, isStdlib) && readProofCache(cf, ctx)
		if !cached {
			if err := proveUnit(cf, ctx); err != nil {
				return nil, err
			}
			if cf.proved && proofCacheUsable(ctx, isStdlib) {
				if err := writeProofCache(cf, ctx); err != nil {
					return nil, err
				}
			}
		}
		if os.Getenv("BRAVAC_TRACE_UNITS") != "" && cached {
			fmt.Fprintf(os.Stderr, "bravac: unit %s proof read from its cache\n", stem)
		}
	}
	if f.emitCore {
		return cf, nil
	}
	if f.oirSpike {
		if !isStdlib {
			for _, m := range census.Analyze(pkg, cr) {
				if b, err := json.Marshal(m); err == nil {
					fmt.Println("OIR " + string(b))
				}
			}
		}
		return cf, nil
	}
	if f.oirCoverage {
		printOIRCoverage(pkg, cr)
		return cf, nil
	}
	if f.dumpLayouts && !isStdlib {
		dumpLayouts(stem, cr)
	}
	if f.checkOnly {
		return cf, nil
	}
	if ctx.deferCodegen {
		// a unit that uses this one hashes its interface into the record that
		// lets it be read from its interface (collectDeps), so the interface
		// is written now; lowering waits for every unit's checks (runPending)
		if isStdlib && f.out != "" && !f.stopAfterIR {
			outDir := stdlibOutDir(ctx)
			if err := os.MkdirAll(outDir, 0o755); err != nil {
				return nil, err
			}
			if _, _, _, err := writeUnitInterface(cf, ctx, outDir); err != nil {
				return nil, err
			}
		}
		// the typed collections the lowering instantiates are checked with
		// the rest, in the place they were loaded when lowering followed each
		// unit's checks
		loadTypedCollections(pkg, ctx)
		ctx.clock++
		cf.lowerT = ctx.clock
		ctx.pending = append(ctx.pending, cf)
		return cf, nil
	}
	return codegenUnit(cf, ctx)
}

// codegenUnit lowers the checked and proven unit cf, optimises it and writes
// its artefacts: the stages that cost most, run only once the program's
// units have passed the cheaper ones.
func codegenUnit(cf *compiledFile, ctx *compileContext) (*compiledFile, error) {
	f := ctx.flags
	cacheKey, stem, pkg, isStdlib := cf.srcPath, cf.stem, cf.pkg, cf.isStdlib

	// Brief 45: link the user program against every stdlib that has
	// already been compiled in this invocation.
	//
	// Finding #46: stdlib packages also need their already-compiled
	// dependencies registered as externs — not for link-time symbols
	// (a stdlib's bodied functions are defined in its own .obj) but so
	// that cross-package INTRINSIC calls resolve. An intrinsic such as
	// `Bits.bit_and` has no linkable symbol; it must be inlined at the
	// call site via lowerIntrinsicCall, which only fires when the
	// callee's funcEntry (carrying IntrinsicName) is registered. Without
	// this, e.g. Utf8.is_noncharacter's `Bits.bit_and(cp, 0xFFFF)` fell
	// through to "unknown function" and folded to vZero — the residual
	// half of #46's "Bits silently stub-lowers to zero". The compile
	// order means ctx.compiledFiles already holds exactly the
	// dependencies compiled before this unit; the package being
	// compiled is excluded so its own public symbols are not both
	// declared and defined in the same module.
	// Typed collection operations (docs/notes/collections_monomorphisation.md): the
	// lowerer instantiates RuntimeCollections' generic operations per
	// element type, so every unit that lowers loads the package. A build
	// whose roots lack it keeps the untyped runtime calls.
	loadTypedCollections(pkg, ctx)
	// A used package whose cached object is current is not lowered again:
	// its .obj, .bc and .ll were built from the same sources, dependency
	// interfaces and compiler (needsRecompile, the finding #80 M3a check),
	// and the lowering, the Store check and opt/llc that made them passed.
	// The unit is still checked from source above, so what its consumers
	// read is the source's; only its code generation is reused. The OIR
	// reports (-oir-stats, -oir-export) are made by the lowering and
	// always run it.
	if isStdlib && f.out != "" && !f.stopAfterIR && f.oirStats == "" && f.oirExport == "" {
		hit, err := reuseCachedObject(cf, ctx)
		if err != nil {
			return nil, err
		}
		if hit && (!ctx.runtimeUnitAt(cacheKey) || ctx.reuseUnitFacts(stdlibOutDir(ctx), stem)) {
			return cf, nil
		}
	}
	ll, lopts, err := lowerUnit(cf, ctx)
	if err != nil {
		return nil, err
	}
	return writeUnit(cf, ctx, ll, lopts)
}

// loadTypedCollections loads the typed collection operations the lowerer
// instantiates (docs/notes/collections_monomorphisation.md): every unit that
// lowers loads the package. A build whose roots lack it keeps the untyped
// runtime calls.
func loadTypedCollections(pkg *parse.Package, ctx *compileContext) {
	if pkg.Name != lower.TypedCollPackage {
		if _, lerr := (&driverLoader{ctx: ctx}).LoadPackage([]string{lower.TypedCollPackage}); lerr != nil && os.Getenv("BRAVA_DEBUG_RC") != "" {
			fmt.Fprintln(os.Stderr, "RuntimeCollections:", lerr)
		}
	}
}

// lowerUnit lowers the unit cf to its module text, against the units
// compiled before it, and checks the text (W1/W2).
func lowerUnit(cf *compiledFile, ctx *compileContext) (string, lower.Options, error) {
	f := ctx.flags
	cacheKey, pkg, cr, isStdlib := cf.srcPath, cf.pkg, cf.cr, cf.isStdlib
	externs := collectStdlibExterns(ctx, cacheKey, cf)
	// Finding #123 M1: thread the resolved target triple so the
	// Platform package's compile-time constants fold to literals.
	triple := ""
	if ctx.Manifest != nil {
		triple = ctx.Manifest.TargetTriple
	}
	// every function of every unit, the standard library's and the
	// runtime's included, is emitted from its OIR (docs/implement/rc_migration_plan.md
	// P11: there is no other lowering); a panic propagates by return
	// (D-RC-14)
	lopts := lower.Options{OIRStats: f.oirStats, OIRExport: f.oirExport}
	lopts.DebugInfo = f.debugInfo
	lopts.DebugMode = f.debugMode
	// a runtime build keeps every check (llvm_facts_design.md 7.2: a check in
	// the runtime is Keep): its proof gives the record, not the lowering
	lopts.Proven = cf.proved && !f.keepChecks && !f.runtimeUnit
	lopts.DebugProducer = "bravac " + languageVersion
	lopts.DebugOptimized = f.optLevel != "0"
	lopts.DebugHeap = f.debugHeap
	if !f.runtimeUnit {
		lopts.TestCellAlign, lopts.TestInlineValues, lopts.TestKeep = f.testCellAlign, f.testInlineValues, f.testKeep
	}
	lopts.Runtime = f.runtimeUnit && (!isStdlib || ctx.runtimeUnitAt(cacheKey))
	lopts.RuntimeEntry = f.runtimeUnit && !isStdlib
	if lopts.Runtime {
		lopts.PlatformEntries = ctx.platformEntries()
	}
	lopts.Core = isStdlib
	mode, err := ir.ParseMode(f.promises)
	if err != nil {
		return "", lopts, fmt.Errorf("bravac: %v", err)
	}
	lopts.Promises = mode
	if err := loopOptions(f, &lopts); err != nil {
		return "", lopts, err
	}
	lopts.InstructionSet = f.targetRecord().Set
	if lopts.Runtime {
		lopts.RecordOut = &facts.RuntimeRecord{Mode: mode.String(), Set: f.targetRecord().Set}
		// the runtime units below this one (runtime_units.go)
		lopts.RuntimeFacts = ctx.rtUnits
	} else {
		rec, err := ctx.runtimeRecord()
		if err != nil {
			return "", lopts, err
		}
		lopts.RuntimeFacts = rec
	}
	switch f.rcFree {
	case "", "counted,wide", "wide,counted": // "" is a flags value built without the flag set (tests)
	case "counted":
		lopts.KeepWideBoxes = true
	default:
		return "", lopts, fmt.Errorf("bravac: -rc-free=%q: the settings are \"counted,wide\" and \"counted\"", f.rcFree)
	}
	ll, lowerDiags := lower.LowerWithOptions(pkg, cr, externs, triple, lopts)
	ll, err = checkLowered(cf, ctx, ll, lowerDiags, lopts)
	return ll, lopts, err
}

// checkLowered turns the lowerer's diagnostics into the build's failure (or,
// under --warn-lowering, its warnings), appends the floor-sink fragment to
// the program and checks the module against the Store principle.
func checkLowered(cf *compiledFile, ctx *compileContext, ll string, lowerDiags []string, lopts lower.Options) (string, error) {
	f := ctx.flags
	pkg, isStdlib := cf.pkg, cf.isStdlib
	// The lowerer's diagnostics (l.errors, findings #265 and #289) are a
	// **hard E_LOWER by default**. A lowering fold (unknown call/ident,
	// missing variant layout/field, …) is a compile failure, not a
	// zero/null placeholder that goes wrong at runtime (§0 verifiability). --warn-lowering is the
	// opt-out: it downgrades to non-fatal W_LOWER warnings, the shape the
	// fold-enumeration sweep consumes. The lowerer carries no source
	// positions, so both shapes print path-only.
	if len(lowerDiags) > 0 {
		modPath := pkg.DirPath
		if pkg.IsProgramUnit && len(pkg.Files) > 0 {
			modPath = pkg.Files[0].Name
		}
		// a refusal (lower.Refusal: a function the compiler does not
		// lower) made no module: an error under --warn-lowering too
		if f.warnLowering && ll != "" {
			for _, line := range lowerWarningLines(modPath, lowerDiags) {
				fmt.Fprintln(os.Stderr, line)
			}
		} else {
			for _, line := range lowerErrorLines(modPath, lowerDiags) {
				fmt.Fprintln(os.Stderr, line)
			}
			return "", fmt.Errorf("%s: lowering produced %d unlowered construct(s) [E_LOWER]",
				modPath, len(lowerDiags))
		}
	}

	// Finding #63 M5 — link-time floor-sink dispatch. The runtime's
	// panic_walk calls @brava_floor_deliver through its Program gateway
	// binding (Runtime/panic.brava); every linked user program supplies a
	// definition that tail-calls the catalogue variant chosen by
	// ctx.Manifest.PanicSink. Testing f.link skips emission for
	// the runtime build (rt.bat: --stop-after-ir, no link), for
	// stdlib sub-compiles (linkAll never invokes them on their own),
	// and for check-only / IR-only test runs that never reach the
	// linker. Stdlib packages also skip — only the user-program
	// .obj should define @brava_floor_deliver.
	if !isStdlib && f.link {
		frag, err := emitFloorDeliverFragment(ctx)
		if err != nil {
			return "", err
		}
		ll += frag
		ll = defineProven(ll)
	} else if !isStdlib && ctx.Manifest != nil &&
		ctx.Manifest.PanicSink.Kind == pkgiface.PanicSinkUser {
		// Finding #124: validate the User(class_name) floor-sink
		// resolution even when not linking, so E_PANIC_SINK_UNRESOLVED
		// surfaces in compile-only builds (the fragment itself is only
		// emitted on the link path above).
		if _, err := resolveUserFloorSink(ctx, ctx.Manifest.PanicSink.UserClass); err != nil {
			return "", err
		}
	}

	// W1 and W2 of docs/spec/design/rc_reliability.md: the unit's code obtains no memory
	// from the platform and touches no header outside the Store. A
	// violation is a compiler (or runtime) defect, not the program's: it
	// fails the build.
	if v := lower.CheckStore(ll, lopts.Runtime); len(v) > 0 {
		modPath := pkg.DirPath
		if pkg.IsProgramUnit && len(pkg.Files) > 0 {
			modPath = pkg.Files[0].Name
		}
		for _, m := range v {
			fmt.Fprintf(os.Stderr, "%s: internal error E_STORE: %s\n", modPath, m)
		}
		return "", fmt.Errorf("%s: %d violation(s) of the Store principle (W1/W2, docs/spec/design/rc_reliability.md section 3) [E_STORE]", modPath, len(v))
	}

	return ll, nil
}

// writeUnit writes the lowered module ll of cf and its interface, optimises
// it to its bitcode and records the hashes later builds reuse it by.
func writeUnit(cf *compiledFile, ctx *compileContext, ll string, lopts lower.Options) (*compiledFile, error) {
	f := ctx.flags
	stem, pkg, isStdlib := cf.stem, cf.pkg, cf.isStdlib
	if f.out == "" {
		if isStdlib {
			return cf, nil
		}
		fmt.Print(ll)
		return cf, nil
	}

	outDir := f.out
	if isStdlib {
		outDir = stdlibOutDir(ctx)
	}
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return nil, err
	}

	iface, deps, bravai, err := writeUnitInterface(cf, ctx, outDir)
	if err != nil {
		return nil, err
	}

	srcSetHash := computeSourceSetHash(pkg)
	srcSetHash = objectSourceHash(srcSetHash, ctx, pkg)
	// Finding #223 — make the user-program .obj cache link-mode-aware. Only
	// the --link path appends the @brava_floor_deliver floor-sink
	// fragment to the program IR (the `!isStdlib && f.link` gate above), so
	// a compile-only .obj and a --link .obj differ in content from identical
	// source. needsRecompile keys reuse on srcSetHash + dep hashes but not on
	// f.link, so `bc foo` (compile-only) then `bcr foo` (--link) reused the
	// fragment-less .obj and lld-link failed with undefined
	// brava_floor_deliver. Fold the link mode into the effective hash for
	// the user program so a mode switch forces a rebuild while same-mode
	// rebuilds still hit the cache (finding #80 M3a reuse preserved). Stdlib
	// objects never carry the fragment, so their hash — and the M3a/M3b
	// stdlib cache path — is left untouched.
	if !isStdlib {
		srcSetHash = programObjectHash(srcSetHash, ctx)
	}
	sidecarPath := bravai + ".deps"

	llPath := filepath.Join(outDir, stem+".ll")
	// (sealed: W6, lower/seal.go; linkAll links only sealed modules)
	if err := os.WriteFile(llPath, []byte(lower.SealModule(ll)), 0o644); err != nil {
		return nil, err
	}
	if lopts.Runtime {
		// the runtime facts record beside the runtime (docs/spec/design/llvm_facts_design.md
		// 2.4): its promise mode, which a program's link checks (P6). A
		// runtime unit below the entry keeps its own beside its object
		// (<stem>.facts); the entry's is the merge of all.
		ctx.mergeRuntimeFacts(lopts.RecordOut)
		if isStdlib {
			if err := writeUnitFacts(outDir, stem, lopts.RecordOut); err != nil {
				return nil, err
			}
		} else if err := writeRuntimeFacts(outDir, ctx.rtUnits); err != nil {
			return nil, err
		}
	}
	if f.stopAfterIR {
		// An IR-only build has no corresponding object. Invalidate any
		// previous object after replacing the sealed .ll alongside it.
		if err := invalidateObject(sidecarPath); err != nil {
			return nil, err
		}
		return cf, nil
	}

	bcPath := filepath.Join(outDir, stem+".bc")

	// Finding #80 M3a — incremental-compile cache check. The sidecar on
	// disk reflects the (source-set hash, dep .bravai hashes) the last
	// successful opt was run against. If those still match the current
	// package state and the cached .bc is present, reuse it and skip opt
	// only — resolve / check / lower above ran unconditionally so the
	// in-memory CheckResult, .bravai, and .ll all reflect the current
	// sources. Note: the sidecar is rewritten only after opt succeeds
	// (see the tail of this function), so a hit here is a positive
	// declaration that the .bc on disk matches the current inputs.
	if !needsRecompile(sidecarPath, bcPath, srcSetHash, deps) {
		cf.bcPath = bcPath
		return cf, nil
	}
	if err := invalidateObject(sidecarPath); err != nil {
		return nil, err
	}

	// One optimisation unit (docs/spec/design/llvm_facts_design.md 6.1): the unit's module
	// goes through the LTO pre-link pipeline to its bitcode, the link input;
	// code is generated once, by the whole-program link (linkAll).
	// Finding #413: an opt failure must fail the compile. The old arms
	// printed the error and returned success, so invalid IR (e.g. a
	// lowering bug emitting `icmp ult double`) sailed through compile-only
	// gates with exit 0 and the failure surfaced — if at all — at link time.
	if err := f.runner(f.optPath, f.preLinkPasses(), f.targetRecord().Mattr(), "-o", bcPath, llPath); err != nil {
		return nil, fmt.Errorf("opt failed on %s (invalid IR from lowering?): %w", llPath, err)
	}
	cf.bcPath = bcPath
	if err := writeBravaiDepsSidecar(sidecarPath, iface.Package, srcSetHash, deps); err != nil {
		return nil, err
	}
	return cf, nil
}

// programObjectHash is the effective source-set hash of the entry unit's
// object: the hash of its sources with what else its object depends on.
func programObjectHash(srcSetHash string, ctx *compileContext) string {
	f := ctx.flags
	srcSetHash = linkModeSourceHash(srcSetHash, f.link)
	// the callback table the fragment defines is as long as the build
	// declares (R-16-CB-18)
	if n := callbackValues(ctx); f.link && n > 0 {
		sum := sha256.Sum256([]byte(srcSetHash + "|callback-values:" + strconv.Itoa(n)))
		srcSetHash = hex.EncodeToString(sum[:])
	}
	// and the memory region the program's object defines the size of
	if n, fixed := memoryRegion(ctx), memoryRegionFixed(ctx); f.link && (n > 0 || fixed) {
		srcSetHash = memoryRegionCacheKey(srcSetHash, n, fixed)
	}
	// so does keeping the 128-bit element boxes (-rc-free=counted)
	if f.rcFree == "counted" {
		sum := sha256.Sum256([]byte(srcSetHash + "|rc-free:counted"))
		srcSetHash = hex.EncodeToString(sum[:])
	}
	return srcSetHash
}

// writeUnitInterface writes the .bravai of the checked unit cf into outDir
// and records its path in cf; it returns the interface, the dependencies it
// names and the path.
func writeUnitInterface(cf *compiledFile, ctx *compileContext, outDir string) (*pkgiface.Interface, []pkgiface.Dep, string, error) {
	iface := pkgiface.FromUnit(unitName(cf.pkg, cf.stem), cf.file, cf.cr, &pkgiface.Unit{
		Source:    declSources(cf.pkg),
		ProofPure: cf.proofPure,
	})
	deps, err := collectDeps(cf.pkg, ctx)
	if err != nil {
		return nil, nil, "", err
	}
	iface.Depends = deps
	if cf.proved {
		iface.Proved = pkgiface.ProofRecord(languageVersion, deps)
	}
	bravai := filepath.Join(outDir, cf.stem+".bravai")
	wf, err := os.Create(bravai)
	if err != nil {
		return nil, nil, "", err
	}
	if err := pkgiface.Write(wf, iface); err != nil {
		wf.Close()
		return nil, nil, "", err
	}
	if err := wf.Close(); err != nil {
		return nil, nil, "", err
	}
	cf.bravaiPath = bravai
	return iface, deps, bravai, nil
}

// reuseCachedObject: for the checked used package cf, write its .bravai
// and, when its cached .bc and .ll are current (needsRecompile: the same
// source set, dependency interfaces and compiler), take the .bc as the
// unit's link input without lowering it. It reports whether it did.
func reuseCachedObject(cf *compiledFile, ctx *compileContext) (bool, error) {
	outDir := stdlibOutDir(ctx)
	if err := os.MkdirAll(outDir, 0o755); err != nil {
		return false, err
	}
	_, deps, bravai, err := writeUnitInterface(cf, ctx, outDir)
	if err != nil {
		return false, err
	}
	srcSetHash := computeSourceSetHash(cf.pkg)
	bcPath := filepath.Join(outDir, cf.stem+".bc")
	// the .ll stays beside the .bc: the provider-conformance call graph
	// reads it (conformance.go)
	if _, err := os.Stat(filepath.Join(outDir, cf.stem+".ll")); err != nil {
		return false, nil
	}
	if needsRecompile(bravai+".deps", bcPath, objectSourceHash(srcSetHash, ctx, cf.pkg), deps) {
		return false, nil
	}
	cf.bcPath = bcPath
	return true, nil
}

// tryCacheHitSkip implements the finding #80 M3b cache-hit fast path. When
// the already-built artefacts for used package `pkg` are still valid and
// its interface carries what a consumer reads (interfaceCacheable), it
// returns a *compiledFile built from the cached .obj and the unit read from
// its interface (interfaceUnit, R-12-MULTIFILE-9) — skipping the source's
// resolve / check / lower.
// Returns nil to signal "fall through to the full pipeline" for every
// uncertain case. The caller has already checked isStdlib && f.out != ""
// && !checkOnly && !stopAfterIR, so the output lives in the stdlib
// sub-directory.
func tryCacheHitSkip(cacheKey, stem string, pkg *parse.Package, ctx *compileContext) (*compiledFile, error) {
	f := ctx.flags
	// The interface reconstructs generic bodies at new offsets and does
	// not preserve the original source spans needed by the consumer.
	if f.debugInfo {
		return nil, nil
	}
	outDir := stdlibOutDir(ctx)
	bravaiPath := filepath.Join(outDir, stem+".bravai")
	bcPath := filepath.Join(outDir, stem+".bc")
	sidecarPath := bravaiPath + ".deps"

	// All three cached artefacts must be present: the .bravai feeds the
	// unit read from it, the sidecar carries the recorded hashes, and the
	// .bc is the link input the skip reuses.
	for _, p := range []string{bravaiPath, sidecarPath, bcPath} {
		if _, err := os.Stat(p); err != nil {
			return nil, nil
		}
	}

	// Pre-load this package's dependencies so collectDeps can hash each
	// dep's .bravai. resolve would normally trigger these loads; on the skip
	// path we drive them explicitly (each may itself cache-hit). A load
	// failure — including a use cycle — means the cache cannot be verified,
	// so fall back. inProgress[cacheKey] is already set by the caller, so a
	// dep that cycles back to this package is caught here as resolve would.
	loader := &driverLoader{ctx: ctx}
	for _, srcFile := range pkg.Files {
		for _, ud := range collectFileUses(srcFile) {
			path := make([]string, len(ud.Path))
			for i, id := range ud.Path {
				path[i] = id.Name
			}
			if check.IsCompilerBuiltPackage(strings.Join(path, ".")) {
				continue // no source to load (Memory, Panic, Hardware)
			}
			if _, err := loader.LoadPackage(path); err != nil {
				return nil, nil
			}
		}
	}

	srcSetHash := computeSourceSetHash(pkg)
	deps, err := collectDeps(pkg, ctx)
	if err != nil {
		return nil, nil
	}
	if needsRecompile(sidecarPath, bcPath, objectSourceHash(srcSetHash, ctx, pkg), deps) {
		return nil, nil
	}

	fh, err := os.Open(bravaiPath)
	if err != nil {
		return nil, nil
	}
	iface, err := pkgiface.Read(fh)
	fh.Close()
	if err != nil {
		return nil, nil // another format version, or not a well-formed interface: from source
	}
	dir := cacheKey
	if info, err := os.Stat(cacheKey); err == nil && !info.IsDir() {
		dir = filepath.Dir(cacheKey)
	}
	cf, err := interfaceUnit(iface, bravaiPath, cacheKey, dir, stem, ctx)
	var mismatch *layoutMismatchError
	if errors.As(err, &mismatch) {
		return nil, err // a build error, not a reason to read the source
	}
	if err != nil {
		if os.Getenv("BRAVAC_TRACE_IFACE") != "" {
			fmt.Fprintf(os.Stderr, "bravac: unit %s not read from its interface: %v\n", stem, err)
		}
		return nil, nil
	}
	cf.bcPath = bcPath
	if os.Getenv("BRAVAC_TRACE_IFACE") != "" {
		// brava-verify `#@build-twice:` (finding #1352) requires the second build to read an interface.
		fmt.Fprintf(os.Stderr, "bravac: unit %s read from its interface\n", stem)
	}
	return cf, nil
}

// compileOne runs the parse → resolve → check → lower → opt → llc
// pipeline for one source file and returns its compiledFile record.
// isStdlib selects the output sub-directory (outDir/stdlib for stdlib
// packages, outDir for the user program) and suppresses link-driven
// errors. compileOne handles file-form callers (single-file
// packages and program-unit files); compilePackageDir handles
// directory-form callers and shares the post-parse pipeline through
// compileParsed.
func compileOne(srcPath string, ctx *compileContext, isStdlib bool) (*compiledFile, error) {
	absSrc, err := filepath.Abs(srcPath)
	if err != nil {
		absSrc = srcPath
	}
	if cached, ok := ctx.compiledFiles[absSrc]; ok && !(cached.fromInterface && ctx.forceSource > 0) {
		return cached, nil
	}
	if ctx.inProgress[absSrc] {
		return nil, fmt.Errorf("E_IMPORT_CYCLE: import cycle through %s (R-12-USE-6)", absSrc)
	}
	ctx.inProgress[absSrc] = true
	defer delete(ctx.inProgress, absSrc)

	bytes, err := readSourceFile(srcPath)
	if err != nil {
		return nil, err
	}
	file, pdiags := parse.Parse(bytes, srcPath)
	if diag.HasErrors(pdiags) {
		return nil, fmt.Errorf("%s", diag.Report(pdiags, bytes))
	}

	stem := strings.TrimSuffix(filepath.Base(srcPath), filepath.Ext(srcPath))
	if !isStdlib && (ctx.flags.debugExpression != "" || ctx.flags.debugAssignment != "") && ctx.flags.debugFile == "" {
		if pd := filePackageDecl(file); pd != nil && len(pd.Name) != 0 {
			dir := filepath.Dir(absSrc)
			if stemMatches(pd.Name[len(pd.Name)-1].Name, filepath.Base(dir)) {
				ctx.flags.debugFile = absSrc
				return compilePackageDir(dir, ctx, false)
			}
		}
	}
	pkg, werr := wrapAsPackage(file, absSrc, stem)
	if werr != nil {
		return nil, werr
	}
	// A program build: the entry-point file's directory is the
	// program's source root (R-12-HIER-4), a member of the root set.
	// Scan the set before anything is resolved so a layout error
	// (R-12-DISK-8/-9/-10) fails the build even when no `use` reaches
	// the offending root.
	if !isStdlib && filePackageDecl(file) == nil && ctx.roots == nil {
		ctx.programRoot = filepath.Dir(absSrc)
		ctx.entryFile = absSrc
		if rs := ctx.rootSet(); rs.err != nil {
			return nil, rs.err
		}
	}
	return compileParsed(absSrc, stem, pkg, ctx, isStdlib)
}

// wrapAsPackage builds a *parse.Package from a single parsed *File.
// For a program-unit file (no top-level *PackageDecl) it returns a
// ProgramUnitPackage. For a single-file package (one *PackageDecl
// at top level) it returns a Package with the file's zone slices
// promoted to the Package's Public/Internal/Private tables, matching
// the multi-file shape; MergePackage is bypassed because there is
// nothing to merge.
//
// Brief 48 sub-task C: for single-file packages declaring a single-
// segment name, that name must match the file stem case-insensitively
// per R-12-MULTIFILE-3 / R-12-DISK-CASEFOLD. The directory-form case
// is enforced by parse.MergePackage; this closes the parallel gap on
// the single-file path. Dotted names (`Math.Trig`) are governed by
// R-12-HIER-4's hierarchical placement rule instead: the directory
// path names the package (`Math/Trig/` holds the files declaring
// `Math.Trig`). Returns
// E_PACKAGE_DIRECTORY_MISMATCH on disagreement so the driver
// short-circuits before resolve/check would see the package.
func wrapAsPackage(file *parse.File, absSrc, stem string) (*parse.Package, error) {
	pd := filePackageDecl(file)
	if pd == nil {
		return parse.ProgramUnitPackage(file, filepath.Dir(absSrc), stem), nil
	}
	name := stem
	if len(pd.Name) > 0 {
		name = pd.Name[len(pd.Name)-1].Name
	}
	if len(pd.Name) == 1 && !stemMatches(name, stem) {
		return nil, fmt.Errorf(
			"E_PACKAGE_DIRECTORY_MISMATCH: package %q does not match file stem %q (file %s)",
			name, stem, filepath.Base(absSrc))
	}
	pkg := &parse.Package{
		DirPath:  filepath.Dir(absSrc),
		Name:     name,
		Files:    []*parse.File{file},
		Provides: pd.Provides,
	}
	for i, d := range pd.Decls {
		var v parse.Visibility
		if i < len(pd.Visibilities) {
			v = pd.Visibilities[i]
		}
		entry := parse.PackageEntry{File: file, Decl: d}
		switch v {
		case parse.VisPublic:
			pkg.Public = append(pkg.Public, entry)
		case parse.VisInternal:
			pkg.Internal = append(pkg.Internal, entry)
		case parse.VisPrivate:
			pkg.Private = append(pkg.Private, entry)
		}
	}
	return pkg, nil
}

// fileGatewayDecl returns the file's top-level *parse.GatewayDecl, or
// nil.
func fileGatewayDecl(f *parse.File) *parse.GatewayDecl {
	for _, d := range f.Decls {
		if gd, ok := d.(*parse.GatewayDecl); ok {
			return gd
		}
	}
	return nil
}

// filePackageDecl returns the file's top-level *parse.PackageDecl, or
// nil if the file is a program-unit. Mirrors the unexported helper in
// package parse but reachable from this package.
func filePackageDecl(f *parse.File) *parse.PackageDecl {
	for _, d := range f.Decls {
		if pd, ok := d.(*parse.PackageDecl); ok {
			return pd
		}
	}
	return nil
}

// collectStdlibExterns gathers the ExternPkg list the user-program
// lower needs: one entry per already-compiled stdlib (isStdlib==true
// with a successful resolve+check). The ordering is deterministic
// (cache-key sort) so successive bravac invocations on the same
// inputs produce byte-equivalent IR.
//
// Brief 45: the lowerer uses each ExternPkg's CR to read parameter
// and return types from the stdlib's per-package Symbols table —
// the user's CR does not carry that information, so threading the
// stdlib CR through is what this helper is for.
// The `exclude` cache key is omitted from the result so a package
// being compiled does not register its own public symbols as externs
// (which would both declare and define them in one module). Pass "" to
// exclude nothing (the user-program case, since the user
// program unit is not isStdlib and so is never in the set).
func collectStdlibExterns(ctx *compileContext, exclude string, self *compiledFile) []lower.ExternPkg {
	if ctx == nil || len(ctx.compiledFiles) == 0 {
		return nil
	}
	// Finding #262 — provider package set: a package whose object is
	// compiled locally and joins this build's link set as a bound provider
	// (a §12.14 ProviderBinding provider, or the panic_sink
	// User(class_name="Pkg.Class") floor-sink package). Such a package's
	// class methods are emitted as definitions / declared by the
	// floor-deliver fragment under the same consumer-mangled name, so the
	// extern-class-method registration must skip them (else a duplicate
	// declare / redefinition). Keyed by package leaf name.
	providers := map[string]bool{}
	if ctx.Manifest != nil {
		for _, pb := range ctx.Manifest.Providers {
			providers[pb.Provider] = true
		}
		if ctx.Manifest.PanicSink.Kind == pkgiface.PanicSinkUser {
			dotted := ctx.Manifest.PanicSink.UserClass
			if i := strings.LastIndex(dotted, "."); i > 0 {
				pkgPart := dotted[:i]
				if j := strings.LastIndex(pkgPart, "."); j >= 0 {
					pkgPart = pkgPart[j+1:]
				}
				providers[pkgPart] = true
			}
		}
	}
	keys := make([]string, 0, len(ctx.compiledFiles))
	for k, cf := range ctx.compiledFiles {
		if cf == nil || !cf.isStdlib || cf.pkg == nil || cf.cr == nil || k == exclude {
			continue
		}
		if !ctx.visibleTo(cf, self) {
			continue
		}
		keys = append(keys, k)
	}
	sort.Strings(keys)
	out := make([]lower.ExternPkg, 0, len(keys))
	for _, k := range keys {
		cf := ctx.compiledFiles[k]
		out = append(out, lower.ExternPkg{Pkg: cf.pkg, CR: cf.cr, IsProvider: providers[cf.pkg.Name],
			IsLibrary: underRoot(cf.srcPath, ctx.stdlibPath), IsRuntime: ctx.runtimeUnitAt(cf.srcPath)})
	}
	return out
}

// visibleTo reports whether the unit other is among the units self is lowered
// against: those stored by the time self finished its checks. Units are
// lowered after all are checked (runPending); the clock restores what each
// saw when lowering followed its own checks.
func (ctx *compileContext) visibleTo(other, self *compiledFile) bool {
	if !ctx.ordered || self == nil || self.lowerT == 0 {
		return true
	}
	return other.storeT < self.lowerT
}

// linkAll invokes lld-link to produce an executable from the user
// program's .obj plus every stdlib .obj produced during this bravac
// invocation plus runtime.obj. Stage 1 has no stdlib loads, so the
// link argument list is identical to the pre-refactor pipeline.
func linkAll(user *compiledFile, ctx *compileContext, f flags) error {
	if user.bcPath == "" {
		return nil
	}
	runtimeLibDir := filepath.Dir(f.runtime)
	if f.runtimeLibs != "" {
		runtimeLibDir = f.runtimeLibs
	}
	if f.debugInfo && !f.debugHeap && f.runtime != "" {
		f.runtime = filepath.Join(runtimeLibDir, "dwarf", filepath.Base(f.runtime))
		if err := ensureRuntimeAt(f, f.runtime); err != nil {
			return err
		}
		mods, err := runtimeModules(f.runtime)
		if err != nil {
			return err
		}
		for _, m := range mods {
			if _, err := os.Stat(m); err != nil {
				return fmt.Errorf("link: debug runtime %s unavailable; use the Brava build wrapper to build it: %w", f.runtime, err)
			}
		}
	}
	// Finding #80 M5 — link-time hash verification. Refuse to link a stale
	// object: one built against a dependency .bravai that has since changed.
	if err := verifyLinkHashes(user, ctx); err != nil {
		return err
	}
	// W6 (docs/spec/design/rc_reliability.md section 3, D-RC-19): no hand-written .ll is
	// linked. Every object of the link is the product of a module bravac
	// sealed (lower/seal.go): the program's, the libraries', the driver's
	// own, the runtime's (rt.bat keeps its sealed module beside the
	// object).
	if err := verifyLinkSeals(user, ctx, f); err != nil {
		return err
	}
	linker := f.linker
	exe := f.exe
	if exe == "" {
		exe = user.stem
	}
	if err := checkMemoryRegion(ctx); err != nil {
		return err
	}
	if targetIsLinux(ctx) {
		return linkAllLinux(user, ctx, f, exe)
	}
	rtObj, err := runtimeObject(f, "rt_debug.bat")
	if err != nil {
		return err
	}
	inputs, err := linkInputs(user, ctx, rtObj)
	if err != nil {
		return err
	}
	exePath := filepath.Join(f.out, exe+".exe")
	reachArgs, err := reachLinkArgs(ctx, user, inputs, rtObj, exePath, false)
	if err != nil {
		return err
	}
	linkArgs := []string{
		"/out:" + exePath,
		"/subsystem:console",
		"/entry:brava_main",
		// No library is searched but the ones named below: the image is
		// Brava's own code and the operating system's concrete calls, never
		// the C runtime's (#2700).
		"/nodefaultlib",
		// Restrict the OS search for load-time dependencies to System32.
		// The load configuration must be present for the flag to take effect.
		"/include:_load_config_used",
		"/dependentloadflag:0x800",
		// Link single-threaded. The LLVM Windows release links lld-link
		// against rpmalloc, whose thread finalizer spins on a global
		// lock that only the main thread may skip. When an allocation
		// fails in a worker thread (host commit exhausted by parallel
		// builds), lld aborts; ExitProcess kills the other threads, one
		// of them can hold that lock, and the exiting worker then spins
		// on it forever, with the process already terminating so it
		// cannot be killed either (lld-link orphans at 100% CPU,
		// 2026-11-18). On one thread every allocation happens on the
		// main thread and an abort exits cleanly.
		"/threads:1",
		// the symbols the image holds, for the reachability check
		// (reach.go checkReachSymbols)
		"/map:" + reachMapPath(exePath),
	}
	linkArgs = append(linkArgs, f.ltoLinkFlags(false)...)
	linkArgs = append(linkArgs, reachArgs...)
	if f.debugInfo {
		linkArgs = append(linkArgs, "/DEBUG:DWARF")
	}
	linkArgs = append(linkArgs, inputs...)
	if f.runtime != "" {
		linkArgs = append(linkArgs, filepath.Join(runtimeLibDir, "kernel32.lib"), filepath.Join(runtimeLibDir, "ntdll.lib"))
	} else {
		linkArgs = append(linkArgs, "kernel32.lib", "ntdll.lib")
	}
	// Finding #438: a gateway's `is external "lib" "sym"` bindings link
	// through an import library generated for exactly the symbols the
	// program binds (the runtime's kernel32.lib covers only its own).
	hostImports, err := gatewayImportLibs(user, ctx, f, linker)
	if err != nil {
		return err
	}
	linkArgs = append(linkArgs, hostImports...)
	steady := steadyBound(ctx, f)
	if steady {
		// the whole-program module before code generation, for the bound
		linkArgs = append(linkArgs, "/lldsavetemps:precodegen")
	}
	frames, err := runLink(f, linker, linkArgs, inputs)
	if err != nil {
		return err
	}
	if err := checkLinkedImage(user, ctx, f, linker, exePath); err != nil {
		return err
	}
	if steady {
		return boundLinkedImage(ctx, f, frames, exePath)
	}
	return nil
}

// steadyBound reports whether the link bounds the steady state's stack:
// R-14-NOALLOC-9, under the certified no-allocation profile (a manifest
// naming the steady-state function), with a runtime to link.
func steadyBound(ctx *compileContext, f flags) bool {
	return ctx.Manifest != nil && ctx.Manifest.SteadyStateFunction != "" && f.runtime != ""
}

// boundLinkedImage is R-14-NOALLOC-9 after the link: the steady state's
// worst-case stack, read from the whole-program module the link saved and
// the frames its code generator reported, must fit what start-up reserves.
// An image that does not is removed: the build fails.
func boundLinkedImage(ctx *compileContext, f flags, frames map[string]int64, image string) error {
	module := image + ".0.5.precodegen.bc"
	defer os.Remove(module)
	if err := checkSteadyStack(ctx, f, frames, module); err != nil {
		os.Remove(image)
		return err
	}
	return nil
}

// runtimeObject is the runtime object the link takes (--runtime, or the
// guarded debug runtime beside it under --debug-heap, which the script
// script builds); "" when the build names none. Its LTO bitcode sits beside
// it (runtimeBitcode).
func runtimeObject(f flags, script string) (string, error) {
	if f.runtime == "" {
		return "", nil
	}
	if !f.debugHeap {
		return f.runtime, ensureRuntimeAt(f, f.runtime)
	}
	// BRIEF 2026-87: redirect to the guarded debug runtime sitting next to
	// runtime.obj. The program's and the libraries' bitcode are unchanged:
	// only which runtime the link takes differs.
	debugObj := filepath.Join(filepath.Dir(f.runtime), "runtime_debug.obj")
	if err := ensureRuntimeAt(f, debugObj); err != nil {
		return "", err
	}
	if _, err := os.Stat(debugObj); err != nil {
		return "", fmt.Errorf("--debug-heap: %s not found: build it with llvm_compiler/%s: %w", debugObj, script, err)
	}
	return debugObj, nil
}

// runtimeBitcode is the LTO pre-link bitcode of the runtime whose object is
// rtObj (docs/spec/design/llvm_facts_design.md 6.4): rt.bat, rt_debug.bat, rt.sh and
// rt_debug.sh keep `<runtime>.lto.bc` beside every runtime object they build.
func runtimeBitcode(rtObj string) string {
	return strings.TrimSuffix(rtObj, filepath.Ext(rtObj)) + ".lto.bc"
}

// sealedModuleOf is the sealed module (W6) a link input or runtime object
// was built from: the .ll beside it.
func sealedModuleOf(input string) string {
	base := strings.TrimSuffix(input, filepath.Ext(input))
	return strings.TrimSuffix(base, ".lto") + ".ll"
}

// linkInputs is the bitcode of the whole-program link (docs/spec/design/llvm_facts_design.md
// 6.1) in a fixed order, so the LTO module does not vary between runs: the
// program's, then the libraries' and the driver's own (the unbound-slot
// stubs) sorted by path, then the runtime's, then the module that defines
// the counts' link word (multitask.go).
func linkInputs(user *compiledFile, ctx *compileContext, rtObj string) ([]string, error) {
	rtMods, err := runtimeModules(rtObj)
	if err != nil {
		return nil, err
	}
	seen := map[string]bool{user.bcPath: true}
	var libs []string
	add := func(p string) {
		if p != "" && !seen[p] {
			seen[p] = true
			libs = append(libs, p)
		}
	}
	for _, cf := range ctx.compiledFiles {
		if cf.isStdlib {
			add(cf.bcPath)
		}
	}
	for _, p := range ctx.extraBCs {
		add(p)
	}
	sort.Strings(libs)
	inputs := append([]string{user.bcPath}, libs...)
	for _, bc := range rtMods {
		if _, err := os.Stat(bc); err != nil {
			return nil, fmt.Errorf("link: the runtime's LTO bitcode %s is missing; rebuild the runtime with the Brava build wrapper: %w", bc, err)
		}
	}
	inputs = append(inputs, rtMods...)
	// the link word that selects plain or atomic counts (rule A1,
	// multitask.go), decided from the modules of these inputs
	mt, err := defineMultitask(user, ctx, inputs)
	if err != nil {
		return nil, err
	}
	return append(inputs, mt), nil
}

// preLinkPasses is opt's pipeline for a unit's bitcode: the LTO pre-link
// pipeline at the build's level (6.1).
func (f flags) preLinkPasses() string {
	return "-passes=lto-pre-link<O" + f.ltoLevel() + ">,strip-dead-prototypes"
}

// ltoLevel is the build's optimisation level, 0 to 3 (-O; 0 under
// --debug-mode and -g).
func (f flags) ltoLevel() string {
	if f.optLevel == "" {
		return "2"
	}
	return f.optLevel
}

// ltoLinkFlags are the whole-program link's options (6.1): the LTO level,
// one code generation job (a fixed partition, deterministic), identical
// code folding off (measured: folding gives two frame-table names one
// address and changes behaviour), dead stripping (with the keep list),
// and the code generator's options and target features, which a per-unit
// llc takes. elf selects ld.lld's spelling over lld-link's.
func (f flags) ltoLinkFlags(elf bool) []string {
	cg := append([]string{f.targetRecord().Mattr()}, llcCodegenFlags...)
	var out []string
	if elf {
		out = []string{"--lto-O" + f.ltoLevel(), "--lto-partitions=1", "--icf=none", "--gc-sections"}
		cg = append(cg, frameRemarks)
		for _, o := range cg {
			out = append(out, "-mllvm", o)
		}
		return out
	}
	out = []string{"/opt:lldlto=" + f.ltoLevel(), "/opt:lldltojobs=1", "/opt:noicf", "/opt:ref"}
	cg = append(cg, frameRemarks)
	for _, o := range cg {
		out = append(out, "/mllvm:"+o)
	}
	return out
}

// frameRemarks makes the link's code generator report every function's
// frame (`N stack bytes in function 'f'`, on the linker's standard error):
// the frames after whole-program optimisation, which the frame check
// (checkFrames) and the stack bound read.
const frameRemarks = "-pass-remarks-analysis=prologepilog"

// runLink runs the whole-program link: the linker's own messages reach
// standard error as before, its frame remarks are taken apart from them,
// and every checked function's real frame is held to what its stack check
// allows (checkFrames). It returns the frames.
func runLink(f flags, linker string, args, inputs []string) (map[string]int64, error) {
	if f.capture == nil {
		// a link entered without compile's defaults (linkAll called alone)
		if r := f.runner; r != nil {
			f.capture = func(tool string, args ...string) (string, error) { return "", r(tool, args...) }
			f.fakeTools = true
		} else {
			f.capture = toolCapture(f.toolTimeout)
		}
	}
	out, err := f.capture(linker, args...)
	var rest strings.Builder
	var remarks strings.Builder
	for _, line := range strings.SplitAfter(out, "\n") {
		if remarkFrameRe.MatchString(line) {
			remarks.WriteString(line)
		} else {
			rest.WriteString(line)
		}
	}
	if rest.Len() > 0 {
		fmt.Fprint(os.Stderr, rest.String())
	}
	if err != nil {
		msg, _, _ := strings.Cut(err.Error(), "\n")
		return nil, fmt.Errorf("link: %s", msg)
	}
	frames := parseFrames(remarks.String())
	if f.fakeTools && len(frames) == 0 {
		return frames, nil
	}
	return frames, checkFrames(frames, inputs)
}

// checkFrames holds the frame of every checked function, as the link's code
// generator reports it, to what its stack check allows (R-15-CAT-8,
// docs/spec/design/llvm_facts_design.md 6.3): the frame its guard reserved plus
// lower.FrameSlack. The prologue check assumes the frame lowering saw; the
// whole-program optimisation can grow it (an inlined callee's frame joins
// its caller's), and a frame past the reserve would be allocated before the
// check could refuse it, so a larger one is a build error naming the
// function. The modules name their checked functions (`; brava-frame`
// lines, lower.FrameMarkPrefix); a name the link made unique (an internal
// function of one unit meeting another's, `name.N`) is matched without its
// suffix. A function the optimisation removed (inlined everywhere) has no
// frame of its own: its check runs inside its callers', which are held to
// theirs. An unchecked twin (`; brava-frame-limit`, lower.FrameLimitPrefix:
// a leaf whose callers' checks reserved its frame, finding #2335) is held
// to that reservation exactly.
func checkFrames(frames map[string]int64, inputs []string) error {
	reserved, limit := map[string]int64{}, map[string]int64{}
	for _, in := range inputs {
		data, err := os.ReadFile(sealedModuleOf(in))
		if err != nil {
			continue
		}
		for _, line := range strings.Split(string(data), "\n") {
			line = strings.TrimRight(line, "\r")
			marks := reserved
			rest, ok := strings.CutPrefix(line, lower.FrameMarkPrefix)
			if !ok {
				marks = limit
				rest, ok = strings.CutPrefix(line, lower.FrameLimitPrefix)
			}
			if !ok {
				continue
			}
			name, n, ok := strings.Cut(rest, " ")
			if !ok {
				continue
			}
			v, err := strconv.ParseInt(n, 10, 64)
			if err != nil {
				continue
			}
			if old, seen := marks[name]; !seen || v < old {
				marks[name] = v
			}
		}
	}
	if len(reserved)+len(limit) > 0 && len(frames) == 0 {
		// refuse: the modules name checked functions and the link
		// reported no frame (the remarks were not read)
		return fmt.Errorf("link: E_FRAME: the link reported no function frames, so the %d checked functions' frames cannot be held to their stack checks (R-15-CAT-8)", len(reserved)+len(limit))
	}
	var over []string
	checked, largest := 0, int64(0)
	for _, name := range sortedFrameNames(frames) {
		allowed, ok := int64(0), false
		for _, n := range []string{name, uniqueSuffixRe.ReplaceAllString(name, "$1")} {
			if b, in := reserved[n]; in {
				allowed, ok = b+lower.FrameSlack, true
				break
			}
			if b, in := limit[n]; in {
				allowed, ok = b, true
				break
			}
		}
		if !ok {
			continue
		}
		checked++
		fr := frames[name]
		if fr > largest {
			largest = fr
		}
		if fr > allowed {
			over = append(over, fmt.Sprintf("%s: %d bytes, %d allowed", name, fr, allowed))
		}
	}
	if os.Getenv("BRAVAC_TRACE_FRAMES") != "" {
		fmt.Fprintf(os.Stderr, "bravac: frames: %d checked functions, largest %d bytes, %d over\n", checked, largest, len(over))
	}
	if len(over) > 0 {
		return fmt.Errorf("link: E_FRAME: after whole-program optimisation %d function(s) have a frame larger than the stack check covering them allows (R-15-CAT-8): %s",
			len(over), strings.Join(over, "; "))
	}
	return nil
}

// uniqueSuffixRe is the suffix the link adds to make an internal name
// unique (`f.1`), before a status variant's `.nr` or at the end.
var uniqueSuffixRe = regexp.MustCompile(`\.\d+(\.nr)?$`)

func sortedFrameNames(m map[string]int64) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	sort.Strings(out)
	return out
}

// linkKeepList is the closed list of symbols the whole-program link keeps
// although no code refers to them (6.2): the image's toolchain contract
// (`_fltused`), the TLS directory the runtime supplies in place of the
// CRT's, the function table's bounds; on ELF the table's first entry, the
// runtime's start routine and the program's entry. The lowerer lists the
// same names in the defining module's @llvm.used (lower.KeepList). A
// missing one can fail silently (measured: without the TLS names the image
// links and runs with an empty TLS directory): TestLinkKeepsTLSAndTable.
func linkKeepList(elf bool) []string {
	return lower.KeepList(elf)
}

// linuxLinker is the ELF linker for a Linux build given the --linker flag:
// ld.lld when none is named, and the ld.lld beside an lld-link (the COFF
// linker) from the same LLVM installation; any other linker as named.
func linuxLinker(named string) string {
	if named == "" || named == "lld-link" {
		return "ld.lld"
	}
	if base := strings.ToLower(filepath.Base(named)); base == "lld-link" || base == "lld-link.exe" {
		return filepath.Join(filepath.Dir(named), "ld.lld"+filepath.Ext(named))
	}
	return named
}

// linkAllLinux is linkAll for a Linux target: a static ELF image linked by
// `ld.lld` from the program's object, the standard library's, and the
// runtime's, entered at the runtime's `_start` (emitted into the runtime's
// module, lower.emitLinuxStart). No C library, no dynamic loader and no
// system import library: the runtime reaches the kernel through system
// calls (R-16-INTR-16). The image has no extension.
func linkAllLinux(user *compiledFile, ctx *compileContext, f flags, exe string) error {
	linker := linuxLinker(f.linker)
	if f.runtime == "" {
		return fmt.Errorf("link: a Linux build needs --runtime <runtime.o> (llvm_compiler/rt.sh builds it)")
	}
	if err := linuxSharedImports(user, ctx); err != nil {
		return err
	}
	rtObj, err := runtimeObject(f, "rt_debug.sh")
	if err != nil {
		return err
	}
	inputs, err := linkInputs(user, ctx, rtObj)
	if err != nil {
		return err
	}
	reachArgs, err := reachLinkArgs(ctx, user, inputs, rtObj, filepath.Join(f.out, exe), true)
	if err != nil {
		return err
	}
	linkArgs := []string{
		"-o", filepath.Join(f.out, exe),
		"-static",
		"--entry=_start",
		"-z", "noexecstack",
	}
	linkArgs = append(linkArgs, f.ltoLinkFlags(true)...)
	linkArgs = append(linkArgs, reachArgs...)
	steady := steadyBound(ctx, f)
	image := filepath.Join(f.out, exe)
	if steady {
		linkArgs = append(linkArgs, "--save-temps=precodegen")
	}
	linkArgs = append(linkArgs, inputs...)
	frames, err := runLink(f, linker, linkArgs, inputs)
	if err != nil {
		return err
	}
	if steady {
		return boundLinkedImage(ctx, f, frames, image)
	}
	return nil
}

// underStdlibRoot reports whether path (a source file or package
// directory) lies inside one of the stdlib search roots.
func underStdlibRoot(path string, roots []string) bool {
	abs, err := filepath.Abs(path)
	if err != nil {
		return false
	}
	for _, r := range roots {
		ra, err := filepath.Abs(r)
		if err != nil {
			continue
		}
		rel, err := filepath.Rel(ra, abs)
		if err == nil && rel != "." && !strings.HasPrefix(rel, "..") && !filepath.IsAbs(rel) {
			return true
		}
	}
	return false
}

// gatewayImportLibs builds one import library per foreign library that a
// linked module binds with `is external "lib" "sym"` (the lowerer marks
// each binding with a `; brava-import <lib> <sym>` line in the module's
// .ll), using llvm-dlltool beside the linker. It returns the libraries
// to add to the link; none when no module binds a foreign symbol or
// llvm-dlltool is unavailable (the link then reports the unresolved
// symbol as before).
func gatewayImportLibs(user *compiledFile, ctx *compileContext, f flags, linker string) ([]string, error) {
	syms := map[string]map[string]bool{}
	triple := targetTriple(ctx)
	scan := func(input string, runtime bool) error {
		if input == "" {
			return nil
		}
		data, err := os.ReadFile(sealedModuleOf(input))
		if err != nil {
			return nil
		}
		for _, line := range strings.Split(string(data), "\n") {
			rest, ok := strings.CutPrefix(strings.TrimSpace(line), "; brava-import ")
			if !ok {
				continue
			}
			parts := strings.Fields(rest)
			if len(parts) != 2 || !check.AllowedHostBinding(triple, parts[0], parts[1]) {
				return fmt.Errorf("link: %s records an invalid host binding %q (R-16-CIF-1)", input, rest)
			}
			lib := strings.ToLower(parts[0])
			if runtime && (lib == "kernel32.dll" || lib == "ntdll.dll") {
				continue // the runtime's system import libraries already cover these
			}
			if syms[lib] == nil {
				syms[lib] = map[string]bool{}
			}
			syms[lib][parts[1]] = true
		}
		return nil
	}
	if err := scan(user.bcPath, false); err != nil {
		return nil, err
	}
	rtMods, err := runtimeModules(f.runtime)
	if err != nil {
		return nil, err
	}
	for _, m := range rtMods {
		if err := scan(m, true); err != nil {
			return nil, err
		}
	}
	for _, cf := range ctx.compiledFiles {
		if cf.isStdlib {
			if err := scan(cf.bcPath, false); err != nil {
				return nil, err
			}
		}
	}
	if len(syms) == 0 {
		return nil, nil
	}
	path, err := exec.LookPath(linker)
	if err != nil {
		return nil, nil
	}
	dlltool := filepath.Join(filepath.Dir(path), "llvm-dlltool.exe")
	if _, err := os.Stat(dlltool); err != nil {
		return nil, nil
	}
	libs := make([]string, 0, len(syms))
	for lib := range syms {
		libs = append(libs, lib)
	}
	sort.Strings(libs)
	var out []string
	for _, lib := range libs {
		names := make([]string, 0, len(syms[lib]))
		for s := range syms[lib] {
			names = append(names, s)
		}
		sort.Strings(names)
		base := strings.TrimSuffix(filepath.Base(lib), filepath.Ext(lib))
		def := filepath.Join(f.out, "brava_import_"+base+".def")
		implib := filepath.Join(f.out, "brava_import_"+base+".lib")
		body := "LIBRARY " + lib + "\nEXPORTS\n    " + strings.Join(names, "\n    ") + "\n"
		if err := os.WriteFile(def, []byte(body), 0o644); err != nil {
			continue
		}
		if err := f.runner(dlltool, "-d", def, "-l", implib, "-m", "i386:x86-64"); err != nil {
			continue
		}
		out = append(out, implib)
	}
	return out, nil
}

// verifyLinkHashes implements finding #80 M5: before invoking the linker,
// confirm every object about to be linked was built against the current
// .bravai of each of its recorded dependencies. For each package in the
// link set (the user program plus every stdlib .obj) it reads the
// <stem>.bravai.deps sidecar and re-hashes each recorded dependency's
// current .bravai on disk; a non-empty recorded hash that disagrees with
// the current hash means the .obj is stale — a dependency's interface
// changed after this package was compiled (a hand edit, a partial build,
// or a cache-logic bug). The link is then refused with a diagnostic naming
// the stale package and the drifted dependency, rather than silently
// linking a stale object.
//
// Within a single clean build the sidecars were just written from the same
// .bravai files, so every check passes; this is a defence-in-depth net for
// incremental builds where .obj / .bravai / .bravai.deps persist across
// invocations (M3a/M3b reuse) and could otherwise drift undetected on the
// link side. The compile side already recompiles on drift via
// needsRecompile (M3a); refusing here is the terminal verification when a
// stale input reaches the linker anyway. It refuses
// (docs/spec/design/llvm_facts_design.md 6.5): a missing or unreadable sidecar, an empty
// recorded hash, or a dependency whose current .bravai cannot be located
// refuses the link, since the promises of the whole-program link rest on
// every unit having been lowered against the interfaces it is linked with.
func verifyLinkHashes(user *compiledFile, ctx *compileContext) error {
	// Only packages are dependencies, so only package files are looked up
	// by stem. The user program is left out: its stem may equal a package's
	// flattened name (program sha256.brava using package Sha256), and
	// letting it occupy that stem made the check compare a dependency hash
	// against the program's own .bravai whenever map order put it last.
	cfByStem := make(map[string]*compiledFile)
	for _, cf := range ctx.compiledFiles {
		if cf != nil && cf != user && (cf.srcPath == "" || cf.srcPath != userSrc(user)) && cf.stem != "" {
			cfByStem[cf.stem] = cf
		}
	}

	hashCache := make(map[string]string) // stem -> current .bravai hash ("" = unknown)
	currentHash := func(stem string) (string, bool) {
		if h, ok := hashCache[stem]; ok {
			return h, h != ""
		}
		h := ""
		if cf := cfByStem[stem]; cf != nil && cf.bravaiPath != "" {
			if v, err := pkgiface.HashBravaiFile(cf.bravaiPath); err == nil {
				h = v
			}
		}
		hashCache[stem] = h
		return h, h != ""
	}

	verifyOne := func(cf *compiledFile) error {
		if cf == nil || cf.bcPath == "" {
			return nil
		}
		if cf.bravaiPath == "" {
			return fmt.Errorf("link aborted (finding #80 M5): %s has no interface recorded, so its dependencies cannot be verified", cf.bcPath)
		}
		sf, err := os.Open(cf.bravaiPath + ".deps")
		if err != nil {
			return fmt.Errorf("link aborted (finding #80 M5): %s has no dependency record: %w", cf.bcPath, err)
		}
		sc, err := pkgiface.ReadSidecar(sf)
		sf.Close()
		if err != nil {
			return fmt.Errorf("link aborted (finding #80 M5): the dependency record of %s is unreadable: %w", cf.bcPath, err)
		}
		for _, dep := range sc.Depends {
			if dep.Sha256 == "" {
				return fmt.Errorf("link aborted (finding #80 M5): %s records no interface hash for %s", cf.bcPath, dep.Name)
			}
			depStem := underscoreFlatten(strings.Split(dep.Name, "."))
			cur, ok := currentHash(depStem)
			if !ok {
				return fmt.Errorf("link aborted (finding #80 M5): %s depends on %s, whose interface is not part of this link", cf.bcPath, dep.Name)
			}
			if cur != dep.Sha256 {
				return fmt.Errorf(
					"link aborted (finding #80 M5): %s.bc is stale — it was built "+
						"against %s .bravai hash %s but %s.bravai now hashes to %s; "+
						"recompile %s before linking",
					cf.stem, dep.Name, shortHash(dep.Sha256),
					depStem, shortHash(cur), cf.stem)
			}
		}
		return nil
	}

	if err := verifyOne(user); err != nil {
		return err
	}
	// Stdlib objects, in a deterministic order for stable diagnostics.
	keys := make([]string, 0, len(ctx.compiledFiles))
	for k := range ctx.compiledFiles {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		cf := ctx.compiledFiles[k]
		if cf != nil && cf.isStdlib {
			if err := verifyOne(cf); err != nil {
				return err
			}
		}
	}
	return nil
}

func userSrc(user *compiledFile) string {
	if user == nil {
		return ""
	}
	return user.srcPath
}

// shortHash truncates a 64-hex SHA-256 to its leading 12 characters for
// readable diagnostics; shorter inputs are returned unchanged.
func shortHash(h string) string {
	if len(h) > 12 {
		return h[:12]
	}
	return h
}

// driverLoader bridges the resolver's PackageLoader interface to
// compileOne, so each `use X.Y` declaration triggers an on-demand
// stdlib compile and returns the compiled package's public symbols.
type driverLoader struct {
	ctx *compileContext
}

// LoadPackage resolves a dotted use path against the build's root set
// (R-12-DISK-9/-10), compiles the package directory that supplies it
// (R-12-HIER-4), and returns the package's public symbols. Every root,
// the standard library's included, uses the directory layout: a package
// is the directory whose path from its root is its name, and `use X`
// imports X alone, not its child packages (R-12-HIER-2).
func (l *driverLoader) LoadPackage(path []string) (map[string][]*check.Symbol, error) {
	if len(path) == 0 {
		return nil, &check.LoadError{Code: "E_USE_NOT_FOUND", Message: "empty package path"}
	}
	return l.loadFromRoots(path)
}

// underRoot reports whether path lies inside the directory root.
func underRoot(path, root string) bool {
	if path == "" || root == "" {
		return false
	}
	p, err1 := filepath.Abs(path)
	r, err2 := filepath.Abs(root)
	if err1 != nil || err2 != nil {
		return false
	}
	rel, err := filepath.Rel(r, p)
	return err == nil && rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))
}

// providerImportError reports E_SEPARATE_IMPORT when a `use` clause
// resolves to a provider unit (`package X provides P`, §12.14). A
// provider is bindable by the build but not independently importable;
// application code only ever `use`s the pure consumer P (brief 80,
// R-12-IMPL-4). Returns nil for an ordinary package. The manifest-driven
// binding path (stage 3) loads providers through a different channel, so
// this guard fires only on `use`-driven loads.
func providerImportError(cf *compiledFile) error {
	if cf == nil || cf.pkg == nil || cf.pkg.Provides == nil {
		return nil
	}
	consumer := identsDotted(cf.pkg.Provides)
	return &check.LoadError{
		Code: "E_SEPARATE_IMPORT",
		Message: fmt.Sprintf(
			"package %q is a provider (provides %s) — it is bindable by the build "+
				"but not independently importable; `use %s` instead",
			cf.stem, consumer, consumer),
	}
}

// identsDotted joins a dotted identifier path for diagnostics.
func identsDotted(ids []parse.Ident) string {
	parts := make([]string, len(ids))
	for i, id := range ids {
		parts[i] = id.Name
	}
	return strings.Join(parts, ".")
}

// loadPackageDir compiles the package directory dirPath as package
// path (R-12-HIER-4). The artefact stem is the underscore-flattened
// path, the key collectDeps and verifyLinkHashes look it up by.
func (l *driverLoader) loadPackageDir(dirPath string, path []string, strict bool) (map[string][]*check.Symbol, error) {
	absDir, err := filepath.Abs(dirPath)
	if err != nil {
		absDir = dirPath
	}
	dotted := strings.Join(path, ".")
	if cf, ok := l.ctx.compiledFiles[absDir]; ok && !(cf.fromInterface && l.ctx.forceSource > 0) {
		if e := providerImportError(cf); e != nil {
			return nil, e
		}
		return cf.publicSymbols, nil
	}
	if l.ctx.loadFailed[absDir] {
		return nil, &check.LoadError{
			Code: "E_USE_FAILED",
			Message: fmt.Sprintf("package %q (directory %s) failed to compile; its diagnostics are reported once, under the first `use` of it",
				dotted, absDir),
		}
	}
	if l.ctx.inProgress[absDir] {
		return nil, l.ctx.cycleError(absDir, dotted)
	}
	pop := l.ctx.pushLoad(absDir, dotted)
	cycleBefore := l.ctx.importCycle
	cf, err := compilePackageDirAs(dirPath, l.ctx, true, dotted, underscoreFlatten(path))
	pop()
	if err != nil && os.Getenv("BRAVAC_TRACE_UNITS") != "" {
		fmt.Fprintf(os.Stderr, "bravac: unit %s failed: %.600v\n", dotted, err)
	}
	if err != nil {
		if ce := l.ctx.cycleFailure(); ce != nil && cycleBefore == "" {
			return nil, ce
		}
		_ = strict // both strict and lenient roots surface E_USE_FAILED (brief 19 stage 7)
		failed := &check.LoadError{
			Code:    "E_USE_FAILED",
			Message: fmt.Sprintf("package %q (directory %s) found but failed to compile: %v", dotted, absDir, err),
		}
		// remembered, so no other package that uses it compiles it again
		// (an import cycle is not: it names the load stack it was met on)
		if l.ctx.importCycle == "" {
			if l.ctx.loadFailed == nil {
				l.ctx.loadFailed = map[string]bool{}
			}
			l.ctx.loadFailed[absDir] = true
		}
		return nil, failed
	}
	// A cycle recorded and swallowed inside a load that succeeded
	// must not leak into a later failure (#517).
	l.ctx.importCycle = cycleBefore
	if e := providerImportError(cf); e != nil {
		return nil, e
	}
	return cf.publicSymbols, nil
}

// underscoreFlatten produces the lowercase underscore-joined file
// stem for a dotted use path. `Collections.Map` → `collections_map`.
func underscoreFlatten(path []string) string {
	segs := make([]string, len(path))
	for i, seg := range path {
		segs[i] = snakeSegment(seg)
	}
	return strings.Join(segs, "_")
}

// snakeSegment maps one MixedCase package-name segment to its
// lower_snake file stem (R-12-DISK-7): an underscore goes before each
// capital that follows a lowercase letter or digit, and before the last
// capital of a run that a lowercase letter follows — `StringOps` →
// `string_ops`, `HTTPServer` → `http_server`, `D435Camera` →
// `d435_camera`, `Utf8` → `utf8`. Existing underscores are kept, so a
// lowercase stem maps to itself lowercased.
func snakeSegment(seg string) string {
	var b strings.Builder
	for i := 0; i < len(seg); i++ {
		c := seg[i]
		isUp := c >= 'A' && c <= 'Z'
		if isUp && i > 0 {
			prev := seg[i-1]
			prevLowerOrDigit := prev >= 'a' && prev <= 'z' || prev >= '0' && prev <= '9'
			prevUpper := prev >= 'A' && prev <= 'Z'
			nextLower := i+1 < len(seg) && seg[i+1] >= 'a' && seg[i+1] <= 'z'
			if prevLowerOrDigit || prevUpper && nextLower {
				b.WriteByte('_')
			}
		}
		if isUp {
			c += 'a' - 'A'
		}
		b.WriteByte(c)
	}
	return b.String()
}

// stemMatches reports whether a package named name may live in a file
// or directory with stem stem: the stem is the name's lower_snake form
// (snakeSegment) or, as before MixedCase names, the name itself up to
// case.
func stemMatches(name, stem string) bool {
	return strings.EqualFold(name, stem) || snakeSegment(name) == strings.ToLower(stem)
}

// collectDeps gathers the direct dependencies of pkg — the packages
// named on its `use` declarations — together with the SHA-256 of each
// dep's .bravai at compile time. The loader has already compiled and
// written each dep's .bravai by the time compileParsed reaches the
// emit-bravai step, so the lookups in ctx.compiledFiles succeed
// whenever --out is set. A `use` clause whose target has no recorded
// bravaiPath (stdout-only sub-compile) contributes a Dep with an
// empty Sha256, which round-trips through the reader and signals the
// build tool that the recorded hash is unknown.
//
// Use declarations can appear at the file level or within package and gateway bodies.
func collectDeps(pkg *parse.Package, ctx *compileContext) ([]pkgiface.Dep, error) {
	stemToCf := make(map[string]*compiledFile)
	for _, cf := range ctx.compiledFiles {
		// a dependency is a used package; the entry unit is none, and its
		// stem may be a used package's (program astar using package Astar)
		if cf == nil || !cf.isStdlib {
			continue
		}
		stemToCf[cf.stem] = cf
	}
	seen := make(map[string]bool)
	var deps []pkgiface.Dep
	for _, f := range pkg.Files {
		for _, ud := range collectFileUses(f) {
			parts := make([]string, len(ud.Path))
			for i, id := range ud.Path {
				parts[i] = id.Name
			}
			dotted := strings.Join(parts, ".")
			if seen[dotted] || check.IsCompilerBuiltPackage(dotted) {
				// A compiler-built package (Memory, Panic, Hardware)
				// has no source and no .bravai to hash.
				continue
			}
			seen[dotted] = true
			stem := underscoreFlatten(parts)
			dep := pkgiface.Dep{Name: dotted}
			if cf, ok := stemToCf[stem]; ok && cf.bravaiPath != "" {
				h, err := pkgiface.HashBravaiFile(cf.bravaiPath)
				if err != nil {
					return nil, fmt.Errorf("hash dep %s: %w", dotted, err)
				}
				dep.Sha256 = h
			}
			deps = append(deps, dep)
		}
	}
	sort.Slice(deps, func(i, j int) bool { return deps[i].Name < deps[j].Name })
	return deps, nil
}

// collectFileUses finds top-level uses and uses within package and gateway bodies.
func collectFileUses(f *parse.File) []*parse.UseDecl {
	var out []*parse.UseDecl
	for _, d := range f.Decls {
		var members []parse.Node
		switch n := d.(type) {
		case *parse.UseDecl:
			out = append(out, n)
		case *parse.PackageDecl:
			members = n.Decls
		case *parse.GatewayDecl:
			members = n.Decls
		}
		for _, member := range members {
			if use, ok := member.(*parse.UseDecl); ok {
				out = append(out, use)
			}
		}
	}
	return out
}

// writeBravaiDepsSidecar emits a `.bravai.deps` sidecar at sidecarPath
// recording the package's current source-set hash and per-dep .bravai
// hashes. The sidecar is rewritten only after a successful opt+llc so
// its presence with matching hashes is a positive declaration that the
// sibling .obj/.bc were built from these exact inputs (see
// needsRecompile and finding #80 M3a).
func writeBravaiDepsSidecar(sidecarPath, pkgName, srcSetHash string, deps []pkgiface.Dep) error {
	sf, err := os.Create(sidecarPath)
	if err != nil {
		return err
	}
	err = pkgiface.WriteSidecar(sf, &pkgiface.Sidecar{
		Package:    pkgName,
		SourceHash: srcSetHash,
		Compiler:   compilerHash(),
		Depends:    deps,
	})
	if cerr := sf.Close(); err == nil {
		err = cerr
	}
	return err
}

// compilerHash is the SHA-256 of the running executable, computed once. An
// artefact written by another compiler binary is never reused. Empty when the
// executable cannot be read, which never matches a recorded value.
var compilerHash = sync.OnceValue(func() string {
	exe, err := os.Executable()
	if err != nil {
		return ""
	}
	b, err := os.ReadFile(exe)
	if err != nil {
		return ""
	}
	h := sha256.Sum256(b)
	return hex.EncodeToString(h[:])
})

// needsRecompile implements compiler_notes_17 §15: a package needs
// recompilation when its current source-set hash differs from the
// recorded source hash, when any current dep's .bravai hash differs
// from the recorded dep hash, or when the cached .obj/.bc artefacts
// are missing.
//
// Conservative behaviour:
//   - Missing or unreadable sidecar → recompile (no recorded state to
//     compare against).
//   - Dep with empty Sha256 on either side (a stdout-only sub-compile
//     never recorded its hash) → recompile, because the cache cannot
//     verify staleness in either direction.
//   - Dep set drift (count or names differ) → recompile.
//   - Missing .obj or .bc → recompile, because skipping opt+llc would
//     leave the linker with no input.
//
// Caller guarantees: deps is sorted by Name (collectDeps does this),
// and the on-disk sidecar's depends list was written from the same
// sorted slice on the prior successful build, so a positional walk
// suffices.
func needsRecompile(sidecarPath, bcPath, srcSetHash string, deps []pkgiface.Dep) bool {
	sf, err := os.Open(sidecarPath)
	if err != nil {
		return true
	}
	sc, err := pkgiface.ReadSidecar(sf)
	sf.Close()
	if err != nil {
		return true
	}
	if sc.SourceHash != srcSetHash || sc.Compiler != compilerHash() {
		return true
	}
	if len(sc.Depends) != len(deps) {
		return true
	}
	for i := range deps {
		if deps[i].Name != sc.Depends[i].Name {
			return true
		}
		if deps[i].Sha256 == "" || sc.Depends[i].Sha256 == "" {
			return true
		}
		if deps[i].Sha256 != sc.Depends[i].Sha256 {
			return true
		}
	}
	if _, err := os.Stat(bcPath); err != nil {
		return true
	}
	return false
}

// computeSourceSetHash keys cached objects to the same snapshot that was
// parsed. An editor save during compilation belongs to a later build.
func computeSourceSetHash(pkg *parse.Package) string {
	sources := make([]pkgiface.SourceFileDigest, 0, len(pkg.Files))
	for _, f := range pkg.Files {
		if f.Name == "" {
			continue
		}
		sources = append(sources, pkgiface.SourceFileDigest{
			Name:   filepath.Base(f.Name),
			Digest: f.SourceDigest(),
		})
	}
	// Finding #257 — fold the bravac binary's own content hash into the
	// compile-cache key, mirroring what brava-verify's skip-cache epoch
	// already does with os.Executable() (verification/brava-verify/cache.go).
	// Without this, a compiler change that alters codegen for *unchanged*
	// source (lowerer/dead-value/codegen edits) is not detected and bravac
	// serves a stale .obj/.bc. A binary change now misses every cache entry
	// and forces a full recompile, the same way a stdlib edit already does.
	return foldCompilerBinary(pkgiface.SourceSetHashFromDigests(sources))
}

var (
	compilerBinaryHashOnce sync.Once
	compilerBinaryHashVal  string
)

// compilerBinaryHash returns a content hash of the running bravac
// executable, memoised for the process. Returns "" if the executable path
// or contents cannot be read, in which case foldCompilerBinary leaves the
// base hash unchanged (degrading to the pre-#257 behaviour rather than
// failing the build).
func compilerBinaryHash() string {
	compilerBinaryHashOnce.Do(func() {
		self, err := os.Executable()
		if err != nil {
			return
		}
		data, err := os.ReadFile(self)
		if err != nil {
			return
		}
		sum := sha256.Sum256(data)
		compilerBinaryHashVal = hex.EncodeToString(sum[:])
	})
	return compilerBinaryHashVal
}

// foldCompilerBinary mixes the bravac binary hash into a source-set hash
// (finding #257). Mirrors linkModeSourceHash's fold discipline so the
// result stays a stable hex digest.
func foldCompilerBinary(base string) string {
	bh := compilerBinaryHash()
	if bh == "" {
		return base
	}
	sum := sha256.Sum256([]byte(base + "\x00bravac:" + bh))
	return hex.EncodeToString(sum[:])
}

func objectSourceHash(base string, ctx *compileContext, pkg *parse.Package) string {
	f := ctx.flags
	hash := sha256.New()
	fmt.Fprint(hash, base)
	writeObjectConfig(hash, ctx)
	if f.debugInfo {
		for _, file := range pkg.Files {
			name, err := filepath.Abs(file.Name)
			if err != nil {
				name = file.Name
			}
			fmt.Fprintf(hash, "\x00%s", name)
		}
	}
	return hex.EncodeToString(hash.Sum(nil))
}

// writeObjectConfig writes into hash everything of the build, other than
// a unit's sources, that its object depends on: the optimisation level,
// DWARF, the target's features, the debug and proof flags, the promise
// mode, the LTO pre-link form, the runtime's facts and the layout
// algorithm with the target's line size.
func writeObjectConfig(hash io.Writer, ctx *compileContext) {
	f := ctx.flags
	level := f.optLevel
	if level == "" {
		level = "2"
	}
	fmt.Fprintf(hash, "\x00opt:%s\x00dwarf:%t\x00isa:%s", level, f.debugInfo, f.targetRecord().Set)
	if f.debugMode {
		fmt.Fprint(hash, "\x00debug-mode")
	}
	// whether the unit is proven decides its run-time binding checks
	// (lower.Options.Proven, finding #2109)
	fmt.Fprintf(hash, "\x00prove:%t:%t:%s:%t", f.prove, f.proveStdlib, f.provePending, f.keepChecks)
	// the promise mode is part of every unit's bitcode (Core's included):
	// a unit built in one mode is never reused in another, whichever cache
	// path reads it (compileParsed, reuseCachedObject, tryCacheHitSkip)
	if f.loops == "off" {
		fmt.Fprint(hash, "\x00loops-off")
	}
	if f.loops == "shapes" {
		fmt.Fprint(hash, "\x00loops-shapes")
	}
	if f.promises != "" && f.promises != "normal" {
		fmt.Fprintf(hash, "\x00promises:%s", f.promises)
	}
	// the unit's bitcode is LTO pre-link output (6.1): a .bc from the
	// per-unit -O pipeline is never taken for it
	fmt.Fprint(hash, "\x00prelink")
	// the facts of the runtime the unit was lowered against (2.4): a
	// runtime whose facts changed rebuilds every unit
	if rec, err := ctx.runtimeRecord(); err != nil {
		fmt.Fprint(hash, "\x00rt:unread")
	} else if rec != nil {
		fmt.Fprintf(hash, "\x00rt:%s", rec.Digest())
	}
	if f.testCellAlign != 0 {
		fmt.Fprintf(hash, "\x00test-cell-align:%d", f.testCellAlign)
	}
	if f.testInlineValues != 0 {
		fmt.Fprintf(hash, "\x00test-inline-values:%d", f.testInlineValues)
	}
	if f.testKeep != "" {
		fmt.Fprintf(hash, "\x00test-keep:%s", f.testKeep)
	}
	if f.debugHeap {
		fmt.Fprint(hash, "\x00debug-heap")
	}
	// the layout algorithm and the target's line size (value representation
	// design, section 9): a unit is never reused across two layouts, even
	// when the compiler hash would not tell them apart
	fmt.Fprintf(hash, "\x00layout:%d:%d", check.LayoutVersion, check.DefaultTarget.LineBytes)
}

func invalidateObject(sidecar string) error {
	if err := os.Remove(sidecar); err != nil && !os.IsNotExist(err) {
		return err
	}
	return nil
}

// linkModeSourceHash folds the build's link-ness into the user-program
// source-set hash (finding #223). A compile-only build returns the base
// hash unchanged, so sidecars written by prior compile-only builds stay
// valid; a --link build re-hashes base+marker so it records and compares a
// distinct value. That makes a compile-only .obj (no floor-sink fragment)
// and a --link .obj (fragment appended) never share a cache entry, forcing
// a rebuild on a mode switch, while same-mode rebuilds still match and reuse
// the cache. Caller applies this only to the user program; stdlib objects
// never carry the fragment.
func linkModeSourceHash(base string, link bool) string {
	if !link {
		return base
	}
	sum := sha256.Sum256([]byte(base + "\x00link"))
	return hex.EncodeToString(sum[:])
}

// extractPublicSymbols returns the top-level members of a compiled
// package's scope, with their Visibility tags intact. Despite the
// historical name, this returns every top-level member (public,
// internal, and private). The importer's resolver filters by
// Visibility at lookup time: lookups return Public symbols only, but
// the resolver consults the full set when it needs to distinguish a
// truly-undefined name from a hidden-but-named one (BRIEF 11.B.1).
//
// For a true package (synthesized PackageDecl wrapping members), the
// members live in cr.Scopes[PackageDecl]; outer pkgScope.Symbols
// holds only the package-name SymPackage. For a program-unit input
// (no PackageDecl), members live directly in pkgScope.Symbols. This
// helper bridges both shapes so brief 11.B.1's qualified-access
// visibility diagnostics receive the members, not just the package
// name.
// flattenGatewayUnit: a package unit whose only member is one gateway
// publishes that gateway's members instead.
func flattenGatewayUnit(out map[string][]*check.Symbol, cr *check.CheckResult) map[string][]*check.Symbol {
	// The unit's own gateway; package symbols beside it are its file-level
	// imports (use Hardware).
	var gw *check.Symbol
	for _, syms := range out {
		for _, s := range syms {
			if s.Kind == check.SymGateway {
				if gw != nil {
					return out
				}
				gw = s
			} else if s.Kind != check.SymPackage {
				return out
			}
		}
	}
	if gw == nil || gw.Decl == nil {
		return out
	}
	inner := cr.Scopes[gw.Decl]
	if inner == nil {
		return out
	}
	flat := make(map[string][]*check.Symbol)
	for name, ss := range inner.Symbols {
		for _, s := range ss {
			if s != nil {
				flat[name] = append(flat[name], s)
			}
		}
	}
	return flat
}

func extractPublicSymbols(pkg *check.Scope, cr *check.CheckResult) map[string][]*check.Symbol {
	out := make(map[string][]*check.Symbol)
	if pkg == nil {
		return out
	}
	// If pkg holds exactly one SymPackage symbol whose Decl has an
	// inner scope recorded in cr.Scopes, walk that inner scope — the
	// synthesised-package shape produced by parse.Package.Synthesize().
	var pkgSym *check.Symbol
	for _, syms := range pkg.Symbols {
		for _, s := range syms {
			if s == nil {
				continue
			}
			if s.Kind == check.SymPackage {
				if pkgSym != nil {
					pkgSym = nil
					break
				}
				pkgSym = s
			}
		}
	}
	// A unit that is one gateway (`use HwGw` of fixture/HwGw/hw_gw.brava)
	// publishes the gateway's members, so `HwGw.f` / `HwGw.CONST` resolve
	// for its users (GATEWAY-LEFTOVERS, #438).
	if pkgSym == nil && cr != nil {
		var gwSym *check.Symbol
		n := 0
		for _, syms := range pkg.Symbols {
			for _, s := range syms {
				if s != nil && s.Kind == check.SymGateway {
					gwSym = s
					n++
				}
			}
		}
		if n == 1 && gwSym.Decl != nil {
			pkgSym = gwSym
		}
	}
	if pkgSym != nil && pkgSym.Decl != nil && cr != nil {
		if inner := cr.Scopes[pkgSym.Decl]; inner != nil {
			for name, syms := range inner.Symbols {
				for _, s := range syms {
					// The package's own `use` bindings are not
					// re-exported (R-12-USE-1, finding #733).
					if s == nil || s.Imported {
						continue
					}
					out[name] = append(out[name], s)
				}
			}
			return flattenGatewayUnit(out, cr)
		}
	}
	for name, syms := range pkg.Symbols {
		for _, s := range syms {
			if s == nil || s.Imported {
				continue
			}
			out[name] = append(out[name], s)
		}
	}
	return flattenGatewayUnit(out, cr)
}

// resolveManifest implements R-14-MANIFEST-5: produce a non-nil
// *pkgiface.Manifest for the compile by consulting three sources in
// order of authority:
//
//  1. `--manifest <path>` — explicit override. Missing file is a hard
//     error (E_MANIFEST_NOT_FOUND surfaces through LoadManifest).
//  2. `./manifest.brava` next to the user source — auto-discovery.
//     The probe target is the user source's parent directory, not
//     the bravac process's cwd, so directory-form package compiles
//     pick up a sibling manifest the same way.
//  3. In-memory synthesis with `panic_sink = Console` and a target
//     triple drawn from `--target` (if supplied) or the host's
//     GOOS/GOARCH via hostTargetTriple().
//
// Finding #63 M4. The link step (M5) is the first consumer.
func resolveManifest(f flags, srcPath string) (*pkgiface.Manifest, error) {
	m, err := resolveManifestFile(f, srcPath)
	if err == nil && m != nil {
		// BRAVAC_FORCE_TARGET retargets a build whose manifest names
		// another triple (the Linux gate runs the suite's fixtures, whose
		// manifests say Windows, against the Linux runtime).
		if t := os.Getenv("BRAVAC_FORCE_TARGET"); t != "" {
			m.TargetTriple = t
			if strings.Contains(strings.ToLower(t), "linux") {
				// the fixtures' Windows providers become the Linux ones
				for i := range m.Providers {
					switch m.Providers[i].Provider {
					case "ClockWindows":
						m.Providers[i].Provider = "ClockLinux"
					case "RandomWindows":
						m.Providers[i].Provider = "RandomLinux"
					}
				}
			}
		}
	}
	return m, err
}

func resolveManifestFile(f flags, srcPath string) (*pkgiface.Manifest, error) {
	if f.manifest != "" {
		return pkgiface.LoadManifest(f.manifest)
	}
	if probe := autoManifestProbePath(srcPath); probe != "" {
		if _, err := os.Stat(probe); err == nil {
			return pkgiface.LoadManifest(probe)
		}
	}
	// R-14-MANIFEST-14: only a single-file script builds against the
	// synthesised default; any other source root needs its manifest.
	if err := requireSingleFileScript(srcPath); err != nil {
		return nil, err
	}
	triple := f.target
	if triple == "" {
		triple = hostTargetTriple()
	}
	return pkgiface.SynthesizeDefaultManifest(triple), nil
}

// entryPointPattern recognises a program entry-point file: one holding
// a top-level `function main` (R-12-FILE-1, R-12-DISK-8).
var entryPointPattern = regexp.MustCompile(`(?m)^function[ \t]+main[ \t]*\(`)

// requireSingleFileScript implements R-14-MANIFEST-14 for a build with
// no manifest file and no --manifest. The build is legal only when the
// entry-point file is a single-file script: its source root holds no
// package directory (R-12-DISK-8: an identifier-named subdirectory
// holding `.brava` files) and no `.brava` file other than program
// files, so the program is that file plus the standard library. Sibling
// program files are other programs sharing the root (a root holds the
// manifest and program files, R-12-DISK-8) and are not part of this one.
// A non-program input (a package file or directory compiled on its own)
// is not an entry point and is not checked here.
func requireSingleFileScript(srcPath string) error {
	abs, err := filepath.Abs(srcPath)
	if err != nil {
		return nil
	}
	info, err := os.Stat(abs)
	if err != nil || info.IsDir() {
		return nil
	}
	src, err := os.ReadFile(abs)
	if err != nil || !entryPointPattern.Match(src) {
		return nil
	}
	root := filepath.Dir(abs)
	entries, err := os.ReadDir(root)
	if err != nil {
		return nil
	}
	for _, e := range entries {
		name := e.Name()
		full := filepath.Join(root, name)
		if e.IsDir() {
			if !packageIdent.MatchString(name) {
				continue
			}
			if subs, _ := enumerateBravaSources(full); len(subs) > 0 {
				return fmt.Errorf("E_MANIFEST_NOT_FOUND: %s: no manifest.brava in the program's source root, "+
					"which holds the package directory %s/ and so is not a single-file script (R-14-MANIFEST-14)",
					filepath.Join(root, "manifest.brava"), name)
			}
			continue
		}
		if !strings.HasSuffix(name, ".brava") || name == "manifest.brava" || sameDir(full, abs) {
			continue
		}
		other, rerr := os.ReadFile(full)
		if rerr == nil && entryPointPattern.Match(other) {
			continue
		}
		return fmt.Errorf("E_MANIFEST_NOT_FOUND: %s: no manifest.brava in the program's source root, "+
			"which holds the source file %s besides the entry point and so is not a single-file script (R-14-MANIFEST-14)",
			filepath.Join(root, "manifest.brava"), name)
	}
	return nil
}

// manifestRoots validates and resolves the manifest's `roots`
// (R-14-MANIFEST-18): each member is a `/`-separated path relative to
// the program's source root naming a directory. An absolute member, or
// one naming no directory, is E_ROOT_NOT_FOUND.
func manifestRoots(m *pkgiface.Manifest, srcPath string) ([]string, error) {
	if m == nil || len(m.Roots) == 0 {
		return nil, nil
	}
	base := ""
	if m.Path != "" {
		base = filepath.Dir(m.Path)
	} else if abs, err := filepath.Abs(srcPath); err == nil {
		base = abs
		if info, serr := os.Stat(abs); serr == nil && !info.IsDir() {
			base = filepath.Dir(abs)
		}
	}
	if abs, err := filepath.Abs(base); err == nil {
		base = abs
	}
	var out []string
	for _, r := range m.Roots {
		isAbs := strings.HasPrefix(r, "/") || strings.HasPrefix(r, `\`) ||
			filepath.IsAbs(r) || filepath.VolumeName(r) != ""
		if isAbs {
			return nil, fmt.Errorf("E_ROOT_NOT_FOUND: %s: library root %q is absolute; "+
				"a root is written relative to the program's source root (R-14-MANIFEST-18)", m.Path, r)
		}
		dir := filepath.Join(base, filepath.FromSlash(r))
		info, err := os.Stat(dir)
		if err != nil || !info.IsDir() {
			return nil, fmt.Errorf("E_ROOT_NOT_FOUND: %s: library root %q names no directory (looked for %s; R-14-MANIFEST-18)",
				m.Path, r, dir)
		}
		out = append(out, dir)
	}
	return out, nil
}

// checkNoManifestContent implements R-14-MANIFEST-7: user source
// contains no manifest content. The build manifest lives only in
// `manifest.brava`; a user compilation unit that declares the constant
// `MANIFEST: BuildManifest` or says `use BuildManifest` is
// E_MANIFEST_IN_SOURCE.
func checkNoManifestContent(pkg *parse.Package) error {
	var visit func(decls []parse.Node, file string) error
	visit = func(decls []parse.Node, file string) error {
		for _, d := range decls {
			switch n := d.(type) {
			case *parse.ConstDecl:
				// A §21 system manifest (`MANIFEST: Manifest`) is a
				// different construct; only the build manifest is barred.
				if n.Name.Name == "MANIFEST" && pkgiface.IsBuildManifestType(n.Typ) {
					return manifestInSource(file, n, "declares the build-manifest constant MANIFEST: BuildManifest")
				}
			case *parse.UseDecl:
				if len(n.Path) > 0 && n.Path[0].Name == "BuildManifest" {
					return manifestInSource(file, n, "says `use BuildManifest`")
				}
			case *parse.PackageDecl:
				if err := visit(n.Decls, file); err != nil {
					return err
				}
			}
		}
		return nil
	}
	for _, f := range pkg.Files {
		if f == nil {
			continue
		}
		if err := visit(f.Decls, f.Name); err != nil {
			return err
		}
	}
	return nil
}

func manifestInSource(file string, n parse.Node, what string) error {
	loc := file
	if src, err := os.ReadFile(file); err == nil {
		line, col := diag.LineCol(src, parse.NodeSpan(n).Start)
		loc = fmt.Sprintf("%s:%d:%d", file, line, col)
	}
	return fmt.Errorf("%s: error E_MANIFEST_IN_SOURCE: user source %s; the build manifest lives only in "+
		"manifest.brava in the program's source root (R-14-MANIFEST-7)", loc, what)
}

// autoManifestProbePath returns the absolute path the auto-discovery
// branch of resolveManifest checks for `./manifest.brava`. The probe
// sits beside the user's source: for a file input, that is the file's
// parent directory; for a directory input it is the directory itself.
// An empty return value disables auto-discovery (only reached when
// srcPath cannot be stat'd, which compile() catches separately).
func autoManifestProbePath(srcPath string) string {
	abs, err := filepath.Abs(srcPath)
	if err != nil {
		return ""
	}
	info, err := os.Stat(abs)
	if err != nil {
		return ""
	}
	base := abs
	if !info.IsDir() {
		base = filepath.Dir(abs)
	}
	return filepath.Join(base, "manifest.brava")
}

// emitFloorDeliverFragment defines the floor dispatch and its immutable
// manifest data. Normal and fatal delivery use separate fixed-size scratch:
// a fatal fault can interrupt a delivery while it owns the ordinary buffer.
func emitFloorDeliverFragment(ctx *compileContext) (string, error) {
	var m *pkgiface.Manifest
	if ctx != nil {
		m = ctx.Manifest
	}
	sink := pkgiface.PanicSink{Kind: pkgiface.PanicSinkConsole}
	if m != nil {
		sink = m.PanicSink
	}

	var globals, body strings.Builder
	declared := map[string]bool{}
	scratchBytes := 0
	hasMail := false
	emit := func(prefix, symbol, signature, args string) {
		if !declared[symbol] {
			fmt.Fprintf(&globals, "declare %s %s(%s)\n", prefix, symbol, signature)
			declared[symbol] = true
		}
		fmt.Fprintf(&body, "  call %s %s(%s)\n", prefix, symbol, args)
	}
	var dispatch func(pkgiface.PanicSink) error
	dispatch = func(choice pkgiface.PanicSink) error {
		args, signature := "ptr %value, i64 %kind", "ptr, i64"
		var target string
		switch choice.Kind {
		case pkgiface.PanicSinkComposite:
			for _, child := range choice.Parts {
				if err := dispatch(child); err != nil {
					return err
				}
			}
			return nil
		case pkgiface.PanicSinkUser:
			sym, err := resolveUserFloorSink(ctx, choice.UserClass)
			if err != nil {
				return err
			}
			if userFloorNoRaise(ctx, choice.UserClass) {
				emit("ptr", sym+".nr", "ptr, ptr", "ptr null, ptr null")
			} else {
				emit("ptr", sym, "ptr, ptr, ptr", "ptr %ust, ptr null, ptr null")
			}
			return nil
		case pkgiface.PanicSinkConsole, pkgiface.PanicSinkEventLog:
			target = "console"
			if choice.Kind == pkgiface.PanicSinkEventLog {
				target = "event_log"
			}
			scratchBytes = max(scratchBytes, 8192)
			args += ", ptr %scratch, i1 %fatal"
			signature += ", ptr, i1"
		case pkgiface.PanicSinkSilent:
			return nil
		case pkgiface.PanicSinkMail:
			name := fmt.Sprintf("@brava_floor_mail_%d", globals.Len())
			if err := smtpFloorConfig(&globals, name, choice.Mail, ctx != nil && targetIsLinux(ctx)); err != nil {
				return fmt.Errorf("E_PANIC_SINK_UNRESOLVED: %w", err)
			}
			target = "mail"
			hasMail = true
			scratchBytes = 131072
			args += fmt.Sprintf(", ptr %%scratch, ptr %s, i1 %%fatal", name)
			signature += ", ptr, ptr, i1"
		case pkgiface.PanicSinkCrashDump:
			dir := choice.CrashDir
			if dir == "" || strings.ContainsRune(dir, 0) || len(dir) > 4000 {
				return fmt.Errorf("E_PANIC_SINK_UNRESOLVED: CrashDump.dir must be a nonempty path of at most 4000 UTF-8 bytes")
			}
			if !strings.HasSuffix(dir, "/") && !(ctx != nil && !targetIsLinux(ctx) && strings.HasSuffix(dir, "\\")) {
				dir += "/"
			}
			dir += "brava-panic-"
			name := fmt.Sprintf("@brava_floor_dir_%d", globals.Len())
			fmt.Fprintf(&globals, "%s = private constant [%d x i8] c\"", name, len(dir))
			for _, b := range []byte(dir) {
				fmt.Fprintf(&globals, "\\%02X", b)
			}
			globals.WriteString("\"\n")
			target = "crash_dump"
			scratchBytes = 131072
			args += fmt.Sprintf(", ptr %%scratch, ptr %s, i64 %d, i1 %%fatal", name, len(dir))
			signature += ", ptr, ptr, i64, i1"
		default:
			return fmt.Errorf("E_PANIC_SINK_UNRESOLVED: %s", choice.Kind)
		}
		sym, status := lower.RuntimeFunctionABI(ctx.rtRecord, "brava_rt_"+target+"_floor_deliver")
		ret := "void"
		if status {
			ret = "i1"
		}
		emit(ret, "@"+sym, signature, args)
		return nil
	}
	if err := dispatch(sink); err != nil {
		return "", err
	}

	var sb strings.Builder
	sb.WriteString("\n; R-15-FLOOR-3 / manifest floor-sink dispatch\n")
	sb.WriteString(globals.String())
	if scratchBytes != 0 {
		fmt.Fprintf(&sb, "@brava_floor_buffers = private global [2 x [%d x i8]] zeroinitializer, align 16\n", scratchBytes)
	}
	initBody := ""
	if hasMail {
		sym, status := lower.RuntimeFunctionABI(ctx.rtRecord, "brava_rt_mail_floor_init")
		ret := "void"
		if status {
			ret = "i1"
		}
		fmt.Fprintf(&sb, "declare %s @%s(ptr, ptr)\n", ret, sym)
		initBody = fmt.Sprintf("  call %s @%s(ptr @brava_floor_buffers, ptr getelementptr ([2 x [%d x i8]], ptr @brava_floor_buffers, i64 0, i64 1))\n", ret, sym, scratchBytes)
	}
	fmt.Fprintf(&sb, "define void @brava_floor_init() {\n%s  ret void\n}\n", initBody)
	sb.WriteString("define void @brava_floor_deliver(ptr %value, i64 %kind, i1 %fatal) {\n")
	if strings.Contains(body.String(), "%ust") {
		sb.WriteString("  %ust = alloca i1\n")
	}
	if scratchBytes != 0 {
		sb.WriteString("  %buffer = zext i1 %fatal to i64\n")
		fmt.Fprintf(&sb, "  %%scratch = getelementptr [2 x [%d x i8]], ptr @brava_floor_buffers, i64 0, i64 %%buffer\n", scratchBytes)
		sb.WriteString("  store i64 0, ptr %scratch, align 16\n")
	}
	sb.WriteString(body.String())
	sb.WriteString("  ret void\n}\n")
	sb.WriteString("\n; R-13-SCHED-1 / R-14-MANIFEST-20: scheduler pool size (0 = one per processor)\n")
	workers := schedWorkers(m)
	if ctx != nil && ctx.flags.schedSeed != 0 {
		workers = 1 // a permuted schedule is one worker's choice sequence
	}
	fmt.Fprintf(&sb, "@brava_sched_workers = global i64 %d, align 8\n", workers)
	seed := int64(0)
	if ctx != nil {
		seed = ctx.flags.schedSeed
	}
	sb.WriteString("\n; test-only scheduler seed (--sched-seed, R-13-DET-1 fixtures); 0 = production order\n")
	fmt.Fprintf(&sb, "@brava_sched_seed = global i64 %d, align 8\n", seed)
	ff, kt := fatalExitCodes(m)
	sb.WriteString("\n; R-15-EXIT-3 / R-15-EXIT-4: exit codes of the fatal end (brava_rt_fatal)\n")
	fmt.Fprintf(&sb, "@brava_foreign_fault_exit_code = global i64 %d, align 8\n", ff)
	fmt.Fprintf(&sb, "@brava_kill_timeout_exit_code = global i64 %d, align 8\n", kt)
	sb.WriteString("\n; R-13-KILL-5 / R-14-MANIFEST-21: kill grace period in milliseconds\n")
	fmt.Fprintf(&sb, "@brava_sched_grace_ms = global i64 %d, align 8\n", killGraceMilliseconds(m))
	sb.WriteString(callbackTableFragment(callbackValues(ctx)))
	sb.WriteString(memoryRegionFragment(memoryRegion(ctx), memoryRegionFixed(ctx)))
	return sb.String(), nil
}

// killGraceMilliseconds is the kill grace period (R-13-KILL-5): the
// manifest's `kill_grace_milliseconds`, default 5000; 0 means unstated.
func killGraceMilliseconds(m *pkgiface.Manifest) int {
	if m != nil && m.KillGraceMilliseconds != 0 {
		return m.KillGraceMilliseconds
	}
	return 5000
}

// fatalExitCodes are the process exit codes of a ForeignFault and of a
// KillTimeout (R-15-EXIT-3, R-15-EXIT-4): the manifest's
// `foreign_fault_exit_code` (default 139) and `kill_timeout_exit_code`
// (default 137); 0 in the manifest means the field is unstated.
func fatalExitCodes(m *pkgiface.Manifest) (foreignFault, killTimeout int) {
	foreignFault, killTimeout = 139, 137
	if m != nil {
		if m.ForeignFaultExitCode != 0 {
			foreignFault = m.ForeignFaultExitCode
		}
		if m.KillTimeoutExitCode != 0 {
			killTimeout = m.KillTimeoutExitCode
		}
	}
	return
}

// schedWorkers is the pool size the program's runtime reads at its
// first scheduler call (R-13-SCHED-1, R-14-MANIFEST-20): the manifest's
// `workers`, except that a build binding Clock to ClockMocked runs in
// single-worker mode, whose deterministic interleaving mock time needs.
func schedWorkers(m *pkgiface.Manifest) int {
	if m == nil {
		return 0
	}
	for _, pb := range m.Providers {
		if pb.Consumer == "Clock" && pb.Provider == "ClockMocked" {
			return 1
		}
	}
	return m.Workers
}

// resolveUserFloorSink resolves a build manifest's
// `panic_sink = PanicSinkChoice.User(class_name = "Package.Class")`
// to the mangled `deliver` symbol of the named PanicSink-implementing
// class in the compiled package graph. Finding #124 (§15.8.6
// R-15-FLOOR-3 User variant).
//
// The dotted name's last segment is the class leaf; the preceding
// segment is the package whose leaf name must match a compiled
// package in ctx.compiledFiles. The class must declare `is PanicSink`
// (verified via check.IsPanicSinkImpl; the panics-none / alloc-free
// floor invariants were already enforced at the class's definition
// site by checkPanicSinkInvariants). Class methods mangle as
// ir.Mangle(pkg, name) with no class-name component (lower/preregister),
// so the deliver symbol is ir.Mangle(pkg, "deliver").
//
// Any mis-resolution — malformed name, package not compiled, class not
// found, or class not a PanicSink — returns an error whose message
// begins E_PANIC_SINK_UNRESOLVED, failing the compile.
func resolveUserFloorSink(ctx *compileContext, dotted string) (string, error) {
	idx := strings.LastIndex(dotted, ".")
	if idx <= 0 || idx == len(dotted)-1 {
		return "", fmt.Errorf(
			"E_PANIC_SINK_UNRESOLVED: panic_sink User(class_name=%q) must be a package-qualified name \"Package.Class\"",
			dotted)
	}
	pkgName := dotted[:idx]
	className := dotted[idx+1:]
	// The compiled package's leaf name (parse.Package.Name) is the last
	// path segment; match the dotted name's package part against it.
	pkgLeaf := pkgName
	if i := strings.LastIndex(pkgName, "."); i >= 0 {
		pkgLeaf = pkgName[i+1:]
	}
	if ctx != nil {
		for _, cf := range ctx.compiledFiles {
			if cf == nil || cf.pkg == nil || cf.pkg.Name != pkgLeaf {
				continue
			}
			for _, zone := range [][]parse.PackageEntry{cf.pkg.Public, cf.pkg.Internal} {
				for _, e := range zone {
					cd, ok := e.Decl.(*parse.ClassDecl)
					if !ok || cd.Name.Name != className {
						continue
					}
					if !check.IsPanicSinkImpl(cd) {
						return "", fmt.Errorf(
							"E_PANIC_SINK_UNRESOLVED: class %q in package %q does not implement PanicSink (panic_sink User(class_name=%q))",
							className, pkgLeaf, dotted)
					}
					return ir.Mangle(pkgLeaf, "deliver"), nil
				}
			}
		}
	}
	return "", fmt.Errorf(
		"E_PANIC_SINK_UNRESOLVED: no PanicSink class %q found in compiled package %q for panic_sink User(class_name=%q)",
		className, pkgLeaf, dotted)
}

// userFloorNoRaise reports whether the User floor sink's deliver is
// proved to raise nothing by its own unit (its interface's `no_raise`):
// under the status ABI it is then the plain `.nr` symbol.
func userFloorNoRaise(ctx *compileContext, dotted string) bool {
	idx := strings.LastIndex(dotted, ".")
	if idx <= 0 || ctx == nil {
		return false
	}
	pkgLeaf, className := dotted[:idx], dotted[idx+1:]
	if i := strings.LastIndex(pkgLeaf, "."); i >= 0 {
		pkgLeaf = pkgLeaf[i+1:]
	}
	for _, cf := range ctx.compiledFiles {
		if cf == nil || cf.pkg == nil || cf.pkg.Name != pkgLeaf || cf.cr == nil || cf.cr.Effects == nil {
			continue
		}
		for _, zone := range [][]parse.PackageEntry{cf.pkg.Public, cf.pkg.Internal} {
			for _, e := range zone {
				cd, ok := e.Decl.(*parse.ClassDecl)
				if !ok || cd.Name.Name != className {
					continue
				}
				for _, m := range cd.Public {
					if fd, ok := m.(*parse.FunctionDecl); ok && fd.Name.Name == "deliver" {
						return cf.cr.Effects.NoRaise[fd]
					}
				}
			}
		}
	}
	return false
}

// hostTargetTriple builds an LLVM-style target triple from the host's
// GOOS / GOARCH. Used by resolveManifest when the build manifest is
// synthesised in-memory and no `--target` override is supplied. The
// mapping covers the platforms Brava ships on; unknown combinations
// fall through to a generic `<arch>-unknown-<os>` shape so the value
// is always non-empty and structurally well-formed.
func hostTargetTriple() string {
	arch := runtime.GOARCH
	switch arch {
	case "amd64":
		arch = "x86_64"
	case "arm64":
		arch = "aarch64"
	case "386":
		arch = "i386"
	}
	switch runtime.GOOS {
	case "windows":
		return arch + "-pc-windows-msvc"
	case "linux":
		return arch + "-unknown-linux-gnu"
	case "darwin":
		return arch + "-apple-darwin"
	case "freebsd":
		return arch + "-unknown-freebsd"
	}
	return arch + "-unknown-" + runtime.GOOS
}

// emitCoreJSON translates the checked user program to Featherweight core
// terms and writes them as JSON (Lean's derived encoding of
// lean/featherweight/Featherweight/Core.lean). A construct outside the
// translated fragment is an E_CORE_UNSUPPORTED error; nothing is dropped.
func emitCoreJSON(cf *compiledFile, f flags, ctx *compileContext) error {
	var src []byte
	if info, err := os.Stat(cf.srcPath); err == nil && !info.IsDir() {
		src, _ = os.ReadFile(cf.srcPath)
	}
	// the functions of the other units the program loads: a call of one with a
	// Brava body is translated in its own unit's scope (core.TranslateUnits)
	owner := map[*parse.FunctionDecl]*check.CheckResult{}
	libPkg := map[*parse.FunctionDecl]string{}
	for _, other := range ctx.compiledFiles {
		if other == nil || other.file == nil || other == cf {
			continue
		}
		pkg := ""
		if other.isStdlib || underStdlibRoot(other.srcPath, []string{ctx.flags.stdlibPath}) {
			pkg = unitPackage(other.file)
			if gw := findProviderGateway(other.pkg); pkg == "" && gw != nil && len(gw.Name) == 1 {
				pkg = gw.Name[0].Name
			}
		}
		owner[core.UnitKey()] = other.cr // a package of constants only: its initialisers read in its scope
		parse.Walk(other.file, func(n parse.Node) {
			if fd, ok := n.(*parse.FunctionDecl); ok {
				owner[fd] = other.cr
				if pkg != "" {
					libPkg[fd] = pkg
				}
			}
		})
	}
	term, ds := core.TranslateUnitsWithProviders(cf.file, cf.cr, owner, libPkg, ctx.coreProviderSlots)
	if diag.HasErrors(ds) {
		return fmt.Errorf("%s", diag.Report(ds, src))
	}
	out, err := core.Encode(term)
	if err != nil {
		return err
	}
	if f.out == "" {
		_, err = os.Stdout.Write(out)
		return err
	}
	if err := os.MkdirAll(f.out, 0o755); err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(f.out, cf.stem+".core.json"), out, 0o644)
}

// printOIRCoverage writes one OIRCOV JSON line per function of the unit:
// whether the P4 OIR builder accepts it (and insertion and the validator
// agree), or the refusal's reason (docs/implement/rc_migration_plan.md P4; the successor
// of the rc spike's -rc-coverage). A validator failure is reported, not
// raised.
func printOIRCoverage(pkg *parse.Package, cr *check.CheckResult) {
	rep := lower.BuildShadowRecording(pkg, cr)
	for _, r := range rep.Records {
		b, err := json.Marshal(r)
		if err != nil {
			continue
		}
		fmt.Println("OIRCOV " + string(b))
	}
}

// isRuntimeUnit reports whether the unit at cacheKey (package pkgName; root
// when it is the entry unit) is compiler-private, so the checker grants it
// the runtime's carve-outs (CheckResult.RuntimeUnit, finding #904): the
// entry unit of a --runtime-unit build (the language runtime, rt.bat), or
// the typed-collection package the lowerer instantiates
// (lower.TypedCollPackage) as loaded from the shipped standard library
// root. A package of the same name anywhere else, a program's own
// `Runtime` package included, is an ordinary package.
func (ctx *compileContext) isRuntimeUnit(cacheKey, pkgName string, root bool) bool {
	if (root && ctx.flags.runtimeUnit) || ctx.runtimeUnitAt(cacheKey) {
		return true
	}
	return pkgName == lower.TypedCollPackage && ctx.flags.stdlibPath != "" &&
		underStdlibRoot(cacheKey, []string{ctx.flags.stdlibPath})
}

// llcCodegenFlags are llc's code generation options for every module bravac
// and the runtime's build (rt.bat, rt_debug.bat) compile:
//   - integer division and remainder wider than 64 bits, and conversions
//     between floating point and integers wider than 64 bits, expanded into
//     inline code (LLVM's ExpandLargeDivRem / ExpandLargeFpConvert passes)
//     instead of calls of compiler-rt's __divti3, __modti3, __floattidf,
//     __fixdfti: the image links no C object (D-RC-19, R11a; compiler-rt is
//     C, and its /GS build needed the CRT's stack cookie, finding #453).
//
// The processor features come from the build's target record (B2,
// facts.Target): llcFlags.
var llcCodegenFlags = []string{"-expand-div-rem-bits=64", "-expand-fp-convert-bits=64"}

// targetRecord is the build's target record (B2): its triple and its
// instruction set (-instruction-set, or the manifest's, resolved by
// compile; the default before).
func (f flags) targetRecord() facts.Target {
	set, err := facts.ParseInstructionSet(f.instructionSet)
	if err != nil {
		panic("bravac: an unchecked instruction set: " + f.instructionSet) // (run checks the flag, compile the manifest)
	}
	return facts.Target{Triple: f.target, Set: set}
}

// llcFlags are llc's options for the build: the target's features and
// llcCodegenFlags.
func (f flags) llcFlags() []string {
	return append([]string{f.targetRecord().Mattr()}, llcCodegenFlags...)
}

// verifyLinkSeals checks W6 for every input linkAll links: the module the
// bitcode was built from, its sibling `.ll`, carries bravac's seal.
func verifyLinkSeals(user *compiledFile, ctx *compileContext, f flags) error {
	inputs := []string{user.bcPath}
	for _, cf := range ctx.compiledFiles {
		if cf.isStdlib && cf.bcPath != "" {
			inputs = append(inputs, cf.bcPath)
		}
	}
	inputs = append(inputs, ctx.extraBCs...)
	rt, err := runtimeObject(f, "rt_debug.bat")
	if err != nil {
		return err
	}
	// the runtime's modules: its units', or the single module's
	rtMods, err := runtimeModules(rt)
	if err != nil {
		return err
	}
	inputs = append(inputs, rtMods...)
	sort.Strings(inputs)
	for _, in := range inputs {
		ll := sealedModuleOf(in)
		data, err := os.ReadFile(ll)
		if err != nil {
			return fmt.Errorf("link: W6: %s has no module beside it (%s): only bitcode bravac built from a sealed module is linked (D-RC-19)", in, ll)
		}
		if err := lower.CheckSeal(string(data)); err != nil {
			return fmt.Errorf("link: %s: %v", ll, err)
		}
	}
	// the sealed modules' declarations agree with their definitions
	return checkAgreement(inputs)
}

// linuxSharedImports refuses a Linux build whose gateways bind symbols of a
// named shared library (`is external "lib" "sym"`): the executable is static,
// with no dynamic loader, so such a symbol could never resolve. The link
// would end in an undefined-symbol error naming no cause; this names it.
func linuxSharedImports(user *compiledFile, ctx *compileContext) error {
	var found []string
	scan := func(input string) {
		if input == "" {
			return
		}
		data, err := os.ReadFile(sealedModuleOf(input))
		if err != nil {
			return
		}
		for _, line := range strings.Split(string(data), "\n") {
			if rest, ok := strings.CutPrefix(strings.TrimSpace(line), "; brava-import "); ok {
				found = append(found, rest)
			}
		}
	}
	scan(user.bcPath)
	for _, cf := range ctx.compiledFiles {
		if cf.isStdlib {
			scan(cf.bcPath)
		}
	}
	if len(found) == 0 {
		return nil
	}
	sort.Strings(found)
	return fmt.Errorf("link: a Linux build is static (no dynamic loader): gateway imports of shared libraries cannot be bound (%s)", strings.Join(found, ", "))
}

// dumpLayouts prints, for -dump-layouts, the layout of every group, class
// and union the unit declares (plan step 1 of
// docs/implement/value_representation_plan.md), sorted by name.
func dumpLayouts(stem string, cr *check.CheckResult) {
	type entry struct {
		name string
		ti   *check.TypeInfo
	}
	var types []entry
	seen := map[*check.TypeInfo]bool{}
	for _, sym := range cr.Symbols {
		if sym == nil || sym.Kind != check.SymType || sym.Type == nil || seen[sym.Type] {
			continue
		}
		switch sym.Type.Kind {
		case check.TkGroup, check.TkClass, check.TkUnion:
			seen[sym.Type] = true
			types = append(types, entry{sym.Name, sym.Type})
		}
	}
	sort.Slice(types, func(i, j int) bool { return types[i].name < types[j].name })
	lz := check.NewLayouter(check.DefaultTarget)
	for _, e := range types {
		fmt.Printf("LAYOUT %s.%s %s\n", stem, e.name, lz.LayoutOf(e.ti))
	}
}

// registerTestKnobs registers the testing knobs: options the fixtures and
// tests use to exercise a path no ordinary build takes.
func registerTestKnobs(fs *flag.FlagSet, f *flags) {
	fs.IntVar(&f.testCellAlign, "test-cell-align", 0, "testing knob: acquire every class, group and variant cell on at least this boundary (16, 32 or 64), exercising the Store's aligned acquire")
	fs.StringVar(&f.testKeep, "test-keep", "", "testing knob: list these functions (symbols, comma separated) of the unit in its @llvm.used, so the reachability gate must refuse the image (R-14-REACH-1)")
}
