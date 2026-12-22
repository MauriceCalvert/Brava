package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"time"

	"bravac/check"
	"bravac/parse"
	pkgiface "bravac/pkg"
)

func TestDriverCheckOnly(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	if err := compile(src, flags{checkOnly: true}); err != nil {
		t.Fatalf("check-only: %v", err)
	}
}

func TestDriverEmitIR(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, `function add(x: Integer, y: Integer) return Integer require x >= -1000 and x <= 1000 and y >= -1000 and y <= 1000 is
    return x + y
end add
`)
	out := filepath.Join(dir, "out")
	// stopAfterIR is the supported way to harvest .ll/.bravai without
	// LLVM tools. (This test formerly passed fake opt/llc paths and
	// relied on the driver swallowing their failure — the finding #413
	// masking bug, fixed 2026-06-10: an opt/llc failure now fails the
	// compile, asserted below.)
	if err := compile(src, flags{
		out:         out,
		stopAfterIR: true,
	}); err != nil {
		t.Fatalf("emit-ir: %v", err)
	}
	if err := compile(src, flags{
		out:     filepath.Join(dir, "out2"),
		optPath: "nope-opt",
		llcPath: "nope-llc",
	}); err == nil {
		t.Fatalf("compile with a failing opt must fail (finding #413)")
	}
	ll, err := os.ReadFile(filepath.Join(out, "tiny.ll"))
	if err != nil {
		t.Fatalf("read ll: %v", err)
	}
	if !strings.Contains(string(ll), "@llvm.sadd.with.overflow.i64") {
		t.Errorf("IR missing overflow-checked arithmetic:\n%s", ll)
	}
	bravai, err := os.ReadFile(filepath.Join(out, "tiny.bravai"))
	if err != nil {
		t.Fatalf("read bravai: %v", err)
	}
	if !strings.Contains(string(bravai), "function add(") {
		t.Errorf("bravai missing function entry:\n%s", bravai)
	}
	if !strings.Contains(string(bravai), "bravai 5") {
		t.Errorf("bravai missing version header:\n%s", bravai)
	}
}

func TestDriverSingleRealLiteralPrecision(t *testing.T) {
	src := filepath.Join(t.TempDir(), "precision.brava")
	writeFile(t, src, `type Single is digits 6 -2.0..2.0
type Wide is digits 15 -2.0..2.0

function exact_single() return Single require none ensure none is
    observed: Single = 1.000000059604644775390626
    return observed
end exact_single

function exact_negative() return Single require none ensure none is
    observed: Single = -1.000000059604644775390626
    return observed
end exact_negative

function exact_wide() return Wide require none ensure none is
    observed: Wide = 1.000000059604644775390626
    return observed
end exact_wide

function exact_expression() return Single require none ensure none is
    observed: Single = 1.0 + 0.000000059604644775390626
    return observed
end exact_expression
`)
	out := t.TempDir()
	if err := compile(src, flags{out: out, stopAfterIR: true, prove: true}); err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(filepath.Join(out, "precision.ll"))
	if err != nil {
		t.Fatal(err)
	}
	ir := string(data)
	if strings.Count(ir, "0x3FF0000020000000") < 3 {
		t.Fatalf("want directly rounded constants in all three binary32 functions:\n%s", ir)
	}
	if !strings.Contains(ir, "1.000000059604644775390626") {
		t.Fatalf("want the unchanged binary64 literal spelling:\n%s", ir)
	}
}

func TestDriverLinkMissingTool(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function main() is\nend main\n")
	out := filepath.Join(dir, "out")
	err := compile(src, flags{
		out:  out,
		link: true,
		optPath: "nope-opt",
		llcPath: "nope-llc",
		linker:  "nope-linker",
	})
	// Finding #413: a missing/failing opt now FAILS the compile instead
	// of being swallowed. The .ll is still written first (the emit
	// precedes the opt invocation), which the second assert pins.
	if err == nil {
		t.Fatalf("compile with missing LLVM tools must fail (finding #413)")
	}
	if _, err := os.Stat(filepath.Join(out, "tiny.ll")); err != nil {
		t.Errorf(".ll not written: %v", err)
	}
}

func TestRunToolNotFound(t *testing.T) {
	if err := runToolIfAvailable(time.Minute, "definitely-not-a-real-tool-xyz"); err == nil {
		t.Errorf("expected error")
	}
}

func TestRunToolFailure(t *testing.T) {
	if err := runToolIfAvailable(time.Minute, "go", "version", "--definitely-not-a-flag"); err == nil {
		t.Errorf("expected error from failing tool")
	}
}

func TestDriverResolveError(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "dup.brava")
	writeFile(t, src, "type X is Integer\ntype X is Integer\n")
	if err := compile(src, flags{checkOnly: true}); err == nil {
		t.Errorf("expected resolve error")
	}
}

func TestDriverCheckOnlyFromOut(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	out := filepath.Join(dir, "out")
	if err := compile(src, flags{checkOnly: true, out: out}); err != nil {
		t.Fatalf("%v", err)
	}
	if _, err := os.Stat(out); err == nil {
		t.Errorf("unexpected output directory created")
	}
}

func TestDriverLinkWithRuntime(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function main() is\nend main\n")
	out := filepath.Join(dir, "out")
	_ = compile(src, flags{
		out:  out,
		link: true,
		runtime: "runtime.obj",
		optPath: "go",
		llcPath: "go",
		linker:  "go",
		exe:     "prog",
	})
}

type fakeRunner struct {
	calls []string
	// argsByTool records the argument slice of the LAST invocation of
	// each tool, so a test can assert what was passed to lld-link
	// (e.g. the -debug-heap runtime redirect). Additive; existing tests
	// that only read calls are unaffected.
	argsByTool map[string][]string
	succeed    map[string]bool
	// produceOutput, when true, makes a successful invocation touch the
	// file named by the tool's `-o <path>` argument. Cache-hit tests
	// (finding #80 M3a) need the .bc/.obj artefacts to exist on disk
	// so a subsequent compile can see them; the existing-test default
	// of false leaves behaviour unchanged.
	produceOutput bool
}

func (f *fakeRunner) run(tool string, args ...string) error {
	f.calls = append(f.calls, tool)
	if f.argsByTool == nil {
		f.argsByTool = map[string][]string{}
	}
	f.argsByTool[tool] = append([]string(nil), args...)
	if ok, present := f.succeed[tool]; present && ok {
		if f.produceOutput {
			for i := 0; i+1 < len(args); i++ {
				if args[i] == "-o" {
					if err := os.WriteFile(args[i+1], nil, 0o644); err != nil {
						return err
					}
					break
				}
			}
		}
		return nil
	}
	return errString("fake runner: " + tool + " failed")
}

type errString string

func (e errString) Error() string { return string(e) }

func TestDriverFakeRunnerAllSucceed(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, `function main() is
end main
`)
	out := filepath.Join(dir, "out")
	fake := &fakeRunner{succeed: map[string]bool{
		"opt":      true,
		"llc":      true,
		"lld-link": true,
	}}
	rtObj := filepath.Join(dir, "runtime.obj")
	sealBeside(t, rtObj)
	err := compile(src, flags{
		out:  out,
		link: true,
		runtime: rtObj,
		exe:     "prog",
		runner:  fake.run,
		optPath: "opt",
		llcPath: "llc",
		linker:  "lld-link",
	})
	if err != nil {
		t.Fatalf("%v", err)
	}
	// The unit's opt, the link's multitask word module's opt, the linker.
	want := []string{"opt", "opt", "lld-link"}
	if len(fake.calls) != len(want) {
		t.Fatalf("calls = %v, want %v", fake.calls, want)
	}
	for i := range want {
		if fake.calls[i] != want[i] {
			t.Errorf("calls[%d] = %q, want %q", i, fake.calls[i], want[i])
		}
	}
	for _, name := range []string{"tiny.ll", "tiny.bravai"} {
		if _, err := os.Stat(filepath.Join(out, name)); err != nil {
			t.Errorf("missing %s: %v", name, err)
		}
	}
}

func TestDriverFakeRunnerLinkWithoutRuntime(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	out := filepath.Join(dir, "out")
	fake := &fakeRunner{succeed: map[string]bool{
		"opt":      true,
		"llc":      true,
		"lld-link": true,
	}}
	_ = compile(src, flags{
		out:  out,
		link: true,
		runner:  fake.run,
		optPath: "opt",
		llcPath: "llc",
		linker:  "lld-link",
	})
}

func TestDriverOptSucceedsLlcFails(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	out := filepath.Join(dir, "out")
	_ = compile(src, flags{
		out:     out,
		optPath: "go",
		llcPath: "nope-llc",
	})
}

func TestDriverLinkSucceedsEndToEnd(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function main() is\nend main\n")
	out := filepath.Join(dir, "out")
	_ = compile(src, flags{
		out:  out,
		link: true,
		optPath: "go",
		llcPath: "go",
		linker:  "go",
		exe:     "prog",
		runtime: "runtime.obj",
	})
}

func TestDriverOutDirWriteFailure(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	blocker := filepath.Join(dir, "not-a-dir")
	writeFile(t, blocker, "")
	if err := compile(src, flags{out: blocker}); err == nil {
		t.Errorf("expected MkdirAll error")
	}
}

func TestMainFunction(t *testing.T) {
	savedArgs := os.Args
	defer func() { os.Args = savedArgs }()
	os.Args = []string{"bravac"}
	if err := run(os.Args[1:]); err == nil {
		t.Errorf("expected error for empty args")
	}
}

func TestDriverDefaultStdout(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	old := os.Stdout
	r, w, _ := os.Pipe()
	os.Stdout = w
	err := compile(src, flags{})
	w.Close()
	os.Stdout = old
	if err != nil {
		t.Fatalf("default: %v", err)
	}
	out := make([]byte, 4096)
	n, _ := r.Read(out)
	if !strings.Contains(string(out[:n]), "target triple") {
		t.Errorf("missing IR header")
	}
}

func TestDriverParseError(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "bad.brava")
	writeFile(t, src, "function\n")
	if err := compile(src, flags{checkOnly: true}); err == nil {
		t.Errorf("expected error")
	}
}

func TestDriverMissingFile(t *testing.T) {
	if err := compile(filepath.Join(t.TempDir(), "missing.brava"), flags{}); err == nil {
		t.Errorf("expected error for missing file")
	}
}

func TestDriverRunFlags(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	if err := run([]string{"--check-only", src}); err != nil {
		t.Errorf("run: %v", err)
	}
	if err := run([]string{}); err == nil {
		t.Errorf("expected error on no source")
	}
	if err := run([]string{"--bad-flag"}); err == nil {
		t.Errorf("expected error on bad flag")
	}
}

func TestDriverMutableAccumulator(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "acc.brava")
	writeFile(t, src, `type Num is -(2 ** 63) .. 2 ** 63 - 1
function sum_to(n: Integer) return Integer is
    acc: Num = 0
    for i in 0..n
        acc = acc + i
    end for
    return acc
end sum_to
`)
	out := filepath.Join(dir, "out")
	// stopAfterIR: this test inspects the .ll only (the fake-tool +
	// swallowed-failure route closed with finding #413).
	if err := compile(src, flags{
		out:         out,
		stopAfterIR: true,
	}); err != nil {
		t.Fatalf("compile: %v", err)
	}
	ll, err := os.ReadFile(filepath.Join(out, "acc.ll"))
	if err != nil {
		t.Fatalf("read ll: %v", err)
	}
	for _, want := range []string{"alloca i64", "store i64", "load i64", "icmp sle"} {
		if !strings.Contains(string(ll), want) {
			t.Errorf("IR missing %q", want)
		}
	}
}

func writeFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write: %v", err)
	}
}

// 08 stage 6 — end-to-end conformance probe. A user program that
// declares a `Bits.Word64BitCount` local must have triggered the loader
// to bind Bits' public symbols into its package scope. Verifies the
// chain parse → resolve(loader) → compileOne(bits.brava) → bind →
// user type-check succeeds. (The probe was Hardware until the v2.4
// universe migration moved Hardware into the compiler; Hardware is
// gateway-only by R-12-PRELUDE-5, so a plain program cannot import it.
// Bits is a stdlib file with no `use` dependencies.)
func TestStdlibLoadingBindsBitsTypes(t *testing.T) {
	dir := t.TempDir()
	stdlib := filepath.Join("..", "..", "..", "standard_source")
	absStdlib, err := filepath.Abs(stdlib)
	if err != nil {
		t.Fatalf("abs stdlib: %v", err)
	}
	if _, err := os.Stat(filepath.Join(absStdlib, "Bits", "bits.brava")); err != nil {
		t.Fatalf("the standard library has no Bits/bits.brava at %s", absStdlib)
	}
	src := filepath.Join(dir, "probe.brava")
	writeFile(t, src, `use Bits

function main() require none ensure none is
    value_x: Bits.Word64BitCount = 7
    _ = value_x
end main
`)
	ctx := &compileContext{
		stdlibPath: absStdlib,
		flags: flags{
			stdlibPath: absStdlib,
			runner:     func(tool string, args ...string) error { return nil },
			optPath: "noop",
			llcPath: "noop",
		},
		compiledFiles: map[string]*compiledFile{},
		inProgress:    map[string]bool{},
	}
	user, err := compileOne(src, ctx, false)
	if err != nil {
		t.Fatalf("compileOne: %v", err)
	}
	// the Bits package should appear in ctx.compiledFiles, keyed by the
	// absolute path of its directory.
	bitsAbs := filepath.Join(absStdlib, "Bits")
	if _, ok := ctx.compiledFiles[bitsAbs]; !ok {
		t.Errorf("loader did not record the Bits package in compiledFiles")
	}
	if user == nil || user.cr == nil {
		t.Fatalf("user compiledFile missing CheckResult")
	}
}

// 08 stage 4 — when a user program references a stdlib package, the
// link step gathers the stdlib's .obj into the lld-link invocation
// (in addition to runtime.obj). Uses Bits as the probe: a stdlib
// file with no `use` dependencies that a plain program may import.
func TestLinkGathersStdlibObjs(t *testing.T) {
	dir := t.TempDir()
	stdlib := filepath.Join("..", "..", "..", "standard_source")
	absStdlib, err := filepath.Abs(stdlib)
	if err != nil {
		t.Fatalf("abs stdlib: %v", err)
	}
	if _, err := os.Stat(filepath.Join(absStdlib, "Bits", "bits.brava")); err != nil {
		t.Fatalf("the standard library has no Bits/bits.brava at %s", absStdlib)
	}
	src := filepath.Join(dir, "uses_bits.brava")
	writeFile(t, src, `use Bits

function main() require none ensure none is
    value_x: Bits.CarryBit = 1
    _ = value_x
end main
`)
	out := filepath.Join(dir, "out")
	fake := &fakeRunner{succeed: map[string]bool{
		"opt":      true,
		"llc":      true,
		"lld-link": true,
	}}
	err = compile(src, flags{
		out:        out,
		stdlibPath: absStdlib,
		link:       true,
		runtime:    requireRuntime(t),
		exe:        "prog",
		runner:     fake.run,
		optPath:    "opt",
		llcPath:    "llc",
		linker:     "lld-link",
	})
	if err != nil {
		t.Fatalf("compile: %v", err)
	}
	// Verify Bits was compiled (its .ll exists under outDir/stdlib).
	if _, err := os.Stat(filepath.Join(out, "stdlib", "bits.ll")); err != nil {
		t.Errorf("stdlib bits.ll missing: %v", err)
	}
	// Verify the linker was invoked exactly once.
	linkCalls := 0
	for _, c := range fake.calls {
		if c == "lld-link" {
			linkCalls++
		}
	}
	if linkCalls != 1 {
		t.Errorf("link invocations = %d, want 1", linkCalls)
	}
}

// 08 stage 3 — compileOne with isStdlib=true produces a valid
// .ll/.bravai/.obj triplet for a no-`use`-dependency stdlib file.
// `bits.brava` is the chosen probe because it has no `use`
// dependencies (it was `hardware.brava` until Hardware moved into the
// compiler's universe scope).
// `.obj` production depends on opt + llc being on PATH; the test
// asserts only the bravac-produced artefacts (.ll, .bravai) so it
// passes on a CI host without LLVM tools.
func TestStdlibFileCompilesToObj(t *testing.T) {
	dir := t.TempDir()
	stdlib := filepath.Join("..", "..", "..", "standard_source")
	absStdlib, err := filepath.Abs(stdlib)
	if err != nil {
		t.Fatalf("abs stdlib: %v", err)
	}
	srcPath := filepath.Join(absStdlib, "Bits", "bits.brava")
	if _, err := os.Stat(srcPath); err != nil {
		t.Fatalf("the standard library has no Bits/bits.brava at %s: %v", srcPath, err)
	}
	out := filepath.Join(dir, "out")
	ctx := &compileContext{
		stdlibPath:    absStdlib,
		flags:         flags{out: out, stdlibPath: absStdlib, runner: func(tool string, args ...string) error { return nil }},
		compiledFiles: map[string]*compiledFile{},
		inProgress:    map[string]bool{},
	}
	ctx.flags.optPath = "noop-opt"
	ctx.flags.llcPath = "noop-llc"
	cf, err := compileOne(srcPath, ctx, true)
	if err != nil {
		t.Fatalf("compileOne: %v", err)
	}
	if cf == nil || cf.stem != "bits" {
		t.Fatalf("stem = %q, want bits", cf.stem)
	}
	for _, name := range []string{"bits.ll", "bits.bravai"} {
		p := filepath.Join(out, "stdlib", name)
		if _, err := os.Stat(p); err != nil {
			t.Errorf("missing %s: %v", p, err)
		}
	}
	// User artefacts stay at outDir root; stdlib artefacts go to
	// outDir/stdlib/. Cross-check by ensuring nothing leaked.
	if _, err := os.Stat(filepath.Join(out, "bits.ll")); err == nil {
		t.Errorf("stdlib .ll leaked into outDir root")
	}
}

// 08 stage 1 — `--stdlib` defaults to `standard_source/` located next
// to bravac.exe. The default resolution uses argv[0] so a bravac
// invoked from any working directory finds the same stdlib.
func TestStdlibFlagDefaultRelativeToBravac(t *testing.T) {
	dir := t.TempDir()
	fakeBravac := filepath.Join(dir, "bin", "bravac.exe")
	got := defaultStdlibPath(fakeBravac)
	want := filepath.Join(dir, "bin", "standard_source")
	if got != want {
		t.Fatalf("default stdlib path = %q, want %q", got, want)
	}
	// Relative argv0 — the helper must absolutise so the result is
	// usable from any working directory.
	rel := defaultStdlibPath("bravac.exe")
	if !filepath.IsAbs(rel) {
		t.Fatalf("default stdlib path %q is not absolute", rel)
	}
}

// BRIEF 2026-10 stage 4 — `bravac <dir>` enumerates *.brava files in
// the directory, parses each, merges them into a single package via
// parse.MergePackage, and emits artefacts named after the directory
// leaf.
func TestDriverDirectoryMode(t *testing.T) {
	dir := t.TempDir()
	pkgDir := filepath.Join(dir, "Demo")
	if err := os.Mkdir(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(pkgDir, "a.brava"), `package Demo is
public
    function alpha() return Integer is
        return 1
    end alpha
end Demo
`)
	writeFile(t, filepath.Join(pkgDir, "b.brava"), `package Demo is
public
    function beta() return Integer is
        return 2
    end beta
end Demo
`)
	out := filepath.Join(dir, "out")
	// stopAfterIR: this test inspects the merged .ll only (the
	// fake-tool + swallowed-failure route closed with finding #413).
	if err := compile(pkgDir, flags{
		out:         out,
		stopAfterIR: true,
	}); err != nil {
		t.Fatalf("compile dir: %v", err)
	}
	ll, err := os.ReadFile(filepath.Join(out, "Demo.ll"))
	if err != nil {
		t.Fatalf("read Demo.ll: %v", err)
	}
	if !strings.Contains(string(ll), "alpha") || !strings.Contains(string(ll), "beta") {
		t.Errorf("merged IR missing one of the sibling functions:\n%s", ll)
	}
}

// BRIEF 2026-10 stage 4 — sibling files declaring different package
// names produce E_PACKAGE_NAME_MISMATCH.
func TestDriverDirectoryNameMismatch(t *testing.T) {
	dir := t.TempDir()
	pkgDir := filepath.Join(dir, "Demo")
	if err := os.Mkdir(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(pkgDir, "a.brava"), "package Demo is\npublic\nend Demo\n")
	writeFile(t, filepath.Join(pkgDir, "b.brava"), "package Other is\npublic\nend Other\n")
	err := compile(pkgDir, flags{checkOnly: true})
	if err == nil || !strings.Contains(err.Error(), "E_PACKAGE_NAME_MISMATCH") {
		t.Fatalf("expected E_PACKAGE_NAME_MISMATCH, got %v", err)
	}
}

// BRIEF 2026-10 stage 4 — package name does not equal directory leaf.
func TestDriverDirectoryDirectoryMismatch(t *testing.T) {
	dir := t.TempDir()
	pkgDir := filepath.Join(dir, "Demo")
	if err := os.Mkdir(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(pkgDir, "a.brava"), "package Other is\npublic\nend Other\n")
	err := compile(pkgDir, flags{checkOnly: true})
	if err == nil || !strings.Contains(err.Error(), "E_PACKAGE_DIRECTORY_MISMATCH") {
		t.Fatalf("expected E_PACKAGE_DIRECTORY_MISMATCH, got %v", err)
	}
}

// R-12-DISK-8: the standard library's root holds package directories
// only; a package file directly in it is E_PACKAGE_DIRECTORY_MISMATCH
// (finding #488 retired the flat single-file stdlib layout).
func TestLoaderStdlibRootRejectsFlatFile(t *testing.T) {
	dir := t.TempDir()
	stdlib := filepath.Join(dir, "stdlib")
	if err := os.MkdirAll(filepath.Join(stdlib, "Demo"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(stdlib, "demo.brava"), "package Demo is\npublic\nend Demo\n")
	writeFile(t, filepath.Join(stdlib, "Demo", "x.brava"), "package Demo is\npublic\nend Demo\n")
	ctx := &compileContext{
		stdlibPath:    stdlib,
		flags:         flags{},
		compiledFiles: map[string]*compiledFile{},
		inProgress:    map[string]bool{},
	}
	l := &driverLoader{ctx: ctx}
	_, err := l.LoadPackage([]string{"Demo"})
	le, ok := err.(*check.LoadError)
	if !ok || le.Code != "E_PACKAGE_DIRECTORY_MISMATCH" {
		t.Fatalf("expected E_PACKAGE_DIRECTORY_MISMATCH, got %T %v", err, err)
	}
}

// BRIEF 2026-10 stage 5 — `use Demo` resolves to a directory-form
// package when Demo/ exists and demo.brava does not. The loader
// returns the package's file-level public symbols; the package
// itself is bound as a Public symbol so the importer can resolve
// `Demo.alpha`.
func TestLoaderResolvesDirectoryPackage(t *testing.T) {
	dir := t.TempDir()
	stdlib := filepath.Join(dir, "stdlib")
	// R-12-HIER-4 / R-12-DISK-6: the directory is spelt exactly as the
	// package identifier.
	pkgDir := filepath.Join(stdlib, "Demo")
	if err := os.MkdirAll(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(pkgDir, "a.brava"), `package Demo is
public
    function alpha() return Integer is
        return 1
    end alpha
end Demo
`)
	ctx := &compileContext{
		stdlibPath:    stdlib,
		flags:         flags{out: filepath.Join(dir, "out"), runner: func(tool string, args ...string) error { return nil }},
		compiledFiles: map[string]*compiledFile{},
		inProgress:    map[string]bool{},
	}
	ctx.flags.optPath = "noop-opt"
	ctx.flags.llcPath = "noop-llc"
	l := &driverLoader{ctx: ctx}
	syms, err := l.LoadPackage([]string{"Demo"})
	if err != nil {
		t.Fatalf("LoadPackage: %v", err)
	}
	// Post brief-17 stage 4: extractPublicSymbols returns the
	// package's members (so qualified-access visibility checks have
	// something to look up), not the package-name symbol. `alpha`
	// is Demo's only public member.
	if _, ok := syms["alpha"]; !ok {
		t.Errorf("expected member symbol alpha bound by loader, got %v", syms)
	}
}

// TestDriverStdlibLowering_EmitsExternForMathSqrt verifies brief 45
// stage 3's driver wiring: the user program's lowered IR contains the
// `declare double @brava_Math_sqrt(double)` line plus a real call to
// it. Pre-brief 45, the call site collapsed to `vZero` and the
// surrounding f-string formatter emitted an `int_to_string(i64 0)`
// shape — see runs/dev-llvm/brief45_failures.md.
//
// The opt/llc/lld-link stages are stubbed via fakeRunner so the test
// passes on a CI host without LLVM tools; the assertion is the user
// .ll file's content alone.
func TestDriverStdlibLowering_EmitsExternForMathSqrt(t *testing.T) {
	dir := t.TempDir()
	stdlib := filepath.Join("..", "..", "..", "standard_source")
	absStdlib, err := filepath.Abs(stdlib)
	if err != nil {
		t.Fatalf("abs stdlib: %v", err)
	}
	if _, err := os.Stat(filepath.Join(absStdlib, "Math", "math.brava")); err != nil {
		t.Fatalf("the standard library has no Math/math.brava at %s", absStdlib)
	}
	src := filepath.Join(dir, "math_sqrt.brava")
	writeFile(t, src, `use Math

type Measure is digits 15 -1.0e300..1.0e300

function main() require none ensure none is
    value_h: Measure = Math.sqrt(9.0)
    _ = value_h
end main
`)
	out := filepath.Join(dir, "out")
	fake := &fakeRunner{succeed: map[string]bool{
		"opt":      true,
		"llc":      true,
		"lld-link": true,
	}}
	err = compile(src, flags{
		out:        out,
		stdlibPath: absStdlib,
		runner:     fake.run,
		optPath:    "opt",
		llcPath:    "llc",
	})
	if err != nil {
		t.Fatalf("compile: %v", err)
	}
	ll, err := os.ReadFile(filepath.Join(out, "math_sqrt.ll"))
	if err != nil {
		t.Fatalf("read user .ll: %v", err)
	}
	body := string(ll)
	// the status slot is the first parameter of every function that can fail
	if !regexp.MustCompile(`declare double @brava_Math_sqrt\(ptr .*, double\)`).MatchString(body) {
		t.Errorf("user IR missing extern declare for Math.sqrt:\n%s", body)
	}
	if !regexp.MustCompile(`call double @brava_Math_sqrt\(ptr %\S+, double `).MatchString(body) {
		t.Errorf("user IR missing direct call to Math.sqrt:\n%s", body)
	}
}

// TestDriverStdlibLowering_LinkProducesExe is the run-time bookend to
// the IR-only test: with real opt/llc/lld-link + runtime.obj, the
// produced exe links and runs. The output assertion uses the bare
// real_to_string conversion (no format specifier) which the runtime
// prints as a fixed-point representation — verified by string match
// rather than exact-byte compare to remain robust to minor runtime
// formatting changes.
//
// Skipped on hosts without the LLVM toolchain or the runtime.obj.
func TestDriverStdlibLowering_LinkProducesExe(t *testing.T) {
	requireLLVM(t)
	root, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatalf("abs root: %v", err)
	}
	absStdlib := filepath.Join(root, "standard_source")
	if _, err := os.Stat(filepath.Join(absStdlib, "Math", "math.brava")); err != nil {
		t.Fatalf("the standard library has no Math/math.brava at %s", absStdlib)
	}
	rtObj := requireRuntime(t)
	dir := t.TempDir()
	src := filepath.Join(dir, "math_sqrt_run.brava")
	// real_to_string is a runtime stub (TODO at convert.brava:71) that
	// returns the empty string; assert the linkage worked by branching
	// on the returned Real64 value instead. Pre-brief 45 Math.sqrt
	// constant-folded to 0; post-fix it returns 3.0.
	writeFile(t, src, `use Io
use Math

type Measure is digits 15 -1.0e300..1.0e300

function main() require none ensure none is
    value_h: Measure = Math.sqrt(9.0)
    if value_h > 2.5
        Io.print_line("ok")
    end if
end main
`)
	out := filepath.Join(dir, "out")
	err = compile(src, flags{
		out:        out,
		stdlibPath: absStdlib,
		link:       true,
		runtime:  rtObj,
		exe:      "math_sqrt_run",
		linker:   lldPath,
		optPath:  optPath,
		llcPath:  llcPath,
		optLevel: "2",
	})
	if err != nil {
		llPath := filepath.Join(out, "math_sqrt_run.ll")
		ll, _ := os.ReadFile(llPath)
		t.Fatalf("compile failed: %v\n--- IR ---\n%s", err, string(ll))
	}
	exePath := filepath.Join(out, "math_sqrt_run.exe")
	if _, err := os.Stat(exePath); err != nil {
		t.Fatalf("exe not produced: %v", err)
	}
	cmd := exec.Command(exePath)
	output, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("exe run failed: %v\nstdout: %s", err, string(output))
	}
	got := strings.TrimSpace(string(output))
	if got != "ok" {
		t.Errorf("Math.sqrt(9.0) > 2.5 branch did not fire, exe output = %q (want \"ok\" — sqrt returning 0 means linkage failed)", got)
	}
}

// TestLinkKeepsTLSAndTable: the whole-program link keeps what no code
// refers to (docs/spec/design/llvm_facts_design.md 6.2). Measured: with the TLS names left
// out the image links and runs with an empty TLS directory, so the test
// reads the image itself: a TLS directory with raw data, an index and a
// callback array, and a function table holding at least every entry the
// link names for the functions it reaches.
func TestLinkKeepsTLSAndTable(t *testing.T) {
	readobj := filepath.Join(filepath.Dir(lldPath), "llvm-readobj.exe")
	objdump := filepath.Join(filepath.Dir(lldPath), "llvm-objdump.exe")
	requireLLVM(t, optPath, lldPath, readobj, objdump)
	root, err := filepath.Abs(filepath.Join("..", "..", ".."))
	if err != nil {
		t.Fatalf("abs root: %v", err)
	}
	absStdlib := filepath.Join(root, "standard_source")
	rtObj := requireRuntime(t)
	dir := t.TempDir()
	src := filepath.Join(dir, "keep.brava")
	writeFile(t, src, `use Io

function main() require none ensure none is
    Io.print_line("kept")
end main
`)
	out := filepath.Join(dir, "out")
	if err := compile(src, flags{out: out, stdlibPath: absStdlib, link: true, runtime: rtObj,
		exe: "keep", linker: lldPath, optPath: optPath, llcPath: llcPath, optLevel: "2"}); err != nil {
		t.Fatalf("compile: %v", err)
	}
	exe := filepath.Join(out, "keep.exe")
	if got, err := exec.Command(exe).CombinedOutput(); err != nil || strings.TrimSpace(string(got)) != "kept" {
		t.Fatalf("run: %v, output %q", err, got)
	}
	tls, err := exec.Command(readobj, "--coff-tls-directory", exe).CombinedOutput()
	if err != nil {
		t.Fatalf("llvm-readobj: %v\n%s", err, tls)
	}
	field := func(name string) uint64 {
		m := regexp.MustCompile(name + `: 0x([0-9A-Fa-f]+)`).FindSubmatch(tls)
		if m == nil {
			t.Fatalf("no %s in the TLS directory:\n%s", name, tls)
		}
		v, _ := strconv.ParseUint(string(m[1]), 16, 64)
		return v
	}
	if start, end := field("StartAddressOfRawData"), field("EndAddressOfRawData"); start == 0 || end <= start {
		t.Errorf("TLS raw data [%#x, %#x) is empty", start, end)
	}
	if field("AddressOfIndex") == 0 || field("AddressOfCallBacks") == 0 {
		t.Errorf("TLS directory without an index or a callback array:\n%s", tls)
	}
	hdrs, err := exec.Command(objdump, "-h", exe).CombinedOutput()
	if err != nil {
		t.Fatalf("llvm-objdump: %v\n%s", err, hdrs)
	}
	m := regexp.MustCompile(`(?m)\.bravaft\s+([0-9a-f]+)`).FindSubmatch(hdrs)
	if m == nil {
		t.Fatalf("the image has no .bravaft section:\n%s", hdrs)
	}
	size, _ := strconv.ParseUint(string(m[1]), 16, 64)
	// the entries the link names (reach.go): those of the functions the
	// report reaches, each of 16 bytes
	rsp, err := os.ReadFile(exe + ".ft.rsp")
	if err != nil {
		t.Fatalf("no entry list beside the image: %v", err)
	}
	entries := len(strings.Fields(string(rsp)))
	if entries == 0 || size < uint64(16*entries) {
		t.Errorf(".bravaft holds %d bytes, less than the %d entries the link names, of 16", size, entries)
	}
}

// TestDriverBravaiDepsSidecar verifies finding #80 milestone M2: every
// .bravai-emitting compile pairs a `<stem>.bravai.deps` sidecar with
// the .bravai, the sidecar records a non-empty source_hash, and the
// user package's .bravai depends block lists every `use` target
// alongside a non-empty SHA-256 of that dep's .bravai. The Math stdlib
// stub is sufficient — the test only inspects metadata, no runtime
// behaviour.
func TestDriverBravaiDepsSidecar(t *testing.T) {
	stdlibSrc := filepath.Join("..", "..", "..", "standard_source")
	absStdlib, err := filepath.Abs(stdlibSrc)
	if err != nil {
		t.Fatalf("abs stdlib: %v", err)
	}
	if _, err := os.Stat(filepath.Join(absStdlib, "Math", "math.brava")); err != nil {
		t.Fatalf("the standard library has no Math/math.brava at %s", absStdlib)
	}
	dir := t.TempDir()
	src := filepath.Join(dir, "uses_math.brava")
	writeFile(t, src, `use Math

type Measure is digits 15 -1.0e300..1.0e300

function main() require none ensure none is
    value_h: Measure = Math.sqrt(9.0)
    _ = value_h
end main
`)
	out := filepath.Join(dir, "out")
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}}
	if err := compile(src, flags{
		out:        out,
		stdlibPath: absStdlib,
		runner:     fake.run,
		optPath:    "opt",
		llcPath:    "llc",
	}); err != nil {
		t.Fatalf("compile: %v", err)
	}

	userBravai := filepath.Join(out, "uses_math.bravai")
	body, err := os.ReadFile(userBravai)
	if err != nil {
		t.Fatalf("read user bravai: %v", err)
	}
	if !strings.Contains(string(body), "    Math = sha256:") {
		t.Errorf("user .bravai missing Math dep entry:\n%s", body)
	}
	// The dep hash must be a 64-hex SHA-256, not an empty placeholder.
	foundMathHash := false
	for _, line := range strings.Split(string(body), "\n") {
		trim := strings.TrimSpace(line)
		if strings.HasPrefix(trim, "Math = sha256:") {
			rhs := strings.TrimPrefix(trim, "Math = sha256:")
			if len(rhs) != 64 {
				t.Errorf("Math dep hash is %d chars, want 64-hex SHA-256: %q", len(rhs), rhs)
			} else {
				foundMathHash = true
			}
		}
	}
	if !foundMathHash {
		t.Errorf("did not find Math sha256 line in:\n%s", body)
	}

	sidecarPath := userBravai + ".deps"
	scBytes, err := os.ReadFile(sidecarPath)
	if err != nil {
		t.Fatalf("read user sidecar: %v", err)
	}
	scText := string(scBytes)
	for _, want := range []string{
		"sidecar 1\n",
		"source_hash sha256:",
		"depends\n",
		"    Math = sha256:",
	} {
		if !strings.Contains(scText, want) {
			t.Errorf("sidecar missing %q:\n%s", want, scText)
		}
	}
	// The stdlib Math package also gets a sidecar + .bravai pair.
	mathSidecar := filepath.Join(out, "stdlib", "math.bravai.deps")
	if _, err := os.Stat(mathSidecar); err != nil {
		t.Errorf("stdlib Math sidecar missing at %s: %v", mathSidecar, err)
	}
}

// compileNoDeps invokes compile() on srcPath against outDir with a
// fakeRunner that produces .bc/.obj outputs on every successful opt
// and llc call. Used by the finding #80 M3a tests to drive identical
// compiles back to back so the cache logic can fire on the second
// invocation. Returns the recorded tool-call sequence.
func compileNoDeps(t *testing.T, srcPath, outDir string) []string {
	t.Helper()
	fake := &fakeRunner{
		succeed:       map[string]bool{"opt": true, "llc": true},
		produceOutput: true,
	}
	if err := compile(srcPath, flags{
		out:     outDir,
		runner:  fake.run,
		optPath: "opt",
		llcPath: "llc",
	}); err != nil {
		t.Fatalf("compile: %v", err)
	}
	return fake.calls
}

// TestDriverM3aCacheHitSkipsOptLlc — finding #80 M3a. The second
// compile of an unchanged single-file package reuses the cached
// .obj/.bc and never invokes opt or llc. Resolve / check / lower
// still run unconditionally, so the .bravai and .ll on disk reflect
// the live sources rather than whatever the prior cache wrote.
func TestDriverM3aCacheHitSkipsOptLlc(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	out := filepath.Join(dir, "out")

	first := compileNoDeps(t, src, out)
	if len(first) != 1 || first[0] != "opt" {
		t.Fatalf("first compile calls = %v, want [opt]", first)
	}
	stem := "tiny"
	for _, name := range []string{stem + ".bc", stem + ".bravai.deps"} {
		if _, err := os.Stat(filepath.Join(out, name)); err != nil {
			t.Fatalf("first compile did not produce %s: %v", name, err)
		}
	}

	second := compileNoDeps(t, src, out)
	if len(second) != 0 {
		t.Errorf("second compile calls = %v, want [] (cache hit should skip opt+llc)", second)
	}
	// .ll must still have been refreshed by the second compile — the
	// invariant is "resolve/check/lower run, opt/llc skipped".
	if _, err := os.Stat(filepath.Join(out, stem+".ll")); err != nil {
		t.Errorf("second compile did not produce %s: %v", stem+".ll", err)
	}
}

func TestDriverObjectCacheUsesParsedSnapshot(t *testing.T) {
	src := filepath.Join(t.TempDir(), "tiny.brava")
	before := "function func_f() is\nend func_f\n"
	after := "function func_g() is\nend func_g\n"
	writeFile(t, src, before)
	parsed, _ := parse.Parse([]byte(before), src)
	unit := &parse.Package{Files: []*parse.File{parsed}}
	first := computeSourceSetHash(unit)
	writeFile(t, src, after)
	if got := computeSourceSetHash(unit); got != first {
		t.Fatal("a save changed the cache key for already-parsed source")
	}
	reparsed, _ := parse.Parse([]byte(after), src)
	unit.Files[0] = reparsed
	if computeSourceSetHash(unit) == first {
		t.Fatal("the new source reused the previous snapshot's key")
	}
}

func TestDriverObjectCacheSeparatesDebugHeap(t *testing.T) {
	unit := &parse.Package{}
	debug := objectSourceHash("same-source", &compileContext{flags: flags{debugMode: true, debugInfo: true}}, unit)
	guarded := objectSourceHash("same-source", &compileContext{flags: flags{debugMode: true, debugInfo: true, debugHeap: true}}, unit)
	if debug == guarded {
		t.Fatal("guarded lowering reused an ordinary debug cache key")
	}
}

// TestDriverM3aCacheLinkModeAware — finding #223. The user-program .obj
// cache must distinguish a --link build from a compile-only build of the
// same source. Only the link path appends the @brava_floor_deliver
// floor-sink fragment to the program IR, so reusing a compile-only .obj for
// a link build leaves the linker with no definition of that symbol
// (undefined brava_floor_deliver, referenced from runtime.obj
// brava_rt_panic_walk). A mode switch must therefore force opt/llc to
// re-run and rebuild the .obj, while a same-mode rebuild with no source
// change still skips opt/llc so the finding #80 M3a reuse is preserved.
func TestDriverM3aCacheLinkModeAware(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function main() is\n    assert TRUE\nend main\n")
	out := filepath.Join(dir, "out")

	compileMode := func(link bool) []string {
		fake := &fakeRunner{
			succeed:       map[string]bool{"opt": true, "llc": true, "lld-link": true},
			produceOutput: true,
		}
		f := flags{
			out:     out,
			runner:  fake.run,
			optPath: "opt",
			llcPath: "llc",
		}
		if link {
			f.link = true
			f.linker = "lld-link"
			f.runtime = filepath.Join(dir, "runtime.obj")
			sealBeside(t, f.runtime)
		}
		if err := compile(src, f); err != nil {
			t.Fatalf("compile(link=%v): %v", link, err)
		}
		return fake.calls
	}

	// 1. compile-only build → fragment-less .obj, base source-set hash.
	first := compileMode(false)
	if callCount(first, "opt") != 1 || callCount(first, "llc") != 0 {
		t.Fatalf("compile-only calls = %v, want one opt", first)
	}

	// 2. --link on the same source → the cache must MISS on the mode switch,
	// re-running opt/llc so the rebuilt .obj carries the floor fragment.
	second := compileMode(true)
	// A link also compiles the multitask word module (defineMultitask), one
	// further opt that no cache skips.
	if callCount(second, "opt") != 2 || callCount(second, "llc") != 0 {
		t.Errorf("link build after compile-only calls = %v, want the unit's opt to re-run "+
			"(mode switch must rebuild the .obj with the floor fragment)", second)
	}

	// 3. --link again, unchanged source and mode → cache HIT: opt/llc are
	// skipped (M3a same-mode reuse preserved; only the linker re-runs).
	third := compileMode(true)
	if callCount(third, "opt") != 1 || callCount(third, "llc") != 0 {
		t.Errorf("same-mode link rebuild calls = %v, want only the multitask module's opt (cache hit must be preserved)", third)
	}

	// 4. switching back to compile-only must also MISS (rebuild without the
	// fragment) — the cache key is symmetric in the link mode.
	fourth := compileMode(false)
	if callCount(fourth, "opt") != 1 || callCount(fourth, "llc") != 0 {
		t.Errorf("compile-only after link calls = %v, want opt to re-run (mode switch back)", fourth)
	}
}

// TestDriverM3aCacheMissOnSourceChange — modifying the source between
// compiles flips the source-set hash, forcing a recompile.
func TestDriverM3aCacheMissOnSourceChange(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	out := filepath.Join(dir, "out")

	first := compileNoDeps(t, src, out)
	if len(first) != 1 {
		t.Fatalf("first compile calls = %v, want [opt]", first)
	}
	writeFile(t, src, "function func_f() is\nend func_f\nfunction func_g() is\nend func_g\n")
	second := compileNoDeps(t, src, out)
	if len(second) != 1 || second[0] != "opt" {
		t.Errorf("second compile calls = %v, want [opt] (source changed)", second)
	}
}

// TestDriverM3aCacheMissOnDepHashDrift — the user's source is
// unchanged but its recorded dep hash in the .bravai.deps sidecar is
// rewritten to a non-matching value. The cache must miss on the next
// compile so opt+llc run again.
func TestDriverM3aCacheMissOnDepHashDrift(t *testing.T) {
	stdlibSrc := filepath.Join("..", "..", "..", "standard_source")
	absStdlib, err := filepath.Abs(stdlibSrc)
	if err != nil {
		t.Fatalf("abs stdlib: %v", err)
	}
	if _, err := os.Stat(filepath.Join(absStdlib, "Math", "math.brava")); err != nil {
		t.Fatalf("the standard library has no Math/math.brava at %s", absStdlib)
	}
	dir := t.TempDir()
	src := filepath.Join(dir, "uses_math.brava")
	writeFile(t, src, `use Math

type Measure is digits 15 -1.0e300..1.0e300

function main() require none ensure none is
    value_h: Measure = Math.sqrt(9.0)
    _ = value_h
end main
`)
	out := filepath.Join(dir, "out")

	runOnce := func() []string {
		fake := &fakeRunner{
			succeed:       map[string]bool{"opt": true, "llc": true},
			produceOutput: true,
		}
		if err := compile(src, flags{
			out:        out,
			stdlibPath: absStdlib,
			runner:     fake.run,
			optPath:    "opt",
			llcPath:    "llc",
		}); err != nil {
			t.Fatalf("compile: %v", err)
		}
		return fake.calls
	}

	first := runOnce()
	// First run compiles every reachable package — the user, Math,
	// and Math's own deps (Bits at present). Each compile pairs opt
	// with llc, so the call list is non-empty and balanced. We do
	// not assert an exact length to stay robust against unrelated
	// stdlib reshuffles.
	if len(first) == 0 {
		t.Fatalf("first compile invoked nothing; want at least one opt")
	}
	if got := callCount(first, "opt"); got == 0 || got != len(first) {
		t.Fatalf("first compile calls = %v, want one opt per unit and nothing else", first)
	}

	// Sanity: second run with no changes hits the cache for every
	// package.
	second := runOnce()
	if len(second) != 0 {
		t.Fatalf("second compile calls = %v, want [] (cache hit)", second)
	}

	// Mutate the user's sidecar so its recorded Math dep hash no
	// longer matches Math's actual .bravai hash.
	userSidecar := filepath.Join(out, "uses_math.bravai.deps")
	body, err := os.ReadFile(userSidecar)
	if err != nil {
		t.Fatalf("read user sidecar: %v", err)
	}
	mutated := strings.Replace(
		string(body),
		"Math = sha256:",
		"Math = sha256:0000000000000000000000000000000000000000000000000000000000000000",
		1,
	)
	// The substitution above just prepended zeros; trim back to 64 hex
	// chars after the prefix so the sidecar parses.
	mutated = sanitiseMathHash(mutated)
	if err := os.WriteFile(userSidecar, []byte(mutated), 0o644); err != nil {
		t.Fatalf("write mutated sidecar: %v", err)
	}

	third := runOnce()
	// User package: cache miss → opt. Math and its deps still cached →
	// no further calls. The user's drift produces exactly one opt.
	if len(third) != 1 || third[0] != "opt" {
		t.Errorf("third compile calls = %v, want [opt] (user dep hash drift, Math still cached)", third)
	}
}

// callCount returns how often tool appears in calls.
func callCount(calls []string, tool string) int {
	n := 0
	for _, c := range calls {
		if c == tool {
			n++
		}
	}
	return n
}

// sanitiseMathHash truncates the synthetic 0…0-prefixed Math hash
// inserted by TestDriverM3aCacheMissOnDepHashDrift so the sidecar
// parses as a well-formed 64-hex SHA-256 entry. The forged hash is
// guaranteed not to match Math's real .bravai hash.
func sanitiseMathHash(text string) string {
	lines := strings.Split(text, "\n")
	for i, line := range lines {
		trim := strings.TrimSpace(line)
		if !strings.HasPrefix(trim, "Math = sha256:") {
			continue
		}
		indent := line[:len(line)-len(trim)]
		rhs := strings.TrimPrefix(trim, "Math = sha256:")
		// Keep the first 64 chars; pad with zeros if shorter.
		if len(rhs) > 64 {
			rhs = rhs[:64]
		}
		for len(rhs) < 64 {
			rhs += "0"
		}
		lines[i] = indent + "Math = sha256:" + rhs
	}
	return strings.Join(lines, "\n")
}

// TestDriverM3aCacheMissOnMissingBitcode — even when source and dep
// hashes match, a missing .bc forces a recompile so the link has an input.
func TestDriverM3aCacheMissOnMissingBitcode(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function func_f() is\nend func_f\n")
	out := filepath.Join(dir, "out")

	first := compileNoDeps(t, src, out)
	if len(first) != 1 {
		t.Fatalf("first compile calls = %v, want [opt]", first)
	}
	if err := os.Remove(filepath.Join(out, "tiny.bc")); err != nil {
		t.Fatalf("remove bc: %v", err)
	}

	second := compileNoDeps(t, src, out)
	if len(second) != 1 || second[0] != "opt" {
		t.Errorf("second compile calls = %v, want [opt] (.bc missing)", second)
	}
}

// TestDriverM3bCacheHitSkipsResolveCheckLower — finding #80 M3b. A stdlib
// package whose public surface is bodied-functions-only (no types, groups,
// classes, contracts, constants, or intrinsics) and whose cache is valid is
// read from its .bravai (interfaceUnit) on the second compile,
// skipping resolve / check / lower. The observable is the lowered IR: the
// full pipeline rewrites <stem>.ll on every compile, whereas the M3b skip
// returns before emitting it — so a .ll deleted after the first compile
// stays absent after the second, while the importer still resolves and
// links against the symbols the interface supplies (a non-error compile).
func TestDriverM3bCacheHitSkipsResolveCheckLower(t *testing.T) {
	dir := t.TempDir()
	root := filepath.Join(dir, "stdlib_src")
	if err := os.MkdirAll(filepath.Join(root, "Toolbox"), 0o755); err != nil {
		t.Fatal(err)
	}
	// Bodied-functions-only package: passes the surface gate and the
	// linkage gate, and its signature types (Boolean) resolve in the
	// interface's Brava text against the universe builtins.
	writeFile(t, filepath.Join(root, "Toolbox", "toolbox.brava"), `package Toolbox is

public

    function flip(b: Boolean) return Boolean require none ensure none is
        result_b: Boolean = not b
        return result_b
    end flip

end Toolbox
`)
	src := filepath.Join(dir, "uses_toolbox.brava")
	writeFile(t, src, `use Toolbox

function main() require none ensure none is
    value_r: Boolean = flip(TRUE)
    _ = value_r
end main
`)
	out := filepath.Join(dir, "out")

	runOnce := func() {
		fake := &fakeRunner{
			succeed:       map[string]bool{"opt": true, "llc": true},
			produceOutput: true,
		}
		if err := compile(src, flags{
			out:        out,
			stdlibPath: root,
			runner:     fake.run,
			optPath:    "opt",
			llcPath:    "llc",
		}); err != nil {
			t.Fatalf("compile: %v", err)
		}
	}

	runOnce()
	toolboxLL := filepath.Join(out, "stdlib", "toolbox.ll")
	if _, err := os.Stat(toolboxLL); err != nil {
		t.Fatalf("first compile did not emit toolbox.ll: %v", err)
	}
	// Removing the lowered IR isolates the M3b signal: only a full
	// resolve/check/lower recreates it; the cache-hit skip never writes it.
	// needsRecompile keys on .obj/.bc/sidecar, not .ll, so the cache stays
	// valid.
	if err := os.Remove(toolboxLL); err != nil {
		t.Fatalf("remove toolbox.ll: %v", err)
	}

	runOnce()
	if _, err := os.Stat(toolboxLL); !os.IsNotExist(err) {
		t.Errorf("toolbox.ll was recreated on the second compile; M3b did not skip resolve/check/lower (stat err = %v)", err)
	}
}

// writeM5Sidecar writes a <userBravai>.deps sidecar recording one
// dependency with the given hash — the input the finding #80 M5 link-time
// verification tests vary between a matching and a drifted value.
func writeM5Sidecar(t *testing.T, userBravai, pkgName, depName, depHash string) {
	t.Helper()
	sf, err := os.Create(userBravai + ".deps")
	if err != nil {
		t.Fatalf("create sidecar: %v", err)
	}
	if err := pkgiface.WriteSidecar(sf, &pkgiface.Sidecar{
		Package:    pkgName,
		SourceHash: strings.Repeat("a", 64),
		Depends:    []pkgiface.Dep{{Name: depName, Sha256: depHash}},
	}); err != nil {
		sf.Close()
		t.Fatalf("write sidecar: %v", err)
	}
	sf.Close()
}

// m5LinkSetup builds an out directory with a stdlib dependency (.bravai +
// .obj) and a user program (.bravai + .obj), plus a compileContext whose
// link set is those two. It returns the user .bravai path (whose sidecar
// the caller writes), the dependency's true current .bravai hash, the
// context, a fakeRunner recording linker calls, and the user's
// compiledFile.
func m5LinkSetup(t *testing.T) (userBravai, depHash string, ctx *compileContext, fake *fakeRunner, userCf *compiledFile) {
	t.Helper()
	dir := t.TempDir()
	out := filepath.Join(dir, "out")
	stdlibOut := filepath.Join(out, "stdlib")
	if err := os.MkdirAll(stdlibOut, 0o755); err != nil {
		t.Fatal(err)
	}
	depBravai := filepath.Join(stdlibOut, "dep.bravai")
	writeFile(t, depBravai, "bravai 1\npackage Dep\n")
	depBC := filepath.Join(stdlibOut, "dep.bc")
	writeFile(t, depBC, "")
	sealBeside(t, depBC)
	dh, err := pkgiface.HashBravaiFile(depBravai)
	if err != nil {
		t.Fatalf("hash dep: %v", err)
	}
	// the dependency's own record, with nothing it depends on (the check
	// fails closed: a unit without a record is refused)
	sf, err := os.Create(depBravai + ".deps")
	if err != nil {
		t.Fatal(err)
	}
	if err := pkgiface.WriteSidecar(sf, &pkgiface.Sidecar{Package: "Dep", SourceHash: strings.Repeat("b", 64)}); err != nil {
		t.Fatal(err)
	}
	sf.Close()
	depCf := &compiledFile{stem: "dep", bravaiPath: depBravai, bcPath: depBC, isStdlib: true}

	userBravai = filepath.Join(out, "user.bravai")
	writeFile(t, userBravai, "bravai 1\npackage User\n")
	userBC := filepath.Join(out, "user.bc")
	writeFile(t, userBC, "")
	sealBeside(t, userBC)
	userCf = &compiledFile{stem: "user", bravaiPath: userBravai, bcPath: userBC}

	fake = &fakeRunner{succeed: map[string]bool{"opt": true, "lld-link": true}}
	ctx = &compileContext{
		compiledFiles: map[string]*compiledFile{"dep": depCf, "user": userCf},
		flags: flags{
			out:     out,
			link:    true,
			runner:  fake.run,
			optPath: "opt",
			linker:  "lld-link",
		},
	}
	return userBravai, dh, ctx, fake, userCf
}

// TestDriverM5RefusesUnverifiableLink — the check fails closed
// (docs/spec/design/llvm_facts_design.md 6.5): a unit without its dependency record, or
// whose record names an interface outside the link, is not linked.
func TestDriverM5RefusesUnverifiableLink(t *testing.T) {
	userBravai, _, ctx, fake, userCf := m5LinkSetup(t)
	if err := linkAll(userCf, ctx, ctx.flags); err == nil || !strings.Contains(err.Error(), "no dependency record") {
		t.Errorf("a unit without a record: %v, want a refusal", err)
	}
	writeM5Sidecar(t, userBravai, "User", "Elsewhere", strings.Repeat("c", 64))
	if err := linkAll(userCf, ctx, ctx.flags); err == nil || !strings.Contains(err.Error(), "not part of this link") {
		t.Errorf("a dependency outside the link: %v, want a refusal", err)
	}
	if callCount(fake.calls, "lld-link") != 0 {
		t.Errorf("the linker ran: %v", fake.calls)
	}
}

// TestDriverM5AllowsConsistentLink — when the user's sidecar records the
// dependency's true .bravai hash, M5 verification passes and the linker is
// invoked.
func TestDriverM5AllowsConsistentLink(t *testing.T) {
	userBravai, depHash, ctx, fake, userCf := m5LinkSetup(t)
	writeM5Sidecar(t, userBravai, "User", "Dep", depHash)
	if err := linkAll(userCf, ctx, ctx.flags); err != nil {
		t.Fatalf("consistent link should succeed: %v", err)
	}
	if callCount(fake.calls, "lld-link") != 1 {
		t.Errorf("linker not invoked exactly once: calls=%v", fake.calls)
	}
}

// TestDriverM5RefusesStaleLink — when the user's sidecar records a dep hash
// that no longer matches the dependency's current .bravai, M5 refuses to
// link and never invokes the linker.
func TestDriverM5RefusesStaleLink(t *testing.T) {
	userBravai, _, ctx, fake, userCf := m5LinkSetup(t)
	writeM5Sidecar(t, userBravai, "User", "Dep", strings.Repeat("0", 64)) // drifted hash
	err := linkAll(userCf, ctx, ctx.flags)
	if err == nil {
		t.Fatalf("stale link should be refused")
	}
	if !strings.Contains(err.Error(), "stale") || !strings.Contains(err.Error(), "Dep") {
		t.Errorf("diagnostic should name the staleness and the dependency: %v", err)
	}
	if len(fake.calls) != 0 {
		t.Errorf("linker must not run on a stale link set: calls=%v", fake.calls)
	}
}

// TestDebugHeapRedirectsRuntime asserts the -debug-heap flag (BRIEF
// 2026-87) makes linkAll pull in runtime_debug.obj instead of the
// runtime.obj passed via --runtime, while a build WITHOUT the flag links
// the production runtime.obj. The user/stdlib objects are unchanged — the
// flag only redirects the runtime object the linker sees.
func TestDebugHeapRedirectsRuntime(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function main() is\nend main\n")
	rtDir := filepath.Join(dir, "rt")
	if err := os.MkdirAll(rtDir, 0o755); err != nil {
		t.Fatal(err)
	}
	rtObj := filepath.Join(rtDir, "runtime.obj")
	dbgObj := filepath.Join(rtDir, "runtime_debug.obj")
	for _, p := range []string{rtObj, dbgObj} {
		if err := os.WriteFile(p, nil, 0o644); err != nil {
			t.Fatal(err)
		}
		sealBeside(t, p)
	}
	hasArg := func(args []string, want string) bool {
		for _, a := range args {
			if a == want {
				return true
			}
		}
		return false
	}

	// With --debug-heap: the link takes runtime_debug's LTO bitcode, not
	// runtime's (each beside its object, runtimeBitcode).
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true, "lld-link": true}}
	if err := compile(src, flags{
		out: filepath.Join(dir, "out"), link: true, runtime: rtObj, exe: "p",
		debugHeap: true, runner: fake.run, optPath: "opt", llcPath: "llc", linker: "lld-link",
	}); err != nil {
		t.Fatalf("compile --debug-heap: %v", err)
	}
	la := fake.argsByTool["lld-link"]
	if !hasArg(la, runtimeBitcode(dbgObj)) {
		t.Errorf("--debug-heap link args missing %s: %v", runtimeBitcode(dbgObj), la)
	}
	if hasArg(la, runtimeBitcode(rtObj)) {
		t.Errorf("--debug-heap link args must NOT contain %s: %v", runtimeBitcode(rtObj), la)
	}

	// Without --debug-heap: the link takes the production runtime's bitcode.
	fake2 := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true, "lld-link": true}}
	if err := compile(src, flags{
		out: filepath.Join(dir, "out2"), link: true, runtime: rtObj, exe: "p",
		runner: fake2.run, optPath: "opt", llcPath: "llc", linker: "lld-link",
	}); err != nil {
		t.Fatalf("compile default: %v", err)
	}
	la2 := fake2.argsByTool["lld-link"]
	if !hasArg(la2, runtimeBitcode(rtObj)) {
		t.Errorf("default link args missing %s: %v", runtimeBitcode(rtObj), la2)
	}
	if hasArg(la2, runtimeBitcode(dbgObj)) {
		t.Errorf("default link args must NOT contain %s: %v", runtimeBitcode(dbgObj), la2)
	}
	// the whole-program link (docs/spec/design/llvm_facts_design.md 6.1): LTO at the build's
	// level, no identical code folding, the keep list
	for _, want := range []string{"/opt:lldlto=2", "/opt:noicf", "/opt:ref", "/include:_tls_used", "/include:brava_ft_begin"} {
		if !hasArg(la2, want) {
			t.Errorf("link args missing %s: %v", want, la2)
		}
	}
	// lld-link links single-threaded: its rpmalloc exit path spins
	// forever when a worker thread aborts (2026-11-18 orphans).
	if !hasArg(la2, "/threads:1") {
		t.Errorf("link args missing /threads:1: %v", la2)
	}
}

// TestDebugHeapMissingObjectErrors asserts -debug-heap fails loudly (rather
// than silently linking the production runtime) when runtime_debug.obj has
// not been built.
func TestDebugHeapMissingObjectErrors(t *testing.T) {
	dir := t.TempDir()
	src := filepath.Join(dir, "tiny.brava")
	writeFile(t, src, "function main() is\nend main\n")
	rtDir := filepath.Join(dir, "rt")
	if err := os.MkdirAll(rtDir, 0o755); err != nil {
		t.Fatal(err)
	}
	rtObj := filepath.Join(rtDir, "runtime.obj")
	if err := os.WriteFile(rtObj, nil, 0o644); err != nil {
		t.Fatal(err)
	}
	// No runtime_debug.obj written.
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true, "lld-link": true}}
	err := compile(src, flags{
		out: filepath.Join(dir, "out"), link: true, runtime: rtObj, exe: "p",
		debugHeap: true, runner: fake.run, optPath: "opt", llcPath: "llc", linker: "lld-link",
	})
	if err == nil {
		t.Fatal("expected error when runtime_debug.obj is absent under --debug-heap")
	}
	if !strings.Contains(err.Error(), "runtime_debug.obj") {
		t.Errorf("error should name runtime_debug.obj, got: %v", err)
	}
}

func TestDriverGatewayRebuildsAfterImportedEnumChanges(t *testing.T) {
	dir := t.TempDir()
	stdlib := filepath.Join(dir, "stdlib")
	enumDir := filepath.Join(stdlib, "WireCodes")
	gatewayDir := filepath.Join(stdlib, "WireGateway")
	enumFile := filepath.Join(enumDir, "wire_codes.brava")
	const enumSource = "package WireCodes is\npublic\n    type WireStatus is (%s)\nend WireCodes\n"
	if err := os.MkdirAll(enumDir, 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, enumFile, fmt.Sprintf(enumSource, "Delivered, Dropped"))
	if err := os.MkdirAll(gatewayDir, 0o755); err != nil {
		t.Fatal(err)
	}
	src := filepath.Join(gatewayDir, "wire_gateway.brava")
	writeFile(t, src, `gateway WireGateway is
    use WireCodes

    function packet_status() return WireStatus require none ensure none is
        return Dropped
    end packet_status
end WireGateway
`)
	out := filepath.Join(dir, "out")
	gatewayObject := filepath.Join(out, "wire_gateway.bc")
	compileGateway := func() bool {
		t.Helper()
		fake := &fakeRunner{
			succeed:       map[string]bool{"opt": true, "llc": true},
			produceOutput: true,
		}
		gatewayRebuilt := false
		run := func(tool string, args ...string) error {
			for _, arg := range args {
				if tool == "opt" && arg == gatewayObject {
					gatewayRebuilt = true
				}
			}
			return fake.run(tool, args...)
		}
		if err := compile(src, flags{out: out, stdlibPath: stdlib, runner: run, optPath: "opt", llcPath: "llc"}); err != nil {
			t.Fatal(err)
		}
		return gatewayRebuilt
	}
	if !compileGateway() {
		t.Fatal("initial build did not compile the gateway object")
	}
	if compileGateway() {
		t.Fatal("unchanged imported enum invalidated the gateway object")
	}
	writeFile(t, enumFile, fmt.Sprintf(enumSource, "Delivered, TimedOut, Dropped"))
	if !compileGateway() {
		t.Fatal("gateway object was reused after an imported enum tag changed")
	}
}

// A used package the interface path declines (here: an overloaded name) is
// still not lowered again when its cached object is current: the second
// build checks it from source and takes the cached
// .obj without lowering it (no .ll written, no opt or llc). With its .ll
// gone the cache is not trusted and the package is lowered again.
func TestDriverCachedObjectReusedWithoutLowering(t *testing.T) {
	dir := t.TempDir()
	root := filepath.Join(dir, "stdlib_src")
	if err := os.MkdirAll(filepath.Join(root, "Toolbox"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(root, "Toolbox", "toolbox.brava"), `package Toolbox is

public

    function flip(b: Boolean) return Boolean require none ensure none is
        result_b: Boolean = not b
        return result_b
    end flip

    function flip(b: Boolean, times: Integral) return Boolean require none ensure none is
        _ = times
        result_b: Boolean = not b
        return result_b
    end flip

end Toolbox
`)
	src := filepath.Join(dir, "uses_toolbox.brava")
	writeFile(t, src, `use Toolbox

function main() require none ensure none is
    value_r: Boolean = flip(TRUE)
    _ = value_r
end main
`)
	out := filepath.Join(dir, "out")
	runOnce := func() []string {
		fake := &fakeRunner{
			succeed:       map[string]bool{"opt": true, "llc": true},
			produceOutput: true,
		}
		if err := compile(src, flags{
			out:        out,
			stdlibPath: root,
			runner:     fake.run,
			optPath:    "opt",
			llcPath:    "llc",
		}); err != nil {
			t.Fatalf("compile: %v", err)
		}
		return fake.calls
	}
	stdOut := func(name string) string { return filepath.Join(out, "stdlib", name) }

	runOnce()
	toolboxLL := stdOut("toolbox.ll")
	const marker = "; not rewritten\n"
	if err := os.WriteFile(toolboxLL, []byte(marker), 0o644); err != nil {
		t.Fatal(err)
	}
	second := runOnce()
	if len(second) != 0 {
		t.Errorf("second compile calls = %v, want none (every object cached)", second)
	}
	if b, err := os.ReadFile(toolboxLL); err != nil || string(b) != marker {
		t.Errorf("toolbox.ll was rewritten on the second compile: the package was lowered again (err = %v)", err)
	}

	if err := os.Remove(toolboxLL); err != nil {
		t.Fatal(err)
	}
	runOnce()
	if b, err := os.ReadFile(toolboxLL); err != nil || string(b) == marker {
		t.Errorf("with its .ll gone the package was not lowered again (err = %v)", err)
	}
}

// A program whose stem is a used package's (program toolbox.brava using
// package Toolbox) records that package's interface hash: the program
// itself is never its own dependency.
func TestDriverDepHashIgnoresProgramOfSameStem(t *testing.T) {
	dir := t.TempDir()
	root := filepath.Join(dir, "stdlib_src")
	if err := os.MkdirAll(filepath.Join(root, "Toolbox"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(root, "Toolbox", "toolbox.brava"), `package Toolbox is

public

    function flip(b: Boolean) return Boolean require none ensure none is
        result_b: Boolean = not b
        return result_b
    end flip

end Toolbox
`)
	src := filepath.Join(dir, "toolbox.brava")
	writeFile(t, src, `use Toolbox

function main() require none ensure none is
    value_r: Boolean = flip(TRUE)
    _ = value_r
end main
`)
	out := filepath.Join(dir, "out")
	for i := 0; i < 5; i++ {
		fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true}, produceOutput: true}
		if err := compile(src, flags{out: out, stdlibPath: root, runner: fake.run, optPath: "opt", llcPath: "llc"}); err != nil {
			t.Fatalf("compile: %v", err)
		}
		b, err := os.ReadFile(filepath.Join(out, "toolbox.bravai.deps"))
		if err != nil {
			t.Fatal(err)
		}
		if !regexp.MustCompile(`Toolbox = sha256:[0-9a-f]{64}`).Match(b) {
			t.Fatalf("build %d: the program's sidecar has no hash for Toolbox:\n%s", i+1, b)
		}
	}
}
