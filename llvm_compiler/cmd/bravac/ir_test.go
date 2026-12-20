package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/lower"
	"bravac/parse"
)

// fileCheckEnv names the environment variable that may give the FileCheck
// binary's path when it is not on PATH.
const fileCheckEnv = "BRAVA_FILECHECK"

// TestIRSuite compiles every .brava file in test/ir/ to LLVM IR and
// verifies the IR against the CHECK directives embedded in the source
// using FileCheck. Tests run in parallel; each exercises one construct.
//
// Run a single test:
//
//	go test ./cmd/bravac/ -run TestIRSuite/op_int_add -v
func TestIRSuite(t *testing.T) {
	fc := resolveFileCheck(t)
	dir := irTestDir(t)

	files, err := filepath.Glob(filepath.Join(dir, "*.brava"))
	if err != nil {
		t.Fatalf("glob test/ir/: %v", err)
	}
	if len(files) == 0 {
		// 05r §5.3: parked. The llvm_compiler/test/ir/ tree was
		// retired; IR coverage now flows through verification/tests/
		// via the verifier. Reactivate when a successor brief
		// restores in-package IR fixtures.
		t.Skipf("05r: no IR fixtures at %s (test/ir/ retired)", dir)
	}

	for _, f := range files {
		f := f
		name := strings.TrimSuffix(filepath.Base(f), ".brava")
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			ir := compileToIR(t, f)
			checkIR(t, fc, f, ir)
		})
	}
}

// compileToIR runs the full compiler pipeline on path and returns the
// LLVM IR text. It fails the test on any diagnostic error.
func compileToIR(t *testing.T, path string) string {
	t.Helper()
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	f, pdiags := parse.Parse(src, path)
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors in %s:\n%s",
			filepath.Base(path), diag.Report(pdiags, src))
	}
	cr := check.NewCheckResult()
	// Programs reach console output through `use Io`; serve the
	// repository's standard library to the resolver.
	loader := &driverLoader{ctx: &compileContext{
		stdlibPath:    filepath.Join(e2eModuleRoot(t), "..", "standard_source"),
		flags:         flags{},
		compiledFiles: map[string]*compiledFile{},
		inProgress:    map[string]bool{},
	}}
	pkg, rdiags := check.ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr, loader)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors in %s:\n%s",
			filepath.Base(path), diag.Report(rdiags, src))
	}
	if cdiags := check.Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr); diag.HasErrors(cdiags) {
		t.Fatalf("check errors in %s:\n%s",
			filepath.Base(path), diag.Report(cdiags, src))
	}
	stem := strings.TrimSuffix(filepath.Base(path), filepath.Ext(path))
	return lower.Lower(parse.ProgramUnitPackage(f, filepath.Dir(path), stem), cr)
}

// checkIR pipes ir into FileCheck using srcFile as the pattern source.
// On failure it prints both the FileCheck diagnostic and the full IR.
func checkIR(t *testing.T, fc, srcFile, ir string) {
	t.Helper()
	cmd := exec.Command(fc, srcFile)
	cmd.Stdin = bytes.NewBufferString(ir)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Errorf("FileCheck failed for %s\n%s\n--- IR ---\n%s",
			filepath.Base(srcFile), strings.TrimSpace(string(out)), ir)
	}
}

// resolveFileCheck returns the FileCheck binary path, skipping the
// suite if neither $BRAVA_FILECHECK nor PATH has it.
func resolveFileCheck(t *testing.T) string {
	t.Helper()
	if p := os.Getenv(fileCheckEnv); p != "" {
		if _, err := os.Stat(p); err == nil {
			return p
		}
	}
	for _, name := range []string{"FileCheck", "filecheck"} {
		if p, err := exec.LookPath(name); err == nil {
			return p
		}
	}
	t.Skipf("FileCheck not found (checked $%s and PATH)", fileCheckEnv)
	return ""
}

// irTestDir walks up from the test working directory to the module root
// (identified by go.mod) and returns <root>/test/ir.
func irTestDir(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	for dir := wd; ; dir = filepath.Dir(dir) {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return filepath.Join(dir, "test", "ir")
		}
		if filepath.Dir(dir) == dir {
			t.Fatalf("cannot locate llvm_compiler root from %s", wd)
		}
	}
}
