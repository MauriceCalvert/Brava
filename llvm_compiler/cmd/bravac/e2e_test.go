package main

import (
	"os"
	"path/filepath"
	"runtime"
	"testing"
)

const (
	optPath = `C:\Program Files\LLVM\bin\opt.exe`
	llcPath = `C:\Program Files\LLVM\bin\llc.exe`
	lldPath = `C:\Program Files\LLVM\bin\lld-link.exe`
)

// requireLLVM fails the test, naming the path looked for, when an LLVM tool
// it names (opt, llc, lld-link at the paths above) is missing: LLVM is a
// requirement of the toolchain, and a moved installation must not switch the
// link tests off (BL-4, #3382). The paths are Windows paths; another
// operating system skips.
func requireLLVM(t *testing.T, tools ...string) {
	t.Helper()
	if runtime.GOOS != "windows" {
		t.Skip("the LLVM tool paths of this test are Windows paths")
	}
	if len(tools) == 0 {
		tools = []string{optPath, llcPath, lldPath}
	}
	for _, tool := range tools {
		if _, err := os.Stat(tool); err != nil {
			t.Fatalf("LLVM tool not found at %s (install LLVM there or change the paths in e2e_test.go): %v", tool, err)
		}
	}
}

// requireRuntime returns the path of the runtime object the build makes
// (llvm_compiler\Runtime\runtime.obj, its units listed beside it) and fails
// the test, naming the build step, when a unit is missing (BL-4): a skip
// here hid #3381 for two days.
func requireRuntime(t *testing.T) string {
	t.Helper()
	rtObj := filepath.Join(e2eModuleRoot(t), "Runtime", "runtime.obj")
	mods, err := runtimeModules(rtObj)
	if err != nil || len(mods) == 0 {
		t.Fatalf("the runtime is not built (run build.bat): %v", err)
	}
	for _, m := range mods {
		if _, err := os.Stat(m); err != nil {
			t.Fatalf("the runtime is not built (run build.bat): %v", err)
		}
	}
	return rtObj
}

// requireStdlib returns the standard library's directory and fails the
// test when it lacks the package (a directory of the library) the test uses.
func requireStdlib(t *testing.T, pkgs ...string) string {
	t.Helper()
	stdlib := filepath.Join(e2eModuleRoot(t), "..", "standard_source")
	for _, p := range pkgs {
		if _, err := os.Stat(filepath.Join(stdlib, p)); err != nil {
			t.Fatalf("the standard library has no %s at %s: %v", p, stdlib, err)
		}
	}
	abs, err := filepath.Abs(stdlib)
	if err != nil {
		t.Fatalf("abs stdlib: %v", err)
	}
	return abs
}

// e2eModuleRoot walks up from the test working directory to find go.mod.
func e2eModuleRoot(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	for dir := wd; ; dir = filepath.Dir(dir) {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			return dir
		}
		if filepath.Dir(dir) == dir {
			t.Fatal("cannot locate module root")
		}
	}
}
