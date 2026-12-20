package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"bravac/lower/facts"
	"bravac/lower/ir"
)

// TestSelectModeRuntime: a program links the runtime of its own promise
// mode, and a runtime of another mode is refused (P6).
func TestSelectModeRuntime(t *testing.T) {
	root := t.TempDir()
	rt := filepath.Join(root, "runtime.obj")
	mk := func(dir string, mode ir.Mode) {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := writeRuntimeFacts(dir, &facts.RuntimeRecord{Mode: mode.String(), Set: facts.DefaultInstructionSet}); err != nil {
			t.Fatal(err)
		}
	}
	try := func(promises string, debug bool) (string, error) {
		f := flags{promises: promises, runtime: rt, debugInfo: debug}
		err := selectModeRuntime(&f)
		return f.runtime, err
	}
	// normal without a record: a runtime built before the record existed
	if got, err := try("normal", false); err != nil || got != rt {
		t.Fatalf("normal, no record: %q %v", got, err)
	}
	if _, err := try("check", false); err == nil || !strings.Contains(err.Error(), "no runtime facts record") {
		t.Fatalf("check, no record: %v", err)
	}
	mk(root, ir.ModeNormal)
	mk(filepath.Join(root, "check"), ir.ModeCheck)
	mk(filepath.Join(root, "none"), ir.ModeCheck) // a wrong record
	if got, err := try("check", false); err != nil || got != filepath.Join(root, "check", "runtime.obj") {
		t.Fatalf("check: %q %v", got, err)
	}
	f := flags{promises: "check", runtime: rt}
	if err := selectModeRuntime(&f); err != nil || f.runtimeLibs != root {
		t.Fatalf("check: import libraries from %q, want %q (%v)", f.runtimeLibs, root, err)
	}
	if _, err := try("none", false); err == nil || !strings.Contains(err.Error(), "built in mode check") {
		t.Fatalf("none against a check record: %v", err)
	}
	if _, err := try("check", true); err == nil || !strings.Contains(err.Error(), "only in mode normal") {
		t.Fatalf("check with -g: %v", err)
	}
	mk(root, ir.ModeNone)
	if _, err := try("normal", false); err == nil {
		t.Fatalf("normal against a none record: accepted")
	}
}

// TestDefineProven: the program unit defines @brava.proven once, false
// (docs/spec/design/llvm_facts_design.md 7.3), whether or not its own checks declare it.
func TestDefineProven(t *testing.T) {
	const def = "@brava.proven = constant i1 false\n"
	for _, ll := range []string{
		"define void @main() {\n  ret void\n}\n",
		"@brava.proven = external constant i1\ndefine void @main() {\n  ret void\n}\n",
	} {
		got := defineProven(ll)
		if strings.Count(got, "@brava.proven = ") != 1 || !strings.Contains(got, def) {
			t.Errorf("not one false definition:\n%s", got)
		}
	}
}
