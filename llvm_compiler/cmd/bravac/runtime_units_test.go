package main

import (
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

// TestRuntimeModulesUnits: a runtime built as units links the bitcode its
// runtime.units lists, entry first, each relative to the list; a runtime
// built as one module (no list beside it) links its LTO bitcode.
func TestRuntimeModulesUnits(t *testing.T) {
	dir := t.TempDir()
	rtObj := filepath.Join(dir, "runtime.obj")
	single, err := runtimeModules(rtObj)
	if err != nil || !reflect.DeepEqual(single, []string{runtimeBitcode(rtObj)}) {
		t.Fatalf("without runtime.units: %v, %v; want the single module's bitcode", single, err)
	}
	list := "# the units\r\nRuntime.bc\r\n\r\nstdlib/runtime_rt_a.bc\nstdlib/runtime_rt_b.bc\n"
	if err := os.WriteFile(filepath.Join(dir, runtimeUnitsName), []byte(list), 0o644); err != nil {
		t.Fatal(err)
	}
	got, err := runtimeModules(rtObj)
	if err != nil {
		t.Fatal(err)
	}
	want := []string{
		filepath.Join(dir, "Runtime.bc"),
		filepath.Join(dir, "stdlib", "runtime_rt_a.bc"),
		filepath.Join(dir, "stdlib", "runtime_rt_b.bc"),
	}
	if !reflect.DeepEqual(got, want) {
		t.Errorf("runtimeModules = %v, want %v", got, want)
	}
	if err := os.WriteFile(filepath.Join(dir, runtimeUnitsName), []byte("# none\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if _, err := runtimeModules(rtObj); err == nil {
		t.Errorf("an empty runtime.units was accepted")
	}
}

// TestDebugRuntimeAssembly: the guarded debug runtime's sources are the
// runtime's packages as one package Runtime, with the memory overlay and a
// slot check before each element-slot access of the sequence accessors.
func TestDebugRuntimeAssembly(t *testing.T) {
	root, err := filepath.Abs(filepath.Join("..", "..", "Runtime"))
	if err != nil {
		t.Fatal(err)
	}
	overlay := filepath.Join(filepath.Dir(root), "runtime_debug_src")
	leaf := filepath.Join(t.TempDir(), "Runtime")
	if err := assembleDebugRuntime(root, overlay, leaf); err != nil {
		t.Fatal(err)
	}
	ents, err := os.ReadDir(leaf)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range ents {
		data, err := os.ReadFile(filepath.Join(leaf, e.Name()))
		if err != nil {
			t.Fatal(err)
		}
		for _, ln := range strings.Split(strings.ReplaceAll(string(data), "\r", ""), "\n") {
			if rtHeaderRe.MatchString(ln) || rtUseRe.MatchString(ln) || rtEndRe.MatchString(ln) {
				t.Errorf("%s: a package clause of the split runtime is left: %q", e.Name(), ln)
				break
			}
		}
		if e.Name() == "memory_l0.brava" {
			t.Errorf("the memory layers are replaced by the overlay, yet %s is there", e.Name())
		}
	}
}

// TestRuntimeDirNameCase: the runtime's directory must carry the name of its
// package. A directory an older build created as `runtime` makes every
// `Runtime.Rt<Leaf>` package unfindable, so the build says so and names the
// rename instead of reporting each package as not found.
func TestRuntimeDirNameCase(t *testing.T) {
	parent := t.TempDir()
	if err := os.Mkdir(filepath.Join(parent, "runtime"), 0o755); err != nil {
		t.Fatal(err)
	}
	err := checkRuntimeDirName(filepath.Join(parent, "Runtime"))
	if err == nil || !strings.Contains(err.Error(), `named "runtime" on disk`) || !strings.Contains(err.Error(), "rename it to") {
		t.Fatalf("a runtime directory named runtime: got %v; want the rename to be asked for", err)
	}
	good := t.TempDir()
	if err := os.Mkdir(filepath.Join(good, "Runtime"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := checkRuntimeDirName(filepath.Join(good, "Runtime")); err != nil {
		t.Fatalf("a runtime directory named Runtime: got %v; want none", err)
	}
	if err := checkRuntimeDirName(filepath.Join(t.TempDir(), "Runtime")); err != nil {
		t.Fatalf("no runtime directory: got %v; want none", err)
	}
}
