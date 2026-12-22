package main

import (
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// failedBuildLeavesNothing compiles the consumer of stepsSetup with src
// replaced by body, and checks that the build failed with want and that no
// stage after the failing one ran for any unit: no .ll, .bc or .obj exists
// and neither opt nor the linker was called (BL-2: a failing build wastes no
// later-stage work).
func failedBuildLeavesNothing(t *testing.T, from, to, want string) {
	t.Helper()
	root, src, out := stepsSetup(t)
	writeFile(t, src, strings.Replace(stepsConsumer, from, to, 1))
	fake := &fakeRunner{succeed: map[string]bool{"opt": true, "llc": true, "lld-link": true}, produceOutput: true}
	err := compile(src, flags{
		out:        out,
		stdlibPath: root,
		prove:      true,
		link:       true,
		runner:     fake.run,
		optPath:    "opt",
		llcPath:    "llc",
	})
	if err == nil || !strings.Contains(err.Error(), want) {
		t.Fatalf("want a build failure with %s, got %v", want, err)
	}
	for _, c := range fake.calls {
		t.Errorf("tool %s was called by a build that failed before code generation", c)
	}
	filepath.WalkDir(out, func(p string, d fs.DirEntry, _ error) error {
		if d != nil && !d.IsDir() {
			switch filepath.Ext(p) {
			case ".ll", ".bc", ".obj", ".o":
				t.Errorf("%s was written by a build that failed before code generation", p)
			}
		}
		return nil
	})
	if _, err := os.Stat(out); err != nil && !os.IsNotExist(err) {
		t.Fatal(err)
	}
}

// TestFailedCheckDoesNoCodeGeneration: a type error in the program is found
// before any dependency is lowered or optimised.
func TestFailedCheckDoesNoCodeGeneration(t *testing.T) {
	failedBuildLeavesNothing(t, "half_h: Byte = halved(Byte(4))", "half_h: Byte = true", "")
}

// TestFailedProofDoesNoCodeGeneration: an unproven program is rejected before
// any dependency is lowered or optimised.
func TestFailedProofDoesNoCodeGeneration(t *testing.T) {
	failedBuildLeavesNothing(t, "bumped(Small(9))", "bumped(Small(10))", "E_UNPROVEN")
}
