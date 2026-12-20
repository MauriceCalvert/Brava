package lower

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"bravac/lower/facts"
)

// TestMain lowers the package's tests against the built runtime's facts
// record (docs/spec/design/llvm_facts_design.md 2.4), as the driver lowers every unit:
// build.bat writes it beside Runtime\runtime.units.
func TestMain(m *testing.M) {
	path := filepath.Join("..", "Runtime", "runtime.facts")
	data, err := os.ReadFile(path)
	if err != nil {
		fmt.Fprintf(os.Stderr, "lower tests: the runtime facts record %s is missing: build the runtime first (build.bat): %v\n", path, err)
		os.Exit(2)
	}
	rec, err := facts.ParseRuntimeRecord(string(data))
	if err != nil {
		fmt.Fprintf(os.Stderr, "lower tests: %s: %v\n", path, err)
		os.Exit(2)
	}
	testRuntimeFacts = rec
	os.Exit(m.Run())
}
