package check

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// ioLoader is a PackageLoader for unit tests that serves the standard
// Io package (standard_source/Io/io.brava): test programs reach console
// output through `use Io` and `Io.print_line`, exactly as user code
// does. Any other package path is an error.
type ioLoader struct {
	syms map[string][]*Symbol
}

func (l *ioLoader) LoadPackage(path []string) (map[string][]*Symbol, error) {
	if joinPath(path) != "Io" {
		return nil, fmt.Errorf("test loader serves only Io, not %s", joinPath(path))
	}
	return l.syms, nil
}

// newIoLoader parses, resolves and checks standard_source/Io/io.brava and
// returns a loader publishing its gateway members.
func newIoLoader(t *testing.T) *ioLoader {
	t.Helper()
	path := filepath.Join("..", "..", "standard_source", "Io", "io.brava")
	src, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	f, pdiags := parse.Parse(src, path)
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse io.brava: %v", pdiags)
	}
	pkg := parse.ProgramUnitPackage(f, "", "Io")
	cr := NewCheckResult()
	scope, rdiags := Resolve(pkg, BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve io.brava: %v", rdiags)
	}
	// The stdlib is checked as the stdlib: its runtime-bound `is external`
	// bindings are not gateway-only user code (R-16-CIF-3, finding #438).
	if cdiags := CheckWithOptions(pkg, scope, cr, true); diag.HasErrors(cdiags) {
		t.Fatalf("check io.brava: %v", cdiags)
	}
	out := make(map[string][]*Symbol)
	for _, syms := range scope.Symbols {
		for _, s := range syms {
			if s == nil || s.Kind != SymGateway || s.Decl == nil {
				continue
			}
			if inner := cr.Scopes[s.Decl]; inner != nil {
				for name, ms := range inner.Symbols {
					out[name] = append(out[name], ms...)
				}
			}
		}
	}
	if len(out["print_line"]) == 0 {
		t.Fatalf("io.brava published no print_line")
	}
	return &ioLoader{syms: out}
}
