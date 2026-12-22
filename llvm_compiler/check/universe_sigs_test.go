package check

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// readsOnly are the universe operations whose T-typed parameter is only read
// (a key, an element sought, a bound): they store nothing into a T slot, so
// they need no signature. `send` is declared by the Channel package and its
// call resolves to that declaration.
var readsOnly = map[string]bool{
	"contains": true, "remove": true, "get": true, "min": true, "max": true,
	"abs": true, "send": true, "image": true, "next": true, "previous": true,
	"midpoint": true, "ahead": true, "nearest": true, "within": true,
	"to_string": true, "say": true, "count": true, "length": true, "size": true,
	"reverse": true, "merge": true, "first": true, "last": true, "peek": true,
	"pop": true, "dequeue": true, "empty": true, "receive": true, "respond": true,
	"to_list": true, "to_set": true, "to_map": true,
}

// TestUniverseOperationsStoringTHaveSignatures: a universe operation the
// standard library declares with a parameter typed by a bare type parameter
// stores that value into a T slot; it has a signature (builtinSignatures) or
// is listed in readsOnly. A new operation fails here until it is decided.
func TestUniverseOperationsStoringTHaveSignatures(t *testing.T) {
	decl := regexp.MustCompile(`(?m)^\s*function ([a-z_]+)\(([^)]*)\)`)
	param := regexp.MustCompile(`:\s*(T|K|V)\b`)
	stores := map[string]bool{}
	for _, dir := range []string{"Collections", "Channel", "Concurrent", "Query"} {
		files, _ := filepath.Glob(filepath.Join("..", "..", "standard_source", dir, "*.brava"))
		for _, f := range files {
			b, err := os.ReadFile(f)
			if err != nil {
				t.Fatal(err)
			}
			for _, m := range decl.FindAllStringSubmatch(string(b), -1) {
				if param.MatchString(m[2]) && !strings.Contains(m[2], "Equatable") {
					stores[m[1]] = true
				}
			}
		}
	}
	for _, name := range builtinFunctions {
		if stores[name] && !readsOnly[name] && len(builtinSignatures(name)) == 0 {
			t.Errorf("universe operation %q takes a T-typed parameter and has no signature in universe_sigs.go", name)
		}
	}
	for _, name := range []string{"append", "prepend", "insert", "add", "put", "enqueue"} {
		if len(builtinSignatures(name)) == 0 {
			t.Errorf("%q lost its signature", name)
		}
	}
}
