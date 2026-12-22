package main

import (
	"bytes"
	"os"
	"path/filepath"
	"sort"
	"testing"
)

// TestIRIsDeterministic compiles the same programs several times and
// asserts byte-identical IR (R-00-VERIFY-10, finding #940). Go randomises
// map iteration order on every range statement, so a reverse lookup that
// walks a map and takes the first hit (DisplayName over BuiltinTypes,
// SymbolForType over cr.Symbols) shows up here as differing .ll files:
// pos_subscript named its Map(…, Handle) descriptor `Integral`, `Integer`
// or `UniversalInteger` from one compile to the next.
func TestIRIsDeterministic(t *testing.T) {
	stdlib, err := filepath.Abs(filepath.Join("..", "..", "..", "standard_source"))
	if err != nil {
		t.Fatalf("abs stdlib: %v", err)
	}
	fixtures := []string{
		"verification/tests/core/15_panic/R-15-WITH-24/pos_subscript.brava",
	}
	const runs = 5
	for _, rel := range fixtures {
		src, err := filepath.Abs(filepath.Join("..", "..", "..", filepath.FromSlash(rel)))
		if err != nil {
			t.Fatalf("abs %s: %v", rel, err)
		}
		if _, err := os.Stat(src); err != nil {
			t.Fatalf("fixture not found: %s", src)
		}
		var first map[string][]byte
		for i := 0; i < runs; i++ {
			out := t.TempDir()
			if err := compile(src, flags{out: out, stopAfterIR: true, stdlibPath: stdlib}); err != nil {
				t.Fatalf("%s run %d: %v", rel, i, err)
			}
			got := readLL(t, out)
			if len(got) == 0 {
				t.Fatalf("%s run %d: no .ll written", rel, i)
			}
			if first == nil {
				first = got
				continue
			}
			for name, want := range first {
				if !bytes.Equal(got[name], want) {
					t.Fatalf("%s: run %d's %s differs from run 0's%s", rel, i, name, firstDiff(want, got[name]))
				}
			}
			if len(got) != len(first) {
				t.Fatalf("%s: run %d wrote %d .ll files, run 0 wrote %d", rel, i, len(got), len(first))
			}
		}
	}
}

// readLL returns every .ll file under dir, keyed by its path relative to dir.
func readLL(t *testing.T, dir string) map[string][]byte {
	t.Helper()
	m := map[string][]byte{}
	var names []string
	err := filepath.Walk(dir, func(p string, info os.FileInfo, err error) error {
		if err != nil || info.IsDir() || filepath.Ext(p) != ".ll" {
			return err
		}
		names = append(names, p)
		return nil
	})
	if err != nil {
		t.Fatalf("walk %s: %v", dir, err)
	}
	sort.Strings(names)
	for _, p := range names {
		b, err := os.ReadFile(p)
		if err != nil {
			t.Fatalf("read %s: %v", p, err)
		}
		rel, _ := filepath.Rel(dir, p)
		m[rel] = b
	}
	return m
}

// firstDiff renders the first differing line of a and b.
func firstDiff(a, b []byte) string {
	al, bl := bytes.Split(a, []byte("\n")), bytes.Split(b, []byte("\n"))
	for i := 0; i < len(al) && i < len(bl); i++ {
		if !bytes.Equal(al[i], bl[i]) {
			return "\n  run 0: " + string(al[i]) + "\n  run n: " + string(bl[i])
		}
	}
	return " (one is a prefix of the other)"
}
