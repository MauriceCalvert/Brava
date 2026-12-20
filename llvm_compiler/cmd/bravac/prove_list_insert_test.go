package main

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestProveListInsertPosition(t *testing.T) {
	for _, tc := range []struct {
		name, body string
		bad        bool
	}{
		{"unguarded", `function add_at(xs: List(Small), n: Idx) return List(Small) is
    return insert(xs, n, 7)
end add_at
`, true},
		{"unguarded-method", `function add_at(xs: List(Small), n: Idx) return List(Small) is
    return xs.insert(n, 7)
end add_at
`, true},
		{"guarded", `function add_at(xs: List(Small), n: Idx) return List(Small) is
    if n >= 1 and n <= count(xs)
        return insert(xs, n, 7)
    end if
    return xs
end add_at
`, false},
		{"position", `function add_at(xs: List(Small), n: Position(xs)) return List(Small) is
    return insert(xs, n, 7)
end add_at
`, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := filepath.Join(t.TempDir(), "insert_position.brava")
			writeFile(t, src, "use Collections\n\ntype Small is 1..10\ntype Idx is 0..1000\n\n"+
				tc.body+"\nfunction main() is\n    return\nend main\n")
			err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: filepath.Join("..", "..", "..", "standard_source")})
			if tc.bad {
				if err == nil || !strings.Contains(err.Error(), "E_UNPROVEN") || !strings.Contains(err.Error(), "IndexOutOfRange") {
					t.Fatalf("%v, want E_UNPROVEN for IndexOutOfRange", err)
				}
			} else if err != nil {
				t.Fatal(err)
			}
		})
	}
}
