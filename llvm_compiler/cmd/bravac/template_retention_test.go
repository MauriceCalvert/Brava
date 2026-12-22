package main

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTemplateCopyRetention: a template constructor retains its template
// only through a kept field that holds a collection or class (R-00-MUTABLE-21,
// R-07-TEMPLATE-1), so a `mutable` binding may be rebound to a copy of itself
// that replaces every such field. A copy that keeps one is rejected when it
// goes to another binding (the kept field would hold the mutable binding's
// collection), and accepted when it rebinds the binding itself, which adds no
// holder and is updated in place (R-00-MUTABLE-18 rule 2, #2267).
func TestTemplateCopyRetention(t *testing.T) {
	for _, tc := range []struct {
		name, ctor, stmt string
		bad              bool
	}{
		{"replaces-collection", `constructor State(from old: State, items_value: List(Small)) require none is
        items = items_value
    end State`, "st = State(from st, List())", false},
		{"keeps-collection", `constructor State(from old: State, tag_value: Small) require none is
        tag = tag_value
    end State`, "other: State = State(from st, 3)", true},
		{"keeps-collection-rebinding-itself", `constructor State(from old: State, tag_value: Small) require none is
        tag = tag_value
    end State`, "st = State(from st, 3)", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			src := filepath.Join(t.TempDir(), "template_retention.brava")
			writeFile(t, src, `use Collections

type Small is 0..255

class State is
public
    constructor State(items_value: List(Small)) require none is
        items = items_value
        tag = 0
    end State

    `+tc.ctor+`
private
    items: List(Small)
    tag: Small
end State

function bump(mutable st: State) require none ensure none is
    `+tc.stmt+`
end bump

function main() require none ensure none is
    mutable st: State = State(List())
    bump(mutable st)
end main
`)
			err := compile(src, flags{checkOnly: true, stdlibPath: filepath.Join("..", "..", "..", "standard_source")})
			if tc.bad {
				if err == nil || !strings.Contains(err.Error(), "E_MUTABLE_ESCAPE") {
					t.Fatalf("%v, want E_MUTABLE_ESCAPE", err)
				}
			} else if err != nil {
				t.Fatal(err)
			}
		})
	}
}
