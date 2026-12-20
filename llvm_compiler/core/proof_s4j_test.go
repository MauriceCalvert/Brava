package core

import (
	"strings"
	"testing"
)

// Task S4j (#897): a recursive group is the Lean core's nominal `named` type.
// Its fields are read through the group's definition, so a subtree's height is
// known to be a Height; a value past the type at construction is still
// rejected.
func TestProveRecursiveGroup(t *testing.T) {
	const tmpl = `use Memory
type Height is 0..100

group Node is
    left: @Node
    right: @Node
    ht: Height
end Node

function height(n: @Node) return Height is
    if n?
        return n.ht
    end if
    return 0
end height

function join(value_l: @Node, r: @Node) return Node is
    left_h: Height = height(value_l)
    right_h: Height = height(r)
    max_h: Height = right_h
    if left_h >= right_h
        max_h = left_h
    end if
    GUARD
    return Node(left = value_l, right = r, ht = max_h + 1)
end join

function left_height(n: Node) return Height is
    return height(n.left)
end left_height
`
	guard := "if max_h >= Height'last\n        panic \"too tall\"\n    end if"
	if got := proveSrc(t, strings.Replace(tmpl, "GUARD", guard, 1)); len(got) != 0 {
		t.Errorf("guarded: got %q, want no failure", got)
	}
	got := proveSrc(t, strings.Replace(tmpl, "GUARD", "", 1))
	if len(got) != 1 || !strings.Contains(got[0], "RangeOverflow at return.ht") {
		t.Errorf("unguarded: got %q, want the height past Height unproven", got)
	}
}
