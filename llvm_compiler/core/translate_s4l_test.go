package core

import (
	"encoding/json"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// Task S4l (#897 stage B, #992 part 1): the checker types a group's
// reference to itself as the group, and the core translation writes the
// recursive group as the nominal `named` type (its back reference the open
// `named Node []`), not as unsupported.
func TestTranslateRecursiveGroupNamed(t *testing.T) {
	src := `use Memory
type Height is 0..100

group Node is
    ht: Height
    left: @Node
end Node

function depth(n: Node) return Height is
    return n.ht
end depth

function main() is
    leaf: Node = Node(ht = 1, left = NONE)
    top: Node = Node(ht = 2, left = leaf)
    height: Height = depth(top)
end main
`
	f, pd := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pd) {
		t.Fatal(diag.Report(pd, []byte(src)))
	}
	cr := check.NewCheckResult()
	unit := parse.ProgramUnitPackage(f, "", "t")
	sc, rd := check.Resolve(unit, check.BuildUniverse(), cr)
	if diag.HasErrors(rd) {
		t.Fatal(diag.Report(rd, []byte(src)))
	}
	if cd := check.Check(unit, sc, cr); diag.HasErrors(cd) {
		t.Fatal(diag.Report(cd, []byte(src)))
	}
	out, td := Translate(unit.Synthesize(), cr)
	if diag.HasErrors(td) {
		t.Fatal(diag.Report(td, []byte(src)))
	}
	b, err := json.Marshal(out)
	if err != nil {
		t.Fatal(err)
	}
	js := string(b)
	if !strings.Contains(js, `"named":{"group":[["Node"`) || !strings.Contains(js, `{"named":{"group":[],"name":"Node"}}`) {
		t.Errorf("want the named type of Node with an open back reference, got %s", js)
	}
}
