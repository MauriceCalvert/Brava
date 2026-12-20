package check

import (
	"fmt"
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

func TestMutableGroupLoanParts(t *testing.T) {
	const program = `use Collections
use Memory

type Small is 0..255

type Numbers is group
    value: Small
end Numbers

type Labels is group
    names: String
end Labels

type Layer is group
    labels: Labels
end Layer

type Content is Numbers | Labels

type State is group
    nested: Layer
    entries: List(Labels)
    numbers: Numbers
    optional: @Labels
    content: Content
end State

function inspect(mutable target: State, sibling: %s) is
end inspect

function check_loan(mutable val: State, independent: Labels) is
    %s
end check_loan
`
	tests := []struct {
		name   string
		param  string
		body   string
		denied bool
	}{
		{"aggregate field", "Layer", "inspect(mutable val, val.nested)", true},
		{"nested group field", "Labels", "inspect(mutable val, val.nested.labels)", true},
		{"nested String field", "String", "inspect(mutable val, val.nested.labels.names)", true},
		{"group element", "Labels", "inspect(mutable val, val.entries[1])", true},
		{"optional field", "@Labels", "inspect(mutable val, val.optional)", true},
		{"union field", "Content", "inspect(mutable val, val.content)", true},
		{"scalar-only group", "Numbers", "inspect(mutable val, val.numbers)", false},
		{"scalar field", "Integer", "inspect(mutable val, val.numbers.value)", false},
		{"computed scalar", "Integer", "inspect(mutable val, count(val.nested.labels.names))", false},
		{"different binding", "Labels", "inspect(mutable val, independent)", false},
		{"new group", "Labels", `inspect(mutable val, Labels(names = "fresh"))`, false},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			src := []byte(fmt.Sprintf(program, tc.param, tc.body))
			file, pdiags := parse.Parse(src, "test.brava")
			if diag.HasErrors(pdiags) {
				t.Fatalf("parse: %v", pdiags)
			}
			unit := parse.ProgramUnitPackage(file, "", "")
			cr := NewCheckResult()
			scope, rdiags := Resolve(unit, BuildUniverse(), cr)
			if diag.HasErrors(rdiags) {
				t.Fatalf("resolve: %v", rdiags)
			}
			cdiags := Check(unit, scope, cr)
			if !tc.denied {
				if diag.HasErrors(cdiags) {
					t.Fatalf("check: %v", cdiags)
				}
				return
			}
			if len(cdiags) != 1 || cdiags[0].Code != "E_MUTABLE_ESCAPE" ||
				!strings.Contains(cdiags[0].Message, "R-00-MUTABLE-23") {
				t.Fatalf("want one R-00-MUTABLE-23 error, got %v", cdiags)
			}
		})
	}
}
