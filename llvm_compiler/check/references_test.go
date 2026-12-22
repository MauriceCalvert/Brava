package check

import (
	"sort"
	"strings"
	"testing"

	"bravac/parse"
)

// refsOf renders the references of the function or constant called name as
// `kind target` lines (`contract kind target` for a contract edge), sorted.
func refsOf(cr *CheckResult, name string) []string {
	var out []string
	for n, refs := range cr.References {
		var got string
		switch d := n.(type) {
		case *parse.FunctionDecl:
			got = d.Name.Name
		case *parse.ConstDecl:
			got = d.Name.Name
		}
		if got != name {
			continue
		}
		for _, r := range refs {
			var target string
			switch d := r.Target.(type) {
			case *parse.FunctionDecl:
				target = d.Name.Name
			case *parse.ConstDecl:
				target = d.Name.Name
			}
			line := r.Kind.String() + " " + target
			if r.Contract {
				line = "contract " + line
			}
			out = append(out, line)
		}
	}
	sort.Strings(out)
	return out
}

const referencesSrc = `type Level is 0..100

LIMIT: Level = 10

function double(n: Level) return Level require none ensure none is
    return n
end double

function small(n: Level) return Boolean require none ensure none is
    return n < LIMIT
end small

function apply(f: function(Level) return Level, n: Level) return Level require none ensure none is
    return f(n)
end apply

function nested_caller(n: Level) return Level require none ensure none is
    function inner(k: Level) return Level require none ensure none is
        return double(k)
    end inner
    return inner(n)
end nested_caller

function pick(n: Level) return Level
    require small(n)
    ensure none
is
    return apply(double, n)
end pick

function main() require none ensure none is
    result: Level = pick(3)
end main
`

// TestReferenceKinds: the checker records each function's calls, function
// values, constant reads and the names in its contracts, and a nested
// function's references belong to the function that holds it (the call of
// the nested function itself is recorded and names no unit-level function:
// the interface leaves it out).
func TestReferenceKinds(t *testing.T) {
	cr := assertChecks(t, referencesSrc)
	for name, want := range map[string]string{
		"main":          "call pick",
		"pick":          "call apply|contract call small|value double",
		"small":         "const LIMIT",
		"apply":         "",
		"nested_caller": "call double|call inner",
	} {
		if got := strings.Join(refsOf(cr, name), "|"); got != want {
			t.Errorf("references of %s: %q, want %q", name, got, want)
		}
	}
}
