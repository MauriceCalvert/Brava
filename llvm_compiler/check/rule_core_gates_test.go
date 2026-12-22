package check

import (
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// coreHandle is a Releasable class the Core-gate tests share.
const coreHandle = `use Io

class Handle is Releasable
public
    function handle(n: String) return Handle require none ensure none is
        return Handle(n)
    end handle
    function touch(mutable hh: Handle) require none ensure none is
        Io.print_line(hh.name)
    end touch
    function release(hh: Handle) require none ensure none is
    end release
private
    constructor Handle(name_value: String)
        require none
    is
        name = name_value
    end Handle

    name: String
end Handle

`

// TestCoreHeldToReleasableAndLoanRules: a Core package (checked with
// isStdlib) is held to the loan-of-handles rule (R-15-WITH-16), the
// Releasable ownership rules (R-15-WITH-3) and the Releasable-constant rule
// (R-12-CONST-9), the position rule (R-02-POS-2) and the hand-written
// comparison rule (R-06-HASH-5) as user code is (finding #3471).
func TestCoreHeldToReleasableAndLoanRules(t *testing.T) {
	cases := []struct{ name, code, src string }{
		{"loan in try", "E_TYPE", `function main() require none ensure none is
    with mutable hh: Handle = handle("a")
        try
            touch(mutable hh)
        when panic(e)
            Io.print_line("failed")
        end try
    end with
end main
`},
		{"plain local owns", "E_RELEASABLE_LEAK", `function keep() require none ensure none is
    hh: Handle = handle("a")
end keep

function main() require none ensure none is
    keep()
end main
`},
		{"integer for a position", "E_TYPE", `type Num is 0..100

function first(nodes: List(Num)) return Num require none ensure none is
    at: Position(nodes) = 1
    return nodes[at]
end first

function main() require none ensure none is
    Io.print_line(f"{first(List(Num(1), Num(2)))}")
end main
`},
		{"hand-written comparison", "E_HANDWRITTEN_OPERATOR", `type Small is 0..255

group Pair is
    left: Small
    right: Small
end Pair

function "=="(a: Pair, b: Pair) return Boolean require none ensure none is
    return a.left == b.left
end "=="

function main() require none ensure none is
    Io.print_line("x")
end main
`},
		{"Releasable constant", "E_RELEASABLE_LEAK", `LOG: Handle = handle("log")

function main() require none ensure none is
    Io.print_line("main")
end main
`},
	}
	for _, tc := range cases {
		for _, core := range []bool{false, true} {
			ds := checkProbe(t, coreHandle+tc.src, core)
			found := false
			for _, d := range ds {
				found = found || d.Code == tc.code
			}
			if !found {
				t.Errorf("%s, core=%v: no %s: %v", tc.name, core, tc.code, ds)
			}
		}
	}
}

// checkProbe resolves and checks src as one package, as Core when core.
func checkProbe(t *testing.T, src string, core bool) []diag.Diagnostic {
	t.Helper()
	f, pd := parse.Parse([]byte(strings.TrimLeft(src, "\n")), "probe.brava")
	if diag.HasErrors(pd) {
		t.Fatalf("parse: %v", pd)
	}
	pkg := parse.ProgramUnitPackage(f, "", "")
	cr := NewCheckResult()
	scope, ds := ResolveWithLoader(pkg, BuildUniverse(), cr, newIoLoader(t))
	if diag.HasErrors(ds) {
		t.Fatalf("resolve: %v", ds)
	}
	return CheckWithOptions(pkg, scope, cr, core)
}
