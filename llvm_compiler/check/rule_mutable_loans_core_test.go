package check

import (
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// TestCoreHeldToReadAfterPanic: a Core package (checked with isStdlib) is
// held to R-00-MUTABLE-20 as user code is (finding #3470): a binding lent in
// a `try` inside a loop and left dead by the handler is re-lent in the next
// round.
func TestCoreHeldToReadAfterPanic(t *testing.T) {
	src := `type ProbeSmall is 0..255

function probe_bump(mutable nn: ProbeSmall) require none ensure none is
    nn = 1
    panic "probe"
end probe_bump

function probe_loop() require none ensure none is
    mutable kk: ProbeSmall = 0
    for _ in 1..3
        try
            probe_bump(mutable kk)
        when panic(e)
            zz: ProbeSmall = 1
        end try
    end for
    kk = 0
end probe_loop

function main() require none ensure none is
    probe_loop()
end main
`
	for _, core := range []bool{false, true} {
		f, pd := parse.Parse([]byte(src), "probe.brava")
		if diag.HasErrors(pd) {
			t.Fatalf("parse: %v", pd)
		}
		pkg := parse.ProgramUnitPackage(f, "", "")
		cr := NewCheckResult()
		scope, ds := ResolveWithLoader(pkg, BuildUniverse(), cr, newIoLoader(t))
		if diag.HasErrors(ds) {
			t.Fatalf("resolve: %v", ds)
		}
		ds = CheckWithOptions(pkg, scope, cr, core)
		found := false
		for _, d := range ds {
			found = found || strings.Contains(d.Code, "E_MUTABLE_READ_AFTER_PANIC")
		}
		if !found {
			t.Errorf("core=%v: the re-lend after a caught panic is accepted: %v", core, ds)
		}
	}
}
