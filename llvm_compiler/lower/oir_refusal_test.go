package lower

import (
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// A function the OIR refuses is a compile error the driver reports
// (E_LOWER), never a crash of the compiler (finding #1275): the refusal
// comes back as the unit's diagnostic, with no module.
func TestRefusalIsDiagnostic(t *testing.T) {
	src := `type Wv is 0 .. 2 ** 100
function gen() yield Wv require none ensure none is
    yield from Wv'range
end gen
function main() require none ensure none is
    for v in gen()
        _ = v
    end for
end main
`
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors:\n%s", diag.Report(pdiags, []byte(src)))
	}
	cr := check.NewCheckResult()
	pkg, rdiags := check.ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr, ioTestLoader(t))
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors:\n%s", diag.Report(rdiags, []byte(src)))
	}
	if cd := check.CheckWithOptions(parse.ProgramUnitPackage(f, "", ""), pkg, cr, false); diag.HasErrors(cd) {
		t.Fatalf("check errors:\n%s", diag.Report(cd, []byte(src)))
	}
	out, errs := LowerWithOptions(parse.ProgramUnitPackage(f, "", "t"), cr, nil, "", Options{})
	if out != "" || len(errs) != 1 || !strings.Contains(errs[0], "gen is outside the OIR") {
		t.Fatalf("want no module and the refusal of gen as the diagnostic, got %d bytes and %q", len(out), errs)
	}
}
