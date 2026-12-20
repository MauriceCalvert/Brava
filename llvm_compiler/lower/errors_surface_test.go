package lower

import (
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// Finding #265: LowerWithTargetErrors exposes the lowerer's accumulated
// diagnostics (l.errors) to the driver, which previously had no path to read
// them — every l.errorf fold compiled silently to zero/null. This test pins
// the new entry point's contract: it returns the SAME IR as the historical
// string-only Lower (the wrapper must drop nothing) and surfaces a
// diagnostics slice (empty for a clean program). The non-empty side of the
// accumulator is covered by TestLowerCallUnknown (errorf -> l.errors) and the
// driver's TestLowerWarningLinesFormat (l.errors -> W_LOWER stderr); a test
// that relied on a perpetually-broken fold would rot as the ramp fixes them.
func parseCheckPkg(t *testing.T, src string) (*parse.Package, *check.CheckResult) {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors: %s", diag.Report(pdiags, []byte(src)))
	}
	cr := check.NewCheckResult()
	pkg, rdiags := check.Resolve(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors: %s", diag.Report(rdiags, nil))
	}
	if cdiags := check.Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr); diag.HasErrors(cdiags) {
		t.Fatalf("check errors: %s", diag.Report(cdiags, nil))
	}
	return parse.ProgramUnitPackage(f, "", "t"), cr
}

func TestLowerWithTargetErrorsContract(t *testing.T) {
	const src = "function add(x: Integer, y: Integer) return Integer is\n\n    return x + y\nend add\n"
	pkg, cr := parseCheckPkg(t, src)

	ir, errs := LowerWithTargetErrors(pkg, cr, nil, "")
	if len(errs) != 0 {
		t.Fatalf("clean program should surface no lowering diagnostics, got %v", errs)
	}

	// The string-only Lower wrapper must produce byte-identical IR — it is
	// LowerWithTargetErrors with the diagnostics discarded, nothing more.
	pkg2, cr2 := parseCheckPkg(t, src)
	if want := Lower(pkg2, cr2); ir != want {
		t.Fatalf("LowerWithTargetErrors IR diverged from Lower:\n--- Errors variant ---\n%s\n--- Lower ---\n%s", ir, want)
	}
}
