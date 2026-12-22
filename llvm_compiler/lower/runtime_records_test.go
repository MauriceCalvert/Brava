package lower

import (
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// stdlibLowerErrors checks and lowers src as a standard-library unit and
// returns the lowering diagnostics.
func stdlibLowerErrors(t *testing.T, src string) []string {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors: %s", diag.Report(pdiags, []byte(src)))
	}
	cr := check.NewCheckResult()
	unit := parse.ProgramUnitPackage(f, "", "")
	pkg, rdiags := check.Resolve(unit, check.BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors: %s", diag.Report(rdiags, []byte(src)))
	}
	if cdiags := check.CheckWithOptions(unit, pkg, cr, true); diag.HasErrors(cdiags) {
		t.Fatalf("check errors: %s", diag.Report(cdiags, []byte(src)))
	}
	_, errs := LowerWithTargetErrors(parse.ProgramUnitPackage(f, "", "t"), cr, nil, "")
	return errs
}

func wantError(t *testing.T, errs []string, want string) {
	t.Helper()
	for _, e := range errs {
		if strings.Contains(e, want) {
			return
		}
	}
	t.Errorf("no lowering error containing %q in %q", want, errs)
}

// TestRuntimeBoundaryRecordNeedsEntry: a group a standard-library `is
// external` function takes without an entry in runtimeRecords is refused
// with the type, the function and the cell's offsets named (BL-4: a cell
// layout change must not silently move a field the runtime reads at a fixed
// offset).
func TestRuntimeBoundaryRecordNeedsEntry(t *testing.T) {
	const src = `group Unlisted is
        flag: Boolean
        size: Count
end Unlisted

function take(u: Unlisted) return Count
    require none ensure none is external "" "brava_rt_take"
`
	errs := stdlibLowerErrors(t, src)
	wantError(t, errs, "group Unlisted over `is external`")
	wantError(t, errs, "no entry in lower.runtimeRecords")
	wantError(t, errs, "size@0/8 flag@8/1") // the cell: decreasing alignment
}

// TestRuntimeBoundaryOffsetsAgree: the table's offsets for the records the
// runtime builds are the cell layout's, field by field, on the declarations
// the standard library has (DosOutcome; OsName has one field at offset 0, which the runtime's load_ptr reads).
func TestRuntimeBoundaryOffsetsAgree(t *testing.T) {
	const src = `group DosOutcome is
        status: Count
        code: Count
        exit_code: Count
        stdout: Count
        stderr: Count
end DosOutcome

function take(u: DosOutcome) return Count
    require none ensure none is external "" "brava_rt_take"
`
	if errs := stdlibLowerErrors(t, src); len(errs) != 0 {
		t.Errorf("DosOutcome as the runtime builds it: %v", errs)
	}
	// A narrower field moves every later offset: the entry no longer agrees.
	const narrow = `type Small is 0..5

group DosOutcome is
        status: Small
        code: Count
        exit_code: Count
        stdout: Count
        stderr: Count
end DosOutcome

function take(u: DosOutcome) return Count
    require none ensure none is external "" "brava_rt_take"
`
	errs := stdlibLowerErrors(t, narrow)
	wantError(t, errs, "the runtime (Runtime/RtDos dos_outcome) uses offset 0 for DosOutcome.status")
}

// TestRuntimeBoundaryOpaqueHandleGainsField: a handle listed as opaque
// that declares a field is refused.
func TestRuntimeBoundaryOpaqueHandleGainsField(t *testing.T) {
	const src = `group CancelToken is
        reason: Count
end CancelToken

function take(u: CancelToken) return Count
    require none ensure none is external "" "brava_rt_take"
`
	wantError(t, stdlibLowerErrors(t, src), "listed in lower.runtimeRecords as an opaque handle")
}
