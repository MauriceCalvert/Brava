package lower

import (
	"regexp"
	"strings"
	"testing"

	"bravac/check"
	"bravac/diag"
	"bravac/parse"
)

// compileSteadySource lowers src as the program of a manifest that selects
// memory_discipline = Static(steady_state_function = steady).
func compileSteadySource(t *testing.T, src, steady string) string {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors:\n%s", diag.Report(pdiags, []byte(src)))
	}
	cr := check.NewCheckResult()
	cr.SteadyStateFunction = steady
	pkg, rdiags := check.ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), check.BuildUniverse(), cr, ioTestLoader(t))
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors:\n%s", diag.Report(rdiags, []byte(src)))
	}
	if cdiags := check.CheckWithOptions(parse.ProgramUnitPackage(f, "", ""), pkg, cr, false); diag.HasErrors(cdiags) {
		t.Fatalf("check errors:\n%s", diag.Report(cdiags, []byte(src)))
	}
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("lowering panicked: %v", r)
		}
	}()
	return Lower(parse.ProgramUnitPackage(f, "", "t"), cr)
}

const freezeProgram = `
type Count5 is 0..1000

function steady(n: Count5) return Count5 require none ensure none is
    return n
end steady

function other(n: Count5) return Count5 require none ensure none is
    return n
end other

function main() require none ensure none is
    first: Count5 = other(3)
    second: Count5 = steady(first)
end main
`

var (
	freezeEnterRe = regexp.MustCompile(`call [a-z0-9]+ @brava_rt_freeze_enter(?:\.nr)?\(\)`)
	freezeLeaveRe = regexp.MustCompile(`call [a-z0-9]+ @brava_rt_freeze_leave(?:\.nr)?\(\)`)
)

// R-14-NOALLOC-10: `main` brackets its call of the steady-state function with
// the freeze's enter and leave, and no other call. (The two are `.nr` calls
// when the runtime's facts say they raise nothing, plain calls otherwise.)
func TestFreezeBracketsTheSteadyStateCall(t *testing.T) {
	ir := compileSteadySource(t, freezeProgram, "steady")
	enter := freezeEnterRe.FindAllStringIndex(ir, -1)
	leave := freezeLeaveRe.FindAllStringIndex(ir, -1)
	if len(enter) != 1 || len(leave) != 1 {
		t.Fatalf("want one enter and one leave, got %d and %d", len(enter), len(leave))
	}
	if enter[0][0] > leave[0][0] {
		t.Fatalf("the leave comes before the enter")
	}
	between := ir[enter[0][0]:leave[0][0]]
	if !strings.Contains(between, "@brava_steady") {
		t.Errorf("the steady-state call is not between the freeze calls:\n%s", between)
	}
	if strings.Contains(between, "@brava_other") {
		t.Errorf("another call is inside the freeze:\n%s", between)
	}
}

// A program of the elastic mode has no freeze calls, nor has a program whose
// manifest names no steady-state function.
func TestFreezeAbsentWithoutStaticDiscipline(t *testing.T) {
	ir := compileSource(t, freezeProgram)
	if strings.Contains(ir, "brava_rt_freeze_enter") || strings.Contains(ir, "brava_rt_freeze_leave") {
		t.Errorf("an Unrestricted program calls the freeze")
	}
}
