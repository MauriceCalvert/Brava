// Tests for brief 51 / finding #42 gap A — group field defaults at
// construction.
//
// Stage 2 covers the groupLayout extension: preregisterGroup /
// preregisterClass populate the new fieldDefaults slot from the AST
// `*parse.GroupDecl.Fields[i].Default` (resp. `*parse.ClassDecl
// .Private` TypedVarDecl.Init) rather than the CheckResult TypeInfo,
// which strips AST default expressions.
//
// Stage 3 covers the constructor application: lowerConstructor's fast
// path writes each declared default into any omitted slot, producing
// IR that matches a fully-supplied constructor for the defaulted
// columns. Tests inspect the emitted IR string from compileSource.

package lower

import (
	"bravac/check"
	"bravac/diag"
	"bravac/lower/ir"
	"bravac/parse"
	"strings"
	"testing"
)

// lowererForSource parses, resolves, checks, and runs the
// preregisterDecl pass on the given source. The returned lowerer has
// groupLayouts (including the new fieldDefaults slot from brief 51)
// populated for inspection. Mirrors the early stages of
// LowerWithExterns minus body lowering and string table emission.
func lowererForSource(t *testing.T, src string) *lowerer {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse errors:\n%s", diag.Report(pdiags, []byte(src)))
	}
	cr := check.NewCheckResult()
	pkg := parse.ProgramUnitPackage(f, "", "")
	pkgScope, rdiags := check.Resolve(pkg, check.BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve errors:\n%s", diag.Report(rdiags, []byte(src)))
	}
	cdiags := check.Check(pkg, pkgScope, cr)
	if diag.HasErrors(cdiags) {
		t.Fatalf("check errors:\n%s", diag.Report(cdiags, []byte(src)))
	}
	moduleName := pkg.DirPath
	if pkg.IsProgramUnit && len(pkg.Files) > 0 {
		moduleName = pkg.Files[0].Name
	}
	m := ir.NewModule(moduleName)
	l := &lowerer{
		cr:              cr,
		b:               ir.NewBuilder(m),
		knownFuncs:      make(map[string]funcEntry),
		funcByDecl:      make(map[*parse.FunctionDecl]funcEntry),
		declaredExterns: make(map[string]bool),
		groupLayouts:    make(map[string]groupLayout),
		variantLayouts:  make(map[string]variantLayout),
		stringIdx:       make(map[string]int),
	}
	l.walkPackage(pkg, (*lowerer).preregisterDecl)
	return l
}

// TestGroupLayoutDefaults — preregisterGroup must populate
// fieldDefaults from the AST for any field with `= <expr>`.
func TestGroupLayoutDefaults(t *testing.T) {
	src := `type Year is 1900..2100
type Month is 1..12
type Day is 1..31

group Date is
    year: Year
    month: Month = 1
    day: Day = 1
end Date

function main() require none ensure none is

end main
`
	l := lowererForSource(t, src)
	gl, ok := l.groupLayouts["Date"]
	if !ok {
		t.Fatalf("Date layout not registered")
	}
	if len(gl.fieldDefaults) != 3 {
		t.Fatalf("fieldDefaults length: got %d want 3", len(gl.fieldDefaults))
	}
	if gl.fieldDefaults[0] != nil {
		t.Errorf("year field has unexpected default: %T", gl.fieldDefaults[0])
	}
	if gl.fieldDefaults[1] == nil {
		t.Errorf("month field default missing")
	}
	if gl.fieldDefaults[2] == nil {
		t.Errorf("day field default missing")
	}
	// Confirm the default expressions are integer literals 1.
	for i := 1; i <= 2; i++ {
		if gl.fieldDefaults[i] == nil {
			continue
		}
		lit, ok := gl.fieldDefaults[i].(*parse.IntLiteral)
		if !ok {
			t.Errorf("field %d default not *parse.IntLiteral: %T", i, gl.fieldDefaults[i])
			continue
		}
		if lit.Text != "1" {
			t.Errorf("field %d default literal: got %q want \"1\"", i, lit.Text)
		}
	}
}

// TestGroupLayoutNoDefaults — a group with no defaults must populate
// fieldDefaults with all-nil entries (parallel to fieldNames so the
// constructor loop can index without bounds checks).
func TestGroupLayoutNoDefaults(t *testing.T) {
	src := `type Num is -(2 ** 63) .. 2 ** 63 - 1
group Point is
    field_x: Num
    field_y: Num
end Point

function main() require none ensure none is

end main
`
	l := lowererForSource(t, src)
	gl, ok := l.groupLayouts["Point"]
	if !ok {
		t.Fatalf("Point layout not registered")
	}
	if len(gl.fieldDefaults) != 2 {
		t.Fatalf("fieldDefaults length: got %d want 2", len(gl.fieldDefaults))
	}
	for i, d := range gl.fieldDefaults {
		if d != nil {
			t.Errorf("field %d unexpected non-nil default %T", i, d)
		}
	}
}

// ----------------------------------------------------------------------
// Stage 3 — lowerConstructor default-application tests
// ----------------------------------------------------------------------

// TestLowerConstructorAppliesDefault — Date(year=2025) on a group
// with month/day defaults must emit a store of the default
// expression to slots 1 and 2 in addition to the supplied year
// store at slot 0. Without the stage-3 wiring the loop runs over
// x.Args only and slots 1/2 read garbage memory.
func TestLowerConstructorAppliesDefault(t *testing.T) {
	src := `type Year is 1900..2100
type Month is 1..12
type Day is 1..31

group Date is
    year: Year
    month: Month = 1
    day: Day = 1
end Date

function main() require none ensure none is
    value_a: Date = Date(year = 2025)
end main
`
	out := compileSource(t, src)
	if !strings.Contains(out, "store i64 2025, ptr") {
		t.Errorf("missing year=2025 store:\n%s", out)
	}
	// Three i64 stores expected: year supplied + month default + day
	// default. Count `store i64 ` lines (trailing space rules out
	// `store i64*` style).
	storeCount := strings.Count(out, "store i64 ")
	if storeCount < 3 {
		t.Errorf("expected >=3 i64 stores (year + month default + day default), got %d:\n%s",
			storeCount, out)
	}
	// Defaults are integer literal 1 — two such stores expected
	// (month and day each get one).
	defaultStores := strings.Count(out, "store i64 1, ptr")
	if defaultStores < 2 {
		t.Errorf("expected >=2 default `store i64 1` lines for month/day, got %d:\n%s",
			defaultStores, out)
	}
}
