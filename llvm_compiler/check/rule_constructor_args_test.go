package check

import (
	"strings"
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// runConstructorArgsCheck parses src, resolves it, runs Check, and
// returns the diagnostic list. Used by the brief-50 unit tests.
func runConstructorArgsCheck(t *testing.T, src string) []diag.Diagnostic {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkg, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr, newIoLoader(t))
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	return Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
}

// hasDiagCode returns true when any diagnostic in ds has code, and the
// message contains substr (or substr == "").
func hasDiagCode(ds []diag.Diagnostic, code, substr string) bool {
	for _, d := range ds {
		if d.Code == code && (substr == "" || strings.Contains(d.Message, substr)) {
			return true
		}
	}
	return false
}

// TestConstructorArgWrongType exercises the type-mismatch arm of
// rule_constructor_args.go: a Boolean argument supplied where a
// String field is declared must fire E_TYPE.
func TestConstructorArgWrongType(t *testing.T) {
	src := `group Manifest is
    entries: String
end Manifest

function main() require none ensure none is
    value_m: Manifest = Manifest(entries = TRUE)
end main
`
	ds := runConstructorArgsCheck(t, src)
	if !hasDiagCode(ds, "E_TYPE", "expects String") {
		t.Fatalf("expected E_TYPE on Boolean-for-String mismatch; got %v", ds)
	}
}

// TestConstructorArgUnknownField exercises the unknown-field-name
// arm: a named arg whose name is not in the declared field list must
// fire E_TYPE.
func TestConstructorArgUnknownField(t *testing.T) {
	src := `group Manifest is
    entries: String
end Manifest

function main() require none ensure none is
    value_m: Manifest = Manifest(entries = "", bogus_field = TRUE)
end main
`
	ds := runConstructorArgsCheck(t, src)
	if !hasDiagCode(ds, "E_TYPE", "not declared") {
		t.Fatalf("expected E_TYPE on unknown field name; got %v", ds)
	}
}

// TestConstructorArgVariantWrongType covers a union-variant
// constructor with a wrong-typed argument: the variant's declared
// field must drive the type check.
func TestConstructorArgVariantWrongType(t *testing.T) {
	src := `type Command is (Quit, Run(name: String))

function main() require none ensure none is
    value_c: Command = Run(name = TRUE)
end main
`
	ds := runConstructorArgsCheck(t, src)
	if !hasDiagCode(ds, "E_TYPE", "expects String") {
		t.Fatalf("expected E_TYPE on variant ctor field mismatch; got %v", ds)
	}
}

// TestConstructorArgPositionalBindsByIndex confirms that the pass
// validates positional arguments by binding them to the corresponding
// declared field's type, not just by name.
func TestConstructorArgPositionalBindsByIndex(t *testing.T) {
	src := `group Pair is
    field_a: Integer
    field_b: String
end Pair

function main() require none ensure none is
    value_p: Pair = Pair(1, TRUE)
end main
`
	ds := runConstructorArgsCheck(t, src)
	if !hasDiagCode(ds, "E_TYPE", "expects String") {
		t.Fatalf("expected E_TYPE on positional ctor field-2 mismatch; got %v", ds)
	}
}

// TestConstructorArgValidGroupConstruction is a regression check that
// a correctly-typed group constructor does NOT fire spurious E_TYPE
// diagnostics. Brief-50 risk: false positives on the existing corpus.
func TestConstructorArgValidGroupConstruction(t *testing.T) {
	src := `group Pair is
    field_a: Integer
    field_b: String
end Pair

function main() require none ensure none is
    value_p: Pair = Pair(field_a = 1, field_b = "x")
    value_q: Pair = Pair(2, "y")
end main
`
	ds := runConstructorArgsCheck(t, src)
	for _, d := range ds {
		if d.Code == "E_TYPE" {
			t.Fatalf("unexpected E_TYPE on valid construction: %v", d)
		}
	}
}

// TestConstInitNestedImpureCall covers the brief-50 stage 3 recursive
// CTE-purity walk: an impure function call inside a package-level
// constant's initialiser tree (as a constructor arg, not the
// top-level CallExpr) must fire E_TYPE.
func TestConstInitNestedImpureCall(t *testing.T) {
	src := `use Io
group Box is
    label: String
end Box

function compute_label() return String is

    Io.print_line("io")
    return "X"
end compute_label

BOX: Box = Box(label = compute_label())

function main() require none ensure none is
end main
`
	ds := runConstructorArgsCheck(t, src)
	if !hasDiagCode(ds, "E_TYPE", "impure function") {
		t.Fatalf("expected E_TYPE on nested impure call; got %v", ds)
	}
}

// TestConstInitTypeMismatchesDecl covers the brief-50 sub-task: the
// declared type vs initialiser-type check for package-level
// constants (`MANIFEST: Manifest = TRUE` shape).
func TestConstInitTypeMismatchesDecl(t *testing.T) {
	src := `group Box is
    label: String
end Box

BOX: Box = TRUE

function main() require none ensure none is
end main
`
	ds := runConstructorArgsCheck(t, src)
	if !hasDiagCode(ds, "E_TYPE", "declared as Box") {
		t.Fatalf("expected E_TYPE on const init type mismatch; got %v", ds)
	}
}
