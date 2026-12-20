package check

import (
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// runPublicVariableCheck parses src, resolves it, runs Check, and
// returns the diagnostic list. Mirrors runRecursionCheck (brief 52);
// the source is expected to be a single-file program-unit input
// whose top-level declaration is a `package … is … end` block — the
// parser accepts that shape as a top-level PackageDecl in a
// program-unit file, which is what checkPublicVariable walks.
func runPublicVariableCheck(t *testing.T, src string) []diag.Diagnostic {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	cr := NewCheckResult()
	pkg, rdiags := Resolve(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), cr)
	if diag.HasErrors(rdiags) {
		t.Fatalf("resolve: %v", rdiags)
	}
	return Check(parse.ProgramUnitPackage(f, "", ""), pkg, cr)
}

// TestPublicVariableInPublicZone is the canonical case for
// R-12-PUBCONT-2: a lowercase-named slot in a package's public zone
// is a variable (R-12-PUBCONT-1's UPPERCASE rule for constants) and
// must fire E_PUBLIC_VARIABLE.
func TestPublicVariableInPublicZone(t *testing.T) {
	src := `package P is
public
    x: Integer = 0
end P
`
	ds := runPublicVariableCheck(t, src)
	if !hasDiagCode(ds, "E_PUBLIC_VARIABLE", "may not contain variable") {
		t.Fatalf("expected E_PUBLIC_VARIABLE on public-zone lowercase slot; got %v", ds)
	}
}

// TestPublicVariableInInternalZone covers the internal-zone arm of
// R-12-PUBCONT-2: an Initial_capital_snake-named slot (also not a
// constant by Brava convention) in the internal zone is equally
// forbidden. Spec §12.3: "public and internal zones may not contain
// variables".
func TestPublicVariableInInternalZone(t *testing.T) {
	src := `package P is
internal
    HelperValue: Integer = 0
end P
`
	ds := runPublicVariableCheck(t, src)
	if !hasDiagCode(ds, "E_PUBLIC_VARIABLE", "may not contain variable") {
		t.Fatalf("expected E_PUBLIC_VARIABLE on internal-zone Initial_capital slot; got %v", ds)
	}
}

// TestPublicVariableInPrivateZone is the negative control: a
// lowercase-named slot in the private zone is NOT a R-12-PUBCONT-2
// violation (the spec text explicitly scopes the restriction to
// public and internal). Pass must remain silent.
func TestPublicVariableInPrivateZone(t *testing.T) {
	src := `package P is
private
    z: Integer = 0
end P
`
	ds := runPublicVariableCheck(t, src)
	for _, d := range ds {
		if d.Code == "E_PUBLIC_VARIABLE" {
			t.Fatalf("unexpected E_PUBLIC_VARIABLE on private-zone slot: %v", d)
		}
	}
}

// TestConstDeclInPublicZone confirms that an UPPERCASE_SNAKE-named
// ConstDecl in the public zone — the form R-12-PUBCONT-1 explicitly
// permits — does NOT fire E_PUBLIC_VARIABLE. The pass's
// classifyIdent(name) == classUpper filter distinguishes constants
// (UPPERCASE_SNAKE) from variables.
func TestConstDeclInPublicZone(t *testing.T) {
	src := `package P is
public
    PI_OVER_2: Integer = 3
end P
`
	ds := runPublicVariableCheck(t, src)
	for _, d := range ds {
		if d.Code == "E_PUBLIC_VARIABLE" {
			t.Fatalf("unexpected E_PUBLIC_VARIABLE on UPPERCASE_SNAKE public-zone constant: %v", d)
		}
	}
}

// TestPublicVariableInProgramUnit confirms that a program-unit
// top-level lowercase slot (no PackageDecl wrapper, no zones) does
// NOT fire E_PUBLIC_VARIABLE. §12.3 R-12-PUBCONT-2 is scoped to
// packages — program-unit top-level slots play a different role and
// are outside the rule. The new pass walks only *parse.PackageDecl
// members, so a program-unit file with bare top-level slots is
// correctly ignored.
func TestPublicVariableInProgramUnit(t *testing.T) {
	src := `CONST_X: Integer = 0
CONST_Y: Integer = 1

function main() require none ensure none is
end main
`
	ds := runPublicVariableCheck(t, src)
	for _, d := range ds {
		if d.Code == "E_PUBLIC_VARIABLE" {
			t.Fatalf("unexpected E_PUBLIC_VARIABLE on program-unit top-level slot: %v", d)
		}
	}
}
