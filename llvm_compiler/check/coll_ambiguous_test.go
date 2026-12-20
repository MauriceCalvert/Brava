package check

import (
	"testing"

	"bravac/diag"
	"bravac/parse"
)

// pathLoader returns a distinct symbol set per use path, so two
// imports can export the same name from different declarations.
type pathLoader map[string]map[string][]*Symbol

func (l pathLoader) LoadPackage(path []string) (map[string][]*Symbol, error) {
	return l[joinPath(path)], nil
}

func tickSym(decl parse.Node) []*Symbol {
	return []*Symbol{{Name: "Tick", Kind: SymType, Visibility: Public, Decl: decl, Type: &TypeInfo{Kind: TkRange}}}
}

func resolveWith(t *testing.T, src string, loader PackageLoader) []diag.Diagnostic {
	t.Helper()
	f, pdiags := parse.Parse([]byte(src), "t.brava")
	if diag.HasErrors(pdiags) {
		t.Fatalf("parse: %v", pdiags)
	}
	_, rdiags := ResolveWithLoader(parse.ProgramUnitPackage(f, "", ""), BuildUniverse(), NewCheckResult(), loader)
	return rdiags
}

func hasCode(ds []diag.Diagnostic, code string) bool {
	for _, d := range ds {
		if d.Code == code {
			return true
		}
	}
	return false
}

// R-12-COLL-2: two imports exporting the same name are two hits.
func TestCollTwoImportsAmbiguous(t *testing.T) {
	declA, declB := &parse.TypeDecl{}, &parse.TypeDecl{}
	l := pathLoader{"Alpha": {"Tick": tickSym(declA)}, "Beta": {"Tick": tickSym(declB)}}
	ds := resolveWith(t, "use Alpha\nuse Beta\nfunction main() is\n    t: Tick = 5\nend main\n", l)
	if !hasCode(ds, "E_NAME_AMBIGUOUS") {
		t.Fatalf("want E_NAME_AMBIGUOUS, got %v", ds)
	}
}

// The same entity reached through two imports is one hit.
func TestCollSameEntityTwiceIsOneHit(t *testing.T) {
	decl := &parse.TypeDecl{}
	l := pathLoader{"Alpha": {"Tick": tickSym(decl)}, "Beta": {"Tick": tickSym(decl)}}
	ds := resolveWith(t, "use Alpha\nuse Beta\nfunction main() is\n    t: Tick = 5\nend main\n", l)
	if hasCode(ds, "E_NAME_AMBIGUOUS") {
		t.Fatalf("one entity via two imports must not be ambiguous: %v", ds)
	}
}

// R-12-COLL-2: an own declaration does not shadow an import.
func TestCollOwnDeclVersusImport(t *testing.T) {
	l := pathLoader{"Alpha": {"Tick": tickSym(&parse.TypeDecl{})}}
	ds := resolveWith(t, "use Alpha\ntype Tick is 0..50\nfunction main() is\n    t: Tick = 5\nend main\n", l)
	if !hasCode(ds, "E_NAME_AMBIGUOUS") {
		t.Fatalf("want E_NAME_AMBIGUOUS, got %v", ds)
	}
}
