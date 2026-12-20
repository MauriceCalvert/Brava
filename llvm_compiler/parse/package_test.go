// package_test.go — tests for MergePackage (BRIEF 2026-10 §2).

package parse

import (
	"strings"
	"testing"
)

// mkPkgFile builds a *File whose single top-level decl is a *PackageDecl
// with the given name and three already-tagged decl slices. Used to keep
// merge tests independent of the parser. Post brief-17 stage 6 the
// per-zone slices are gone from PackageDecl; the helper now bundles
// all three buckets into the flat Decls/Visibilities representation.
func mkPkgFile(absPath, name string, public, internal, private []Node) *File {
	var decls []Node
	var vis []Visibility
	for _, d := range public {
		decls = append(decls, d)
		vis = append(vis, VisPublic)
	}
	for _, d := range internal {
		decls = append(decls, d)
		vis = append(vis, VisInternal)
	}
	for _, d := range private {
		decls = append(decls, d)
		vis = append(vis, VisPrivate)
	}
	pd := &PackageDecl{
		Name:         []Ident{{Name: name}},
		Decls:        decls,
		Visibilities: vis,
	}
	return &File{Name: absPath, Decls: []Node{pd}}
}

func TestMergePackageSingleFile(t *testing.T) {
	f := mkPkgFile("/x/Math.brava", "Math",
		[]Node{&FunctionDecl{Name: Ident{Name: "sqrt"}}},
		nil,
		[]Node{&FunctionDecl{Name: Ident{Name: "helper"}}},
	)
	pkg, err := MergePackage([]*File{f}, "/x", "Math")
	if err != nil {
		t.Fatalf("MergePackage: %v", err)
	}
	if pkg.Name != "Math" {
		t.Fatalf("Name=%q want Math", pkg.Name)
	}
	if len(pkg.Public) != 1 || len(pkg.Private) != 1 || len(pkg.Internal) != 0 {
		t.Fatalf("merged tables wrong: %d/%d/%d", len(pkg.Public), len(pkg.Internal), len(pkg.Private))
	}
	if pkg.Public[0].File != f {
		t.Fatalf("file provenance lost")
	}
}

func TestMergePackageTwoFilesSortsByPath(t *testing.T) {
	b := mkPkgFile("/x/Math/b.brava", "Math",
		[]Node{&FunctionDecl{Name: Ident{Name: "ln"}}}, nil, nil)
	a := mkPkgFile("/x/Math/a.brava", "Math",
		[]Node{&FunctionDecl{Name: Ident{Name: "abs"}}}, nil, nil)
	pkg, err := MergePackage([]*File{b, a}, "/x/Math", "Math")
	if err != nil {
		t.Fatalf("MergePackage: %v", err)
	}
	if len(pkg.Files) != 2 || pkg.Files[0] != a || pkg.Files[1] != b {
		t.Fatalf("files not sorted lexicographically")
	}
	if len(pkg.Public) != 2 {
		t.Fatalf("expected 2 public entries, got %d", len(pkg.Public))
	}
	first := pkg.Public[0].Decl.(*FunctionDecl).Name.Name
	if first != "abs" {
		t.Fatalf("merge order wrong: first=%q want abs", first)
	}
}

func TestMergePackageNameMismatch(t *testing.T) {
	a := mkPkgFile("/x/Math/a.brava", "Math", nil, nil, nil)
	b := mkPkgFile("/x/Math/b.brava", "Other", nil, nil, nil)
	_, err := MergePackage([]*File{a, b}, "/x/Math", "Math")
	if err == nil || !strings.Contains(err.Error(), "E_PACKAGE_NAME_MISMATCH") {
		t.Fatalf("expected E_PACKAGE_NAME_MISMATCH, got %v", err)
	}
}

func TestMergePackageDirectoryMismatch(t *testing.T) {
	a := mkPkgFile("/x/Math/a.brava", "Other", nil, nil, nil)
	_, err := MergePackage([]*File{a}, "/x/Math", "Math")
	if err == nil || !strings.Contains(err.Error(), "E_PACKAGE_DIRECTORY_MISMATCH") {
		t.Fatalf("expected E_PACKAGE_DIRECTORY_MISMATCH, got %v", err)
	}
}

func TestMergePackageLeafIsCaseSensitive(t *testing.T) {
	// R-12-DISK-6: a directory segment is spelt exactly as the package
	// identifier, case included. The runtime convention (CLAUDE.md) is
	// `package runtime` in `runtime/`, which matches exactly.
	a := mkPkgFile("/x/runtime/a.brava", "runtime",
		[]Node{&FunctionDecl{Name: Ident{Name: "alloc"}}}, nil, nil)
	if _, err := MergePackage([]*File{a}, "/x/runtime", "runtime"); err != nil {
		t.Fatalf("exact leaf match rejected: %v", err)
	}
	b := mkPkgFile("/x/runtime/a.brava", "Runtime", nil, nil, nil)
	_, err := MergePackage([]*File{b}, "/x/runtime", "runtime")
	if err == nil || !strings.Contains(err.Error(), "E_PACKAGE_DIRECTORY_MISMATCH") {
		t.Fatalf("case-only mismatch: expected E_PACKAGE_DIRECTORY_MISMATCH, got %v", err)
	}
}

func TestMergePackageDottedExpectedName(t *testing.T) {
	a := mkPkgFile("/r/Db/Spy/a.brava", "Spy", nil, nil, nil)
	a.Decls[0].(*PackageDecl).Name = []Ident{{Name: "Db"}, {Name: "Spy"}}
	if _, err := MergePackage([]*File{a}, "/r/Db/Spy", "Db.Spy"); err != nil {
		t.Fatalf("dotted match rejected: %v", err)
	}
	if _, err := MergePackage([]*File{a}, "/r/Db/Spy", "Other.Spy"); err == nil ||
		!strings.Contains(err.Error(), "E_PACKAGE_DIRECTORY_MISMATCH") {
		t.Fatalf("dotted mismatch: expected E_PACKAGE_DIRECTORY_MISMATCH, got %v", err)
	}
}

func TestMergePackageEmptyFilesRejected(t *testing.T) {
	_, err := MergePackage(nil, "/x", "Math")
	if err == nil {
		t.Fatal("expected error on empty file list")
	}
}

func TestVisibilityString(t *testing.T) {
	cases := map[Visibility]string{VisPublic: "public", VisInternal: "internal", VisPrivate: "private"}
	for v, want := range cases {
		if v.String() != want {
			t.Errorf("Visibility(%d).String()=%q want %q", v, v.String(), want)
		}
	}
}
