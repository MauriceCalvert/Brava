package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"bravac/check"
)

// R-12-DISK-* unit coverage for the root set (roots.go). The fixture
// corpus (verification/tests/core/12_packages/R-12-DISK-*) covers the
// same rules end to end.

func rootsTestCtx(t *testing.T, stdlib string, libs ...string) *compileContext {
	t.Helper()
	return &compileContext{
		stdlibPath:    stdlib,
		flags:         flags{extraStdlibPaths: libs},
		compiledFiles: map[string]*compiledFile{},
		inProgress:    map[string]bool{},
	}
}

func mkPkgDir(t *testing.T, dir, file, src string) {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(dir, file), src)
}

func loadErrCode(t *testing.T, err error) string {
	t.Helper()
	le, ok := err.(*check.LoadError)
	if !ok {
		t.Fatalf("expected *check.LoadError, got %T %v", err, err)
	}
	return le.Code
}

func TestRootSetTwoRootsAmbiguous(t *testing.T) {
	dir := t.TempDir()
	a, b := filepath.Join(dir, "a"), filepath.Join(dir, "b")
	mkPkgDir(t, filepath.Join(a, "Alpha"), "alpha.brava", "package Alpha is\npublic\nend Alpha\n")
	mkPkgDir(t, filepath.Join(b, "Alpha"), "alpha.brava", "package Alpha is\npublic\nend Alpha\n")
	ctx := rootsTestCtx(t, filepath.Join(dir, "std"), a, b)
	rs := ctx.rootSet()
	if rs.err == nil || !strings.HasPrefix(rs.err.Error(), "E_PACKAGE_AMBIGUOUS") {
		t.Fatalf("R-12-DISK-9: expected E_PACKAGE_AMBIGUOUS, got %v", rs.err)
	}
	if !strings.Contains(rs.err.Error(), a) || !strings.Contains(rs.err.Error(), b) {
		t.Errorf("diagnostic must name both roots: %v", rs.err)
	}
}

func TestRootSetUserRootCannotShadowStdlib(t *testing.T) {
	dir := t.TempDir()
	std, lib := filepath.Join(dir, "std"), filepath.Join(dir, "lib")
	mkPkgDir(t, filepath.Join(std, "Math"), "math.brava", "package Math is\npublic\nend Math\n")
	mkPkgDir(t, filepath.Join(lib, "Math"), "math.brava", "package Math is\npublic\nend Math\n")
	rs := rootsTestCtx(t, std, lib).rootSet()
	if rs.err == nil || !strings.HasPrefix(rs.err.Error(), "E_PACKAGE_AMBIGUOUS") {
		t.Fatalf("R-12-DISK-9: expected E_PACKAGE_AMBIGUOUS, got %v", rs.err)
	}
}

func TestRootSetSealedSubtree(t *testing.T) {
	dir := t.TempDir()
	a, b := filepath.Join(dir, "a"), filepath.Join(dir, "b")
	mkPkgDir(t, filepath.Join(a, "Db"), "db.brava", "package Db is\npublic\nend Db\n")
	mkPkgDir(t, filepath.Join(b, "Db", "Spy"), "spy.brava", "package Db.Spy is\npublic\nend Db.Spy\n")
	rs := rootsTestCtx(t, filepath.Join(dir, "std"), a, b).rootSet()
	if rs.err == nil || !strings.HasPrefix(rs.err.Error(), "E_PACKAGE_AMBIGUOUS") {
		t.Fatalf("R-12-DISK-10: expected E_PACKAGE_AMBIGUOUS, got %v", rs.err)
	}
}

func TestRootSetPackageFileInLibraryRoot(t *testing.T) {
	dir := t.TempDir()
	lib := filepath.Join(dir, "lib")
	if err := os.MkdirAll(lib, 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(lib, "alpha.brava"), "package Alpha is\npublic\nend Alpha\n")
	rs := rootsTestCtx(t, filepath.Join(dir, "std"), lib).rootSet()
	if rs.err == nil || !strings.HasPrefix(rs.err.Error(), "E_PACKAGE_DIRECTORY_MISMATCH") {
		t.Fatalf("R-12-DISK-8: expected E_PACKAGE_DIRECTORY_MISMATCH, got %v", rs.err)
	}
}

func TestLoaderCaseOnlyDirectoryMismatch(t *testing.T) {
	dir := t.TempDir()
	lib := filepath.Join(dir, "lib")
	mkPkgDir(t, filepath.Join(lib, "ALPHA"), "alpha.brava", "package Alpha is\npublic\nend Alpha\n")
	l := &driverLoader{ctx: rootsTestCtx(t, filepath.Join(dir, "std"), lib)}
	_, err := l.LoadPackage([]string{"Alpha"})
	if code := loadErrCode(t, err); code != "E_PACKAGE_DIRECTORY_MISMATCH" {
		t.Fatalf("R-12-DISK-6: expected E_PACKAGE_DIRECTORY_MISMATCH, got %s (%v)", code, err)
	}
}

func TestLoaderHierarchicalNotFound(t *testing.T) {
	dir := t.TempDir()
	lib := filepath.Join(dir, "lib")
	mkPkgDir(t, filepath.Join(lib, "Geo"), "geo.brava", "package Geo is\npublic\nend Geo\n")
	l := &driverLoader{ctx: rootsTestCtx(t, filepath.Join(dir, "std"), lib)}
	_, err := l.LoadPackage([]string{"Geo", "Trig"})
	if code := loadErrCode(t, err); code != "E_USE_NOT_FOUND" {
		t.Fatalf("R-12-HIER-4: expected E_USE_NOT_FOUND for missing Geo/Trig/, got %s (%v)", code, err)
	}
}

func TestSourceFileNames(t *testing.T) {
	ok := []string{"/p/alpha.brava", "/p/a_b2.brava"}
	if err := checkSourceFileNames("/p", ok); err != nil {
		t.Fatalf("lower_snake names rejected: %v", err)
	}
	for _, bad := range []string{"/p/Alpha.brava", "/p/alpha-main.brava", "/p/2alpha.brava", "/p/_a.brava"} {
		err := checkSourceFileNames("/p", []string{bad})
		if err == nil || !strings.HasPrefix(err.Error(), "E_SOURCE_FILE_NAME") {
			t.Errorf("R-12-DISK-7: %s: expected E_SOURCE_FILE_NAME, got %v", bad, err)
		}
	}
}
