package main

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// Source roots and disk layout (§12.11.7, R-12-DISK-6..10, R-12-HIER-4).
//
// The roots of a build are a set, not a search path (R-12-DISK-9): the
// program's source root (the directory of the entry-point file), the
// standard library's root, and each library root (`--stdlib-path`,
// standing in for the manifest's `roots` field until R-14-MANIFEST-18
// lands). The top-level package names they supply must be disjoint, and
// a package and all its descendants come from the one root that holds
// its first segment's directory (R-12-DISK-10). A package is a
// directory whose path from its root, dot-separated, is its name
// (R-12-HIER-4); every segment is spelt exactly (R-12-DISK-6); files in
// a package directory are lower_snake (R-12-DISK-7); and a root holds
// no package file directly (R-12-DISK-8).

type rootKind int

const (
	rootProgram rootKind = iota
	rootLibrary
	rootStdlib
)

func (k rootKind) String() string {
	switch k {
	case rootProgram:
		return "program source root"
	case rootStdlib:
		return "standard library root"
	}
	return "library root"
}

// buildRoot is one member of the build's root set.
type buildRoot struct {
	path string
	kind rootKind
	// names maps each top-level package name this root supplies,
	// spelt exactly, to the directory that supplies it.
	names map[string]string
}

// rootSet is the build's root set and the index R-12-DISK-9/-10 check.
type rootSet struct {
	roots []*buildRoot
	// err is the first layout error found while scanning the roots
	// (R-12-DISK-8 / R-12-DISK-9); a program build reports it before
	// compiling anything.
	err error
}

// packageIdent matches a directory name that can be a package
// identifier segment (an uppercase-initial alphanumeric name). Other
// subdirectories of a root (`fixture/`, `assets/`, `DO-178C/`) cannot
// be named by any `use` clause and are not packages.
var packageIdent = regexp.MustCompile(`^[A-Z][A-Za-z0-9]*$`)

// sourceFileName is the R-12-DISK-7 file-name rule for a `.brava` file
// inside a package directory.
var sourceFileName = regexp.MustCompile(`^[a-z][a-z0-9_]*\.brava$`)

// stdlibHeader finds a legacy stdlib file's package header.
var stdlibHeader = regexp.MustCompile(`(?m)^[ \t]*package[ \t]+([A-Z][A-Za-z0-9]*)`)

func sameDir(a, b string) bool {
	return strings.EqualFold(filepath.Clean(a), filepath.Clean(b))
}

// buildRootSet assembles and scans the root set. programRoot is empty
// when the build has no entry-point program file (a package directory
// or package file compiled on its own).
func buildRootSet(ctx *compileContext, programRoot, entryFile string) *rootSet {
	rs := &rootSet{}
	add := func(p string, k rootKind) {
		if p == "" {
			return
		}
		if abs, err := filepath.Abs(p); err == nil {
			p = abs
		}
		for _, r := range rs.roots {
			if sameDir(r.path, p) {
				// One directory named twice is one root. The stdlib
				// keeps its legacy kind; a program root also listed
				// as a library root stays the program root.
				if k == rootStdlib {
					r.kind = rootStdlib
				}
				return
			}
		}
		rs.roots = append(rs.roots, &buildRoot{path: p, kind: k, names: map[string]string{}})
	}
	add(programRoot, rootProgram)
	if ctx.runtimeDir != "" {
		// a runtime build: package Runtime.<Leaf> is <Leaf>/ under the
		// runtime's directory (docs/implement/runtime_units_plan.md)
		add(filepath.Dir(ctx.runtimeDir), rootLibrary)
	}
	for _, p := range ctx.flags.extraStdlibPaths {
		add(p, rootLibrary)
	}
	add(ctx.stdlibPath, rootStdlib)

	for _, r := range rs.roots {
		if err := r.scan(entryFile); err != nil && rs.err == nil {
			rs.err = err
		}
	}
	if rs.err == nil {
		rs.err = rs.checkDisjoint()
	}
	return rs
}

// scan fills r.names and returns the first R-12-DISK-8 violation.
func (r *buildRoot) scan(entryFile string) error {
	entries, err := os.ReadDir(r.path)
	if err != nil {
		return nil // a missing root supplies nothing
	}
	var firstErr error
	for _, e := range entries {
		name := e.Name()
		full := filepath.Join(r.path, name)
		if e.IsDir() {
			if packageIdent.MatchString(name) {
				r.names[name] = full
			}
			continue
		}
		if !strings.HasSuffix(name, ".brava") || name == "manifest.brava" {
			continue
		}
		if entryFile != "" && sameDir(full, entryFile) {
			continue
		}
		if firstErr == nil && isStrayPackageFile(full) {
			firstErr = fmt.Errorf(
				"E_PACKAGE_DIRECTORY_MISMATCH: %s holds a package declaration directly in the %s %s; "+
					"a package lives in a directory named as its package, and a root holds only %s (R-12-DISK-8, R-12-HIER-4)",
				name, r.kind, r.path, rootContents(r.kind))
		}
	}
	return firstErr
}

func rootContents(k rootKind) string {
	if k == rootProgram {
		return "the manifest and program files"
	}
	return "package directories"
}

// isStrayPackageFile reports whether the file at path holds a
// package_decl at top level and is not a program file (no top-level
// `function main`). Location decides what a file is (R-12-DISK-8): such
// a file directly in a root is a package file outside its directory.
func isStrayPackageFile(path string) bool {
	src, err := os.ReadFile(path)
	if err != nil {
		return false
	}
	f, _ := parse.Parse(src, path)
	if f == nil {
		return false
	}
	hasPkg, hasMain := false, false
	for _, d := range f.Decls {
		switch x := d.(type) {
		case *parse.PackageDecl:
			hasPkg = true
		case *parse.FunctionDecl:
			if x.Name.Name == "main" {
				hasMain = true
			}
		}
	}
	return hasPkg && !hasMain
}

// checkDisjoint enforces R-12-DISK-9/-10: each top-level package name
// (and with it the whole subtree beneath it) comes from one root.
func (rs *rootSet) checkDisjoint() error {
	owner := map[string]*buildRoot{}
	for _, r := range rs.roots {
		keys := make([]string, 0, len(r.names))
		for n := range r.names {
			keys = append(keys, n)
		}
		sort.Strings(keys)
		for _, n := range keys {
			if prev, ok := owner[n]; ok && prev != r {
				return fmt.Errorf(
					"E_PACKAGE_AMBIGUOUS: package %s (and every %s.… package) is supplied by two roots: the %s %s and the %s %s; "+
						"the roots of a build supply disjoint package names, with no precedence and no shadowing (R-12-DISK-9, R-12-DISK-10)",
					n, n, prev.kind, prev.path, r.kind, r.path)
			}
			owner[n] = r
		}
	}
	return nil
}

// supplier returns the root that supplies top-level package name top,
// or nil. caseOnly reports a root holding a directory whose name
// differs from top only in case (R-12-DISK-6).
func (rs *rootSet) supplier(top string) (r *buildRoot, caseOnly *buildRoot, caseName string) {
	for _, cand := range rs.roots {
		if _, ok := cand.names[top]; ok {
			return cand, nil, ""
		}
	}
	for _, cand := range rs.roots {
		for n := range cand.names {
			if strings.EqualFold(n, top) {
				return nil, cand, n
			}
		}
	}
	return nil, nil, ""
}

// exactChild returns the subdirectory of dir spelt exactly seg, or the
// case-insensitive near miss when only that exists. ReadDir is used
// (not Stat) so the comparison is exact on a case-insensitive file
// system too.
func exactChild(dir, seg string) (exact string, nearMiss string) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return "", ""
	}
	for _, e := range entries {
		if e.IsDir() && e.Name() == seg {
			return filepath.Join(dir, seg), ""
		}
	}
	for _, e := range entries {
		if e.IsDir() && strings.EqualFold(e.Name(), seg) {
			return "", e.Name()
		}
	}
	return "", ""
}

// loadFromRoots resolves a use path against the root set.
func (l *driverLoader) loadFromRoots(path []string) (map[string][]*check.Symbol, error) {
	rs := l.ctx.rootSet()
	dotted := strings.Join(path, ".")
	if rs.err != nil {
		return nil, &check.LoadError{Code: errCode(rs.err), Message: rs.err.Error()}
	}
	root, near, nearName := rs.supplier(path[0])
	if root == nil && near != nil {
		if near.kind == rootStdlib {
			return nil, &check.LoadError{
				Code: "E_USE_NOT_FOUND",
				Message: fmt.Sprintf("package %q not found; the standard library supplies %s — package names are spelt exactly, case included (R-12-DISK-6)",
					dotted, nearName),
			}
		}
		return nil, l.caseMismatch(dotted, filepath.Join(near.path, nearName), nearName, path[0])
	}
	if root == nil {
		return nil, &check.LoadError{
			Code:    "E_USE_NOT_FOUND",
			Message: fmt.Sprintf("package %q not found on any root of the build", dotted),
		}
	}
	dir := root.names[path[0]]
	for _, seg := range path[1:] {
		next, miss := exactChild(dir, seg)
		if next == "" && miss != "" {
			return nil, l.caseMismatch(dotted, filepath.Join(dir, miss), miss, seg)
		}
		if next == "" {
			return nil, &check.LoadError{
				Code: "E_USE_NOT_FOUND",
				Message: fmt.Sprintf("package %q not found: %s has no directory %s/ (package %s lives in %s/ under the %s %s, R-12-HIER-4, R-12-DISK-10)",
					dotted, dir, seg, dotted, strings.Join(path, "/"), root.kind, root.path),
			}
		}
		dir = next
	}
	syms, err := l.loadPackageDir(dir, path, root.kind != rootStdlib)
	if err != nil {
		return syms, err
	}
	// A member that declares a compiler-provided entity is that entity
	// (R-12-PROVIDED-1), on every root and for every package.
	return check.BindCompilerProvided(syms), nil
}

// caseMismatch reports a directory whose spelling differs from the
// `use` path only in case. The directory is the authority (R-12-HIER-4):
// when the package's header disagrees with the directory spelling the
// misplaced directory is E_PACKAGE_DIRECTORY_MISMATCH; when header and
// directory agree, the `use` clause is the misspelling.
func (l *driverLoader) caseMismatch(dotted, dir, dirName, seg string) error {
	if hdr := firstHeaderLeaf(dir); hdr != "" && hdr != dirName {
		return &check.LoadError{
			Code: "E_PACKAGE_DIRECTORY_MISMATCH",
			Message: fmt.Sprintf("package %s lives in directory %s/, which is not spelt as the package identifier %s (case included, R-12-DISK-6, R-12-HIER-4)",
				hdr, dir, hdr),
		}
	}
	return &check.LoadError{
		Code: "E_USE_NOT_FOUND",
		Message: fmt.Sprintf("package %q not found; directory %s/ is spelt %s, not %s — package names are spelt exactly, case included (R-12-DISK-6)",
			dotted, dir, dirName, seg),
	}
}

// firstHeaderLeaf returns the leaf of the package header in the first
// `.brava` file of dir, or "".
func firstHeaderLeaf(dir string) string {
	srcs, err := enumerateBravaSources(dir)
	if err != nil || len(srcs) == 0 {
		return ""
	}
	src, err := os.ReadFile(srcs[0])
	if err != nil {
		return ""
	}
	f, _ := parse.Parse(src, srcs[0])
	if f == nil {
		return ""
	}
	if pd := filePackageDecl(f); pd != nil && len(pd.Name) > 0 {
		return pd.Name[len(pd.Name)-1].Name
	}
	return ""
}

// errCode extracts the leading E_* code of an error message.
func errCode(err error) string {
	msg := err.Error()
	if i := strings.Index(msg, ":"); i > 0 && strings.HasPrefix(msg, "E_") {
		return msg[:i]
	}
	return "E_USE_FAILED"
}

// checkSourceFileNames enforces R-12-DISK-7 on a package directory's
// `.brava` files.
func checkSourceFileNames(dir string, sources []string) error {
	for _, s := range sources {
		base := filepath.Base(s)
		if !sourceFileName.MatchString(base) {
			return fmt.Errorf(
				"E_SOURCE_FILE_NAME: %s in package directory %s is not named lower_snake.brava (lowercase letters, digits and underscores, starting with a letter; R-12-DISK-7)",
				base, dir)
		}
	}
	return nil
}
