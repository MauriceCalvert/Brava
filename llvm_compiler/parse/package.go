// package.go — multi-file package aggregate (BRIEF 2026-10 §2).
//
// A Brava package is a directory (or a single Name.brava file). All
// *.brava files in the directory contribute to the package. MergePackage
// validates the sibling files agree on the package name, the name matches
// the directory leaf or file stem, and produces a *Package whose
// Public/Internal/Private slices carry the merged declarations in
// deterministic file-order × source-order.
//
// Downstream passes (resolver, checker, lowerer) operate on *Package once
// stages 6 and 7 of brief 10 land. Stage 2 introduces the type and the
// merge function without disturbing the existing per-file pipeline.

package parse

import (
	"fmt"
	"path/filepath"
	"sort"
	"strings"
)

// Visibility tags each declaration inside a package with the zone it was
// declared in. The parser assigns Visibility as it walks the package
// body; downstream passes consult the tag to enforce R-12-VIS-* rules.
type Visibility uint8

const (
	// VisPublic — visible to importers of the package and to package-mates.
	VisPublic Visibility = iota
	// VisInternal — visible to package-mates and hierarchical children,
	// not to importers.
	VisInternal
	// VisPrivate — visible only within the declaring source file.
	VisPrivate
)

// String returns the zone keyword spelling of v.
func (v Visibility) String() string {
	switch v {
	case VisPublic:
		return "public"
	case VisInternal:
		return "internal"
	case VisPrivate:
		return "private"
	}
	return "?"
}

// PackageEntry pairs a merged declaration with the source file it came
// from. The file pointer drives the file-scope check for VisPrivate
// declarations (R-12-VIS-PRIVATE-CROSS-FILE).
type PackageEntry struct {
	File *File // the file in which Decl was declared
	Decl Node  // the declaration node (FunctionDecl, TypeDecl, …)
}

// Package is the multi-file aggregate. DirPath is the absolute directory
// path; for a single-file package it is the directory containing the
// Name.brava file. Name is the package leaf (e.g. "Math"); hierarchical
// packages keep their dotted form per file's *PackageDecl.Name. Files
// are sorted lexicographically by absolute path. Public/Internal/Private
// hold the merged decl tables in file-order × per-file source order.
//
// IsProgramUnit marks a single-file program-unit input that has no
// `package` declaration. ProgramUnitPackage builds one of these to
// share the *Package-typed driver pipeline with proper packages.
// Lower bifurcates on this flag: program-units walk Files[0].Decls
// at the top level; packages walk Public/Internal/Private.
type Package struct {
	DirPath       string
	Name          string
	Files         []*File
	Public        []PackageEntry
	Internal      []PackageEntry
	Private       []PackageEntry
	IsProgramUnit bool
	// Provides names the consumer package this unit provides
	// `is separate` bodies for (`package X provides P`, §12.14;
	// brief 80). nil for an ordinary package. Captured from the files'
	// PackageDecl.Provides during MergePackage and carried back into
	// the synthesized PackageDecl so the checker/loader can see it.
	Provides []Ident

	// synthesized memoises the result of Synthesize() so successive
	// callers (resolver → check → pkg interface emission) see the same
	// *File pointer. cr.Scopes is keyed on this pointer; without
	// memoisation, brief-17 stage-2's threading of *Package through
	// Resolve would hand Check a different *File than the resolver
	// recorded, and Scope lookups would fail.
	synthesized *File
}

// ProgramUnitPackage wraps a single program-unit *File in a *Package
// shell so the driver and Lower can take *Package uniformly. The
// returned Package has IsProgramUnit=true and empty zone slices; only
// Files[0] carries content.
func ProgramUnitPackage(f *File, dirPath, name string) *Package {
	return &Package{
		DirPath:       dirPath,
		Name:          name,
		Files:         []*File{f},
		IsProgramUnit: true,
	}
}

// Synthesize returns a single-file *File representation of the package
// — used by passes (resolver, checker) that have not yet been threaded
// to consume *Package directly. For a program-unit it returns
// Files[0] unchanged; for a true package it builds one *File with one
// *PackageDecl carrying the merged zone slices in canonical order.
//
// The returned *File is byte-equivalent to the old
// `cmd/bravac/main.go:synthesizeMergedFile` output (brief 10 stage 4);
// brief 15 stage 2.1 retired that copy in favour of this method.
func (pkg *Package) Synthesize() *File {
	if pkg.synthesized != nil {
		return pkg.synthesized
	}
	if pkg.IsProgramUnit {
		pkg.synthesized = pkg.Files[0]
		return pkg.synthesized
	}
	pd := &PackageDecl{Name: []Ident{{Name: pkg.Name}}, Provides: pkg.Provides}
	for _, e := range pkg.Public {
		pd.Decls = append(pd.Decls, e.Decl)
		pd.Visibilities = append(pd.Visibilities, VisPublic)
	}
	for _, e := range pkg.Internal {
		pd.Decls = append(pd.Decls, e.Decl)
		pd.Visibilities = append(pd.Visibilities, VisInternal)
	}
	for _, e := range pkg.Private {
		pd.Decls = append(pd.Decls, e.Decl)
		pd.Visibilities = append(pd.Visibilities, VisPrivate)
	}
	pkg.synthesized = &File{Name: pkg.DirPath, Decls: []Node{pd}}
	return pkg.synthesized
}

// MergePackage validates a slice of parsed files and produces the
// merged Package aggregate.
//
// Validation:
//   - Each file contains exactly one *PackageDecl at top level. Files
//     without a *PackageDecl are program-unit files and are rejected
//     here (E_PACKAGE_FREE_DECL is enforced by the parser; MergePackage
//     is only reached for files that already parsed as packages).
//   - All files declare the same package name (last segment of the
//     dotted path). A mismatch returns E_PACKAGE_NAME_MISMATCH.
//   - The package name matches expectedName exactly, case included
//     (R-12-DISK-6): the directory leaf, or — when expectedName is
//     dotted — the directory's full path from its source root, which
//     is compared with the header's full dotted name (R-12-HIER-4).
//     A mismatch returns E_PACKAGE_DIRECTORY_MISMATCH.
//
// Output ordering:
//   - Files sorted by absolute path. Within a file, decls preserve
//     parser order. Public table = file1.Public ++ file2.Public ++ …
//     and similarly for Internal/Private.
func MergePackage(files []*File, dirPath string, expectedName string) (*Package, error) {
	if len(files) == 0 {
		return nil, fmt.Errorf("MergePackage: no files")
	}

	sorted := make([]*File, len(files))
	copy(sorted, files)
	sort.Slice(sorted, func(i, j int) bool {
		return strings.ToLower(sorted[i].Name) < strings.ToLower(sorted[j].Name)
	})

	var packageName string
	pkg := &Package{
		DirPath: dirPath,
		Files:   sorted,
	}

	for _, f := range sorted {
		pd := filePackageDecl(f)
		if pd == nil {
			return nil, fmt.Errorf("E_PACKAGE_FREE_DECL: %s contains no package declaration", f.Name)
		}
		leaf := packageLeafName(pd)
		if packageName == "" {
			packageName = leaf
			pkg.Name = leaf
		} else if leaf != packageName {
			return nil, fmt.Errorf("E_PACKAGE_NAME_MISMATCH: %s declares package %q but %s declared %q",
				f.Name, leaf, sorted[0].Name, packageName)
		}
		// First file declaring `provides P` sets the provider link
		// for the merged package (brief 80, §12.14). Multi-file
		// providers agree by header agreement (§12.11.1); the first
		// non-nil clause wins.
		if pkg.Provides == nil && pd.Provides != nil {
			pkg.Provides = pd.Provides
		}

		for i, d := range pd.Decls {
			var v Visibility
			if i < len(pd.Visibilities) {
				v = pd.Visibilities[i]
			}
			entry := PackageEntry{File: f, Decl: d}
			switch v {
			case VisPublic:
				pkg.Public = append(pkg.Public, entry)
			case VisInternal:
				pkg.Internal = append(pkg.Internal, entry)
			case VisPrivate:
				pkg.Private = append(pkg.Private, entry)
			}
		}
	}

	expandPackageGroupInvariants(sorted)

	// R-12-HIER-4 / R-12-DISK-6: the directory is the authority and
	// each segment is spelt exactly as the package identifier, case
	// included. A dotted expectedName (the directory's path from its
	// source root) is compared against the header's full dotted name;
	// a single-segment one against the header's leaf (the caller knows
	// only the directory, not its root).
	if expectedName != "" {
		got := packageName
		if strings.Contains(expectedName, ".") {
			got = packageFullName(filePackageDecl(sorted[0]))
		}
		if got != expectedName {
			return nil, fmt.Errorf("E_PACKAGE_DIRECTORY_MISMATCH: package %q does not match its directory %q (directory %s; R-12-HIER-4, R-12-DISK-6)",
				got, expectedName, filepath.Base(dirPath))
		}
	}

	return pkg, nil
}

// filePackageDecl returns the *PackageDecl at the top level of f, or
// nil if the file is a program-unit (no package_decl).
func filePackageDecl(f *File) *PackageDecl {
	for _, d := range f.Decls {
		if pd, ok := d.(*PackageDecl); ok {
			return pd
		}
	}
	return nil
}

// packageLeafName returns the last segment of pd.Name (the package's
// own leaf identifier). For "package Math.Trig" it returns "Trig".
func packageLeafName(pd *PackageDecl) string {
	if len(pd.Name) == 0 {
		return ""
	}
	return pd.Name[len(pd.Name)-1].Name
}

// packageFullName returns pd's full dotted name ("Math.Trig").
func packageFullName(pd *PackageDecl) string {
	if pd == nil {
		return ""
	}
	parts := make([]string, len(pd.Name))
	for i, id := range pd.Name {
		parts[i] = id.Name
	}
	return strings.Join(parts, ".")
}
