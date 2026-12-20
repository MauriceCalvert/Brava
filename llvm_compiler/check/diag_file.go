package check

import (
	"reflect"

	"bravac/diag"
	"bravac/parse"
)

// attributeToMemberFiles names, for each diagnostic of a package unit,
// the member file it belongs to (finding #905). The resolver and the
// checker walk pkg.Synthesize(), one *File named after the package
// directory, so their diagnostics carry the directory; a span is an
// offset into the member file that declares the node, which that name
// loses (diag.Report would read the directory and print 1:1).
//
// A diagnostic belongs to the member declaration whose span contains
// its own. Offsets restart in every file, so declarations of two files
// may both contain it; then the one holding a node or name with exactly
// that span decides. A span no member claims, or one still ambiguous,
// keeps the directory.
func attributeToMemberFiles(pkg *parse.Package, ds []diag.Diagnostic) []diag.Diagnostic {
	if pkg == nil || pkg.IsProgramUnit || len(ds) == 0 {
		return ds
	}
	dir := pkg.Synthesize().Name
	var entries []parse.PackageEntry
	for _, zone := range [][]parse.PackageEntry{pkg.Public, pkg.Internal, pkg.Private} {
		entries = append(entries, zone...)
	}
	spans := map[parse.Node]map[diag.Span]bool{} // lazily, per declaration
	exact := func(d parse.Node, sp diag.Span) bool {
		set, ok := spans[d]
		if !ok {
			set = map[diag.Span]bool{}
			collectSpans(reflect.ValueOf(d), set, map[uintptr]bool{})
			spans[d] = set
		}
		return set[sp]
	}
	for i := range ds {
		d := &ds[i]
		if d.File != dir || d.Span == diag.NoSpan {
			continue
		}
		var within []parse.PackageEntry
		files := map[*parse.File]bool{}
		for _, e := range entries {
			sp := parse.NodeSpan(e.Decl)
			if e.File != nil && e.File.Name != "" && sp.Start <= d.Span.Start && d.Span.End <= sp.End {
				within = append(within, e)
				files[e.File] = true
			}
		}
		if len(files) > 1 {
			var exactFiles []*parse.File
			seen := map[*parse.File]bool{}
			for _, e := range within {
				if !seen[e.File] && exact(e.Decl, d.Span) {
					seen[e.File] = true
					exactFiles = append(exactFiles, e.File)
				}
			}
			if len(exactFiles) == 1 {
				d.File = exactFiles[0].Name
			}
			continue
		}
		if len(within) > 0 {
			d.File = within[0].File.Name
		}
	}
	return ds
}

var spanType = reflect.TypeOf(diag.Span{})

// collectSpans records every diag.Span value reachable from v: the
// spans of the AST nodes and of the identifiers under a declaration.
func collectSpans(v reflect.Value, out map[diag.Span]bool, visited map[uintptr]bool) {
	switch v.Kind() {
	case reflect.Interface:
		if !v.IsNil() {
			collectSpans(v.Elem(), out, visited)
		}
	case reflect.Ptr:
		if v.IsNil() || visited[v.Pointer()] {
			return
		}
		visited[v.Pointer()] = true
		collectSpans(v.Elem(), out, visited)
	case reflect.Struct:
		if v.Type() == spanType {
			out[diag.Span{Start: int(v.Field(0).Int()), End: int(v.Field(1).Int())}] = true
			return
		}
		for i := 0; i < v.NumField(); i++ {
			collectSpans(v.Field(i), out, visited)
		}
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			collectSpans(v.Index(i), out, visited)
		}
	}
}
