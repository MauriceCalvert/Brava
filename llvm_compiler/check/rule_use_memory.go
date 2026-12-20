package check

import (
	"bravac/diag"
	"bravac/parse"
)

// checkReferenceSyntaxNeedsMemory enforces R-08-DEF-1 / R-12-PRELUDE-3:
// writing reference syntax — the `@T` type form or the `?` existence
// test — requires `use Memory` in the file that writes it (imports are
// file-local, R-12-MULTIFILE). The `NONE` literal is Memory's export
// and is simply unresolved without the `use` (E_UNRESOLVED_IDENTIFIER
// with the add-`use Memory` hint, R-12-SUGGEST-1). A unit may still
// receive and pass on `@T` values that Core produces (`Iterator.next`,
// `T'try`) without the import: the requirement is on writing the
// syntax, not on the values (R-12-PRELUDE-2).
//
// One diagnostic per file: the first `@` / `?` site names the missing
// import; repeating it at every site adds nothing.
func (r *resolver) checkReferenceSyntaxNeedsMemory(pkg *parse.Package) {
	if pkg == nil {
		return
	}
	for _, f := range pkg.Files {
		if f == nil || fileUsesMemory(f) {
			continue
		}
		var first parse.Node
		what := ""
		parse.Walk(f, func(n parse.Node) {
			if first != nil {
				return
			}
			switch n.(type) {
			case *parse.RefType:
				first, what = n, "the reference type `@T`"
			case *parse.ExistenceExpr:
				first, what = n, "the existence test `?`"
			}
		})
		if first == nil {
			continue
		}
		r.diags = append(r.diags, diag.Diagnostic{
			File:     f.Name,
			Span:     parse.NodeSpan(first),
			Severity: diag.Error,
			Code:     "E_USE_MEMORY_MISSING",
			Message: "writing " + what + " requires `use Memory`: references are " +
				"exported by package `Memory`; add `use Memory` to the imports " +
				"of this file (R-08-DEF-1)",
			AddUse: "Memory",
		})
	}
}

// fileUsesMemory reports whether f carries a `use Memory` clause, at
// file level or inside its package / gateway header.
func fileUsesMemory(f *parse.File) bool {
	found := false
	parse.Walk(f, func(n parse.Node) {
		if found {
			return
		}
		if u, ok := n.(*parse.UseDecl); ok && len(u.Path) == 1 && u.Path[0].Name == "Memory" {
			found = true
		}
	})
	return found
}
