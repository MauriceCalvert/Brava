package check

import (
	"path/filepath"
	"sort"
	"strings"

	"bravac/diag"
	"bravac/parse"
)

// coreNames are the names `Core` declares (R-12-PRELUDE-2, §12.12): the
// scalar built-in types, the literals, the standard ranges and named
// number, the six standard contracts and `Result`. A declaration of one
// of them elsewhere is a second hit under R-12-COLL-2 (finding #1263).
var coreNames = map[string]bool{
	"Integral": true, "Boolean": true, "CodePoint": true, "String": true,
	"TRUE": true, "FALSE": true, "Byte": true, "ExitCode": true, "MAX_LENGTH": true,
	"Equatable": true, "Comparable": true, "Iterable": true, "Iterator": true,
	"Releasable": true, "Formattable": true, "Result": true,
}

// checkNameAmbiguous enforces R-12-COLL-2 (single meaning): a bare
// name resolves against one flat set — the file's own and package-wide
// declarations, and the public zone of every package the file `use`s —
// with no precedence and no shadowing between those sources. Two or
// more hits are E_NAME_AMBIGUOUS, including a package's own declaration
// against an imported name (R-12-COLL-1).
//
// A "hit" is one source, not one symbol: the overloads of a function
// within one package form one hit (§11 overload resolution operates on
// the single hit's overload set). The same entity reached through two
// imports (two `use` clauses that both carry the List members) is
// one hit — import sources are
// deduplicated by declaration identity. Package-name bindings
// (SymPackage, the qualifier a `use` introduces) are qualifiers, not
// members of the flat set; nor does a local binding, which R-11-SHADOW-1
// rejects at its declaration when it reuses a visible name. `Core` is the
// fifth source (R-12-PRELUDE-1): a name Core declares (coreNames, the
// list of R-12-PRELUDE-2) is one more hit when the package or an imported
// package declares it too (finding #1263) — no shadowing of the prelude.
// Core's `Ok` / `Err` variants are R-05-BARE-2's (ruleCoreVariantAmbiguous,
// which a `when` choice resolves).
//
// Returns true when the diagnostic fired.
func (r *resolver) checkNameAmbiguous(name string, span diag.Span) bool {
	if name == "" || name == "_" {
		return false
	}
	// A name the prelude binds as a function (count, get, put, …) is
	// one Core overload family (§12.12) that the collection packages
	// extend and the lowerer dispatches; it is not a cross-package
	// collision.
	for cur := r.scope; cur != nil; cur = cur.Parent {
		if cur.Parent == nil {
			for _, s := range cur.Symbols[name] {
				if s != nil && s.Kind == SymFunction {
					return false
				}
			}
		}
	}
	if r.listOps != nil && len(r.listOps.Symbols[name]) > 0 {
		// List's operations, which a String has wherever String is
		// (R-03-STRING-1): Core's overload family too, which a package's
		// own declaration or an imported one extends (Parse's split and
		// find beside List's)
		return false
	}
	own := false
	ownDecls := map[parse.Node]bool{}
	seen := map[parse.Node]bool{}
	var sources []string
	for cur := r.scope; cur != nil; cur = cur.Parent {
		if cur.Kind == ScopeUniverse {
			break
		}
		for _, s := range cur.Symbols[name] {
			if s == nil || s.Kind == SymPackage {
				continue
			}
			if cur.Kind != ScopePackage {
				// A local, parameter or member binding: reusing a
				// visible name is R-11-SHADOW-1's to reject, at the
				// declaration, not an ambiguity at each reference.
				return false
			}
			own = true
			if s.Decl != nil {
				ownDecls[s.Decl] = true
			}
		}
		for _, imp := range cur.Imports {
			fresh := false
			label := ""
			for _, s := range imp.Symbols[name] {
				if s == nil || s.Visibility != Public || s.Kind == SymPackage {
					continue
				}
				if s.Decl != nil && (ownDecls[s.Decl] || seen[s.Decl]) {
					continue
				}
				// A provider's own function realises the consumer's `is
				// separate` slot of the same name (§12.14): the two are
				// one meaning, so `timer_granularity'result` in the
				// provider's restated ensure names its own declaration.
				if own && r.isProvider {
					if fd, ok := s.Decl.(*parse.FunctionDecl); ok && fd.IsSeparate {
						continue
					}
				}
				fresh = true
				if s.Decl != nil {
					seen[s.Decl] = true
				}
				if label == "" && s.File != nil {
					label = filepath.Base(s.File.Name)
				}
			}
			if fresh {
				if label == "" {
					label = "an imported package"
				}
				sources = append(sources, label)
			}
		}
	}
	if coreNames[name] && (own || len(sources) > 0) {
		sources = append(sources, "Core")
	}
	hits := len(sources)
	if own {
		hits++
	}
	if hits < 2 {
		return false
	}
	sort.Strings(sources)
	what := strings.Join(sources, ", ")
	if own {
		r.errorf(span, "E_NAME_AMBIGUOUS",
			"%q is ambiguous: it names this package's own declaration and a declaration imported from %s; qualify the reference (R-12-COLL-2)",
			name, what)
	} else {
		r.errorf(span, "E_NAME_AMBIGUOUS",
			"%q is ambiguous: it is exported by more than one imported package (%s); qualify the reference (R-12-COLL-2)",
			name, what)
	}
	return true
}
