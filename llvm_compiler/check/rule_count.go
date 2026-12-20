package check

import (
	"path/filepath"
	"strings"

	"bravac/parse"
)

// ruleAnonymousRange rejects anonymous range types (`0..N`) used in
// any storage-type slot per R-02-NO_ANON-1 / §2.3.2. Named bounded
// subtypes must be declared and referenced; two slots with the same
// bounds but different domains (Minute / Second, both 0..59) must be
// distinct types, which structural equality on anonymous ranges
// cannot deliver.
//
// `who` is a short label describing the slot for the diagnostic.
//
// The runtime carve-out matches ruleCountStorage: the runtime itself
// owns the storage primitives and is allowed to use raw range forms.
func (c *checker) ruleAnonymousRange(typ parse.TypeExpr, who string) {
	if c.inRuntimeUnit() {
		return
	}
	if _, ok := typ.(*parse.RangeType); ok {
		c.errorf(parse.NodeSpan(typ), "E_ANONYMOUS_RANGE",
			"%s: anonymous range type forbidden; declare `type X is A..B` and use the name", who)
	}
}

// ruleCountStorage checks a variable, parameter or field type for the
// library-only `UniversalInteger` spelling (R-02-COUNT-14) and for a
// contract used as a type (R-06-STD-3). `Count` is free for user types
// (R-02-COUNT-1), so it is not checked here; stored `Integral` is
// ruleIntegralStorage's job (R-02-COUNT-4).
//
// `who` is a short label describing the storage slot (e.g.
// "parameter n", "variable counter") used in the diagnostic.
//
// The runtime package keeps its carve-out from these checks.
func (c *checker) ruleCountStorage(typ parse.TypeExpr, who string) {
	if c.inRuntimeUnit() {
		return
	}
	c.ruleContractAsType(typ, who) // R-06-STD-3 (#431)
	// R-02-COUNT-14 (finding #430): `UniversalInteger` is the library's
	// spelling of Integral; outside the standard library the name is
	// rejected.
	if !c.isStdlib && isNamedType(typ, "UniversalInteger") {
		c.errorf(parse.NodeSpan(typ), "E_UNIVERSAL_INTEGER_NAME",
			"%s: `UniversalInteger` is the standard library's spelling; write `Integral` (R-02-COUNT-14)", who)
	}
}

// inRuntimeUnit reports whether the unit under check is compiler-private
// (CheckResult.RuntimeUnit: the language runtime, or the typed-collection
// package). Such a unit owns the implementation of the storage primitives
// the rules normally protect, so it may traffic in bare `Count`, raw memory
// and the runtime-only intrinsics. The status is set by the driver for the
// build, never derived from the package's name (finding #904).
func (c *checker) inRuntimeUnit() bool {
	return c.cr != nil && c.cr.RuntimeUnit
}

// ruleFunctionContract rejects functions in shipped Brava environment
// paths that lack any `require` or `ensure` clause (R-11-CONTRACT-* /
// §11.4). The parser merges require + ensure into Requires; an empty
// list means the function has neither. User-program functions (one-off
// scripts outside shipped paths) stay optional per §11.
//
// "Shipped Brava environment path" = standard_source/, runtime/,
// llvm_compiler/runtime/, llvm_compiler/specs/, docs/spec/,
// docs/rationale/, docs/book/, docs/notes/, verification/tests/, and
// tools/.
func (c *checker) ruleFunctionContract(d *parse.FunctionDecl) {
	if c.inRuntimeUnit() {
		return
	}
	if !c.fileInBravaEnvironment() {
		return
	}
	if len(d.Requires) > 0 || len(d.Ensures) > 0 {
		return
	}
	c.errorf(d.Span, "E_FUNCTION_NO_CONTRACT",
		"function %s in shipped Brava environment path: add `require none` and `ensure none` defaults (§11.4)",
		d.Name.Name)
}

// fileInBravaEnvironment reports whether c.file.Name lives under one
// of the shipped Brava environment roots. The check is a case-folded
// substring match on the normalised path so it works on Windows
// backslashes and POSIX forward slashes alike.
func (c *checker) fileInBravaEnvironment() bool {
	if c.file == nil || c.file.Name == "" {
		return false
	}
	// The roots are matched against the absolute path, so a file named
	// relatively on the command line (`bravac verification/tests/...`)
	// is in the environment exactly when its absolute form is (#741).
	name := c.file.Name
	if a, err := filepath.Abs(name); err == nil {
		name = a
	}
	path := strings.ReplaceAll(name, "\\", "/")
	path = strings.ToLower(path)
	roots := []string{
		"/standard_source/",
		"/runtime/",
		"/llvm_compiler/runtime/",
		"/llvm_compiler/specs/",
		"/docs/spec/",
		"/docs/rationale/",
		"/docs/book/",
		"/docs/notes/",
		"/verification/tests/",
		"/tools/",
	}
	for _, r := range roots {
		if strings.Contains(path, r) {
			return true
		}
	}
	return false
}

// isNamedType reports whether t is a bare NamedType with the given
// single-segment name. Qualified names (Pkg.Type) and parameterised
// types do not match.
func isNamedType(t parse.TypeExpr, name string) bool {
	nt, ok := t.(*parse.NamedType)
	if !ok || len(nt.Name) != 1 {
		return false
	}
	return nt.Name[0].Name == name
}

// ruleIntegralStorage rejects `Integral` (and its legacy alias
// `Integer`) as the type of a variable, constant, field or collection
// element per R-02-COUNT-4 (finding #840). Parameter and return types
// may name Integral and are not routed here; neither are the parameter
// and return types of a function type, which are signature positions.
// In the standard library the stored spelling is `UniversalInteger`
// (R-02-COUNT-14); the runtime package keeps its storage carve-out.
func (c *checker) ruleIntegralStorage(typ parse.TypeExpr, who string) {
	if typ == nil || c.inRuntimeUnit() {
		return
	}
	if t := findIntegralStorage(typ); t != nil {
		c.errorf(parse.NodeSpan(t), "E_INTEGRAL_STORAGE",
			"%s: integer results must be bound to a named range type; `Integral` is written only in parameter and return types (R-02-COUNT-4)", who)
	}
}

// findIntegralStorage returns the first `Integral` / `Integer` type
// node inside a storage type, or nil.
func findIntegralStorage(t parse.TypeExpr) parse.TypeExpr {
	switch x := t.(type) {
	case *parse.NamedType:
		if isNamedType(x, "Integral") || isNamedType(x, "Integer") {
			return x
		}
	case *parse.RefType:
		return findIntegralStorage(x.Elem)
	case *parse.ParamType:
		if r := findIntegralStorage(x.Base); r != nil {
			return r
		}
		for _, a := range x.Args {
			if r := findIntegralStorage(a); r != nil {
				return r
			}
		}
	case *parse.ConstrainedType:
		return findIntegralStorage(x.Constraint)
	}
	return nil
}
