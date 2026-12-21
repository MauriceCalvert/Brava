package check

import "bravac/parse"

// ruleBodylessForm enforces R-11-SYN-1's bodyless-form taxonomy
// (brief 80, the #205 checker half): a function declaration is either
// bodied (`is body end name`) or one of the three legal bodyless forms
// — `is external`, `is intrinsic`, `is separate`. A bare signature that
// is none of these — a declaration ending after its return type or
// contract clause with no `is` clause at all — is malformed and
// rejected with E_FUNCTION_FORM.
//
// Exemptions (each a legitimate bodyless declaration the compiler does
// honour, so not a #205 hole):
//   - contract method signatures — the rule-pass dispatcher never
//     recurses into a ContractDecl, so these are not visited here;
//   - class-body members — class constructors and field accessors are
//     synthesised by the lowerer (lower/decl.go synthesizeClassFunction);
//     visited via the ClassDecl walk and skipped through c.inClass;
//   - compiler-provided builtins — the collection / query / runtime
//     primitives whose call sites the lowerer lowers directly
//     (runtimeCalls, index/iterator/query handling) rather than through
//     the declared symbol. Their declarations are typing/overload
//     surfaces with no source body by construction; a fake
//     intrinsic/external/separate form would hijack call dispatch.
//     Recognised via the universe builtin-name set plus operator names.
func (c *checker) ruleBodylessForm(fd *parse.FunctionDecl) {
	if fd.Body != nil || fd.IsExternal || fd.IsSeparate || fd.IntrinsicName != "" || fd.Interface {
		// a declaration read from an interface file has its body in its
		// unit's object (R-12-MULTIFILE-9)
		return
	}
	if c.inClass {
		return
	}
	if isCompilerProvidedName(fd.Name.Name) {
		return
	}
	// Layout.decode / Layout.encode (§17.32): lowered per concrete type
	// at the call site (lower/layout_codec.go, finding #570).
	if c.isStdlib && (fd.Name.Name == "decode" || fd.Name.Name == "encode" || fd.Name.Name == "encode_checked") && c.unitPackageName() == "Layout" {
		return
	}
	// Json's intrinsics of the JSON mapping (§17.25, R-17-JSON-7; finding
	// #2320): lowered per concrete type (lower/json_codec.go).
	if c.isStdlib && (fd.Name.Name == "json_schema" || fd.Name.Name == "from_tape" || fd.Name.Name == "to_tape") && c.unitPackageName() == "Json" {
		return
	}
	// Kernel's compiler primitives (§17.48): the compile-time evaluator and
	// the lowerer give them per kernel (kernel_cte.go, lower/kernel_codec.go).
	if c.isStdlib && KernelPrimitive(fd.Name.Name) && c.unitPackageName() == "Kernel" {
		return
	}
	c.errorf(fd.Span, "E_FUNCTION_FORM",
		"function %q has no body and is not `is external` / `is intrinsic` / "+
			"`is separate`: a bare signature is not a legal function form "+
			"(R-11-SYN-1). Supply a body, or one of the three bodyless forms.",
		fd.Name.Name)
}

// compilerProvidedNames is the universe builtin-function set augmented
// with (a) the operator names and (b) the stdlib operator families that
// the lowerer provides at the call site rather than through the declared
// symbol — `Collections` indexing/iteration, the `Discrete` operations,
// and the `Query` pipeline. A bodyless declaration of one of these is a
// compiler-provided primitive whose source declaration is a typing /
// overload surface (its call sites lower directly via runtimeCalls,
// IndexExpr, ForStmt, the Discrete intrinsics, or the query lowering),
// not a #205 hole. Assigning these a fake `is intrinsic`/`is external`
// form would hijack call dispatch (lower/call.go lowerCallBareIntrinsic),
// so they are recognised as a legal compiler-provided bodyless form.
// Each family below is exercised compile-and-run by the conformance
// corpus, so the set cannot silently rot: a name that stops being
// compiler-provided would fail its own test.
var compilerProvidedNames = func() map[string]bool {
	m := BuiltinFunctionNames()
	for _, n := range []string{
		// operators (Equatable/Comparable/arithmetic/concat/index)
		"+", "-", "*", "/", "**", "==", "<>", "<", ">", "<=", ">=",
		"&", "[]", "[]=",
		// Discrete (§2) — succ/pred/ordinal/val/parse families
		"succ", "pred", "advance", "ordinal", "val", "try_val", "parse", "try_parse",
		"image", "from_day_number", "code", "to_text", "from_text",
		// Query pipeline (§9.5) — the lazy Iterable operations
		"where", "select", "order_by", "order_by_descending", "then_by", "take", "skip",
		"first_or", "any", "all", "sum", "average", "distinct",
		"flat_map", "reduce", "group_by", "chunk", "single",
		"to_sequence", "to_set", "to_collection", "to_list",
		// Collections (§7) — iteration / set algebra not in the
		// universe builtin set
		"iterator", "intersect", "difference", "insert", "prepend",
		"clear", "contains_key", "keys", "values",
		// Parse (§17.22) — the search / replace / split surface the lowerer
		// dispatches (dsl.go); the declarations are typing surfaces.
		"find", "matches", "find_after", "find_all", "replace_first",
		"replace_all", "split", "format_error",
		// Format (§17.5) — `fixed` is a deferred pure formatting utility
		// (finding #201); its body lands with the IEEE-formatting work.
		"fixed",
		// Positions (§2.13, R-17-LIST-12; finding #466).
		"first_position", "last_position",
		// Math rounding with a named mode (§17.4; finding #468).
		"round",
		// Time's from_seconds(x, mode) (§17.14.1; finding #521).
		"from_seconds",
	} {
		m[n] = true
	}
	return m
}()

func isCompilerProvidedName(name string) bool {
	return compilerProvidedNames[name]
}

// IsCompilerProvidedName is the exported form of isCompilerProvidedName,
// used by the lowerer's extern-class-method registration (finding #262):
// a consumed stdlib class's compiler-provided members (operators, the
// collection / query / Discrete primitives) must NOT be registered under
// a `<Class>_<method>` knownFuncs key — their call sites lower directly,
// and a registered key would hijack that dispatch.
func IsCompilerProvidedName(name string) bool {
	return isCompilerProvidedName(name)
}

// unitPackageName is the name of the package the unit declares, or "".
func (c *checker) unitPackageName() string {
	for _, d := range c.file.Decls {
		if pd, ok := d.(*parse.PackageDecl); ok && len(pd.Name) > 0 {
			return pd.Name[len(pd.Name)-1].Name
		}
	}
	return ""
}
