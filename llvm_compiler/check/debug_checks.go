package check

// Check retention in debug builds (docs/implement/debugging_plan.md DD-6).
//
// A debug build (`bravac --debug-mode`) lets a debugger change program
// state at a stop, so a fact the checker or the prover established before
// the stop may be false after it. The lowerer never reads a proof result
// (lower, oir and check import neither prove nor core), so the checks a
// release build omits are omitted on refinement or contract grounds only.
// The two predicates below decide which refined reads a debug build checks
// again. They depend on the representation alone, never on whether the
// debugger can edit the value, so every narrowed read of the shape keeps
// its check.

// DebugCheckedOption reports whether a debug build checks presence at a
// narrowed read of an Option of type ti: every Option whose absence the
// representation records, either an inline presence flag of a scalar
// payload or a null pointer to a store. A raw address and a nested or
// generic `@T`, whose payload sits in a uniform word, are excluded.
func DebugCheckedOption(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkRef || ti.RawAddress || ti.Elem == nil {
		return false
	}
	switch ti.Elem.Kind {
	case TkRef, TkTypeParam, TkBad, TkUnit:
		return false
	}
	return true
}

// DebugCheckedUnion reports whether a debug build checks the tag at each
// variant projection of a union of type ti, and traps when an exhaustive
// dispatch matches no variant: every union boxed with its tag, a concrete
// Result instance included. An all-nullary union is an ordinal and has no
// payload to project.
func DebugCheckedUnion(ti *TypeInfo) bool {
	return debugBoxedUnion(ti)
}
