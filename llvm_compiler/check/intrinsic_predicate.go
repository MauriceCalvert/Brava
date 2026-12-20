package check

import "bravac/parse"

// isIntrinsicallyResolved reports whether the qualified call
// `qualifier.member` is recognised by the LLVM lowerer's intrinsic-
// dispatch family even when the resolver has no symbol declaration
// for `member` on `qualifier`. The resolver consults this predicate
// at the MemberExpr fall-through arm (brief 21 stage 5) before
// emitting E_UNRESOLVED_QUALIFIED_NAME, so intrinsic-handled calls
// pass cleanly without requiring a stub declaration in the qualifier's
// package source.
//
// Source of truth: the dispatch helpers in `llvm_compiler/lower/expr.go`
// (`lowerMathIntegerCall` for Math.{quotient,remainder}).
//
// The intent is conservative: a name appears here only if the lowerer
// genuinely synthesises code for it without consulting a Symbol. Bare
// universe-bound names (e.g. Memory.alloc, Panic.register) do not
// appear because the resolver finds them via the SymPackage.Members
// path and the predicate is never consulted.
func isIntrinsicallyResolved(qualifier, member string) bool {
	if qualifier == "Math" {
		switch member {
		case "quotient", "remainder":
			return true
		}
	}
	return false
}

// isIntrinsicallyResolvedIdent reports whether the bare-name call
// `name` is recognised by the LLVM lowerer (`runtimeCalls` map +
// privileged-intrinsic dispatch in `lower/intrinsic_privileged.go`)
// without requiring a resolver symbol. The resolver consults this
// predicate at the IdentExpr fall-through arm (brief 21 stage 6).
//
// Source of truth: `lower/expr.go` runtimeCalls map and
// `lower/intrinsic_privileged.go` synthesizePrivilegedEntry. Most
// runtimeCalls entries (first, last, reverse, …) double
// as universe `builtinFunctions` entries and so resolve via the
// normal SymFunction lookup; only names that have no universe
// binding need an entry here.
//
// `register`, `set_exit_code` and `exit_code` are not listed: they are
// members of the Panic package and resolve only after `use Panic`
// (R-12-PRELUDE-3). `method_address` is a privileged intrinsic with no
// package binding, so the predicate is its sole resolution path.
func isIntrinsicallyResolvedIdent(name string) bool {
	switch name {
	case "method_address",
		"task_slot_get",
		"task_slot_set":
		return true
	case "it":
		// Query-DSL implicit lambda element. `items.where(it > N)`
		// uses `it` as the per-element bind. The resolver tolerates
		// the bare name; the type checker / lowerer apply the
		// element-type binding at the call site. Equivalent to the
		// stage-3 `_` resolver special-case (brief 21).
		return true
	}
	return false
}

// quotientResult types `Math.quotient(a, b)` / `Math.remainder(a, b)`,
// compiler-provided with no declaration, as §17.4 declares them:
// `quotient(a: T: Discrete, b: T) return T`. T is the type of the
// arguments it types (R-07-PARAM-5): the one named type among them, or the
// exact Integral when every typed argument is an integer intermediate
// (`Math.quotient(big * 3, 4)`, R-02-INT_RANGE-3, whose binding is then
// checked). A literal argument takes T; nil when nothing fixes T.
func (c *checker) quotientResult(call *parse.CallExpr) *TypeInfo {
	t, _, _ := c.quotientPlaceholder(call)
	return t
}

// isMathDivision reports a call of the compiler-provided Math.quotient /
// Math.remainder.
func (c *checker) isMathDivision(call *parse.CallExpr) bool {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok || len(call.Args) != 2 {
		return false
	}
	obj, ok := m.Object.(*parse.IdentExpr)
	if !ok || !isIntrinsicallyResolved(obj.Name.Name, m.Member.Name) {
		return false
	}
	if ps := c.cr.Refs[obj]; ps != nil && ps.Kind != SymPackage {
		return false // a local named Math is no package
	}
	return true
}

// IsIntegerIntermediate reports an integer value with no declared range
// of its own: arithmetic on integers (R-02-INT_RANGE-3), or a value of the
// Integral courier (count(), an Integral parameter, R-02-COUNT-5).
func IsIntegerIntermediate(cr *CheckResult, e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.BinaryExpr:
		ti := cr.TypeOf[e]
		return ti != nil && isIntegerTarget(ti)
	case *parse.UnaryExpr:
		ti := cr.TypeOf[x]
		return ti != nil && isIntegerTarget(ti) && !isLiteralArg(x)
	}
	ti := cr.TypeOf[e]
	return ti != nil && (IsIntegralCourier(ti) || (ti.Kind == TkIntegral && !ti.Named && ti.WideLow == nil))
}

// quotientPlaceholder binds T of a Math.quotient / remainder call: the
// named type of its typed arguments (conflict names a second, different
// one), the exact Integral when only intermediates type it, nil (with
// allLit) when every argument is a literal.
func (c *checker) quotientPlaceholder(call *parse.CallExpr) (t, conflict *TypeInfo, allLit bool) {
	if !c.isMathDivision(call) {
		return nil, nil, false
	}
	intermediate := false
	allLit = true
	for _, a := range call.Args {
		if isLiteralArg(a.Value) {
			continue
		}
		allLit = false
		ti := c.cr.TypeOf[a.Value]
		if ti == nil || ti.Kind == TkBad {
			continue
		}
		if IsIntegerIntermediate(c.cr, a.Value) {
			intermediate = true
			continue
		}
		if t == nil {
			t = ti
		} else if conflict == nil && !c.sameNominal(t, ti) {
			conflict = ti
		}
	}
	if t == nil && intermediate {
		t = wideIntegral
	}
	return t, conflict, allLit
}

// ruleQuotientPlaceholder: the arguments typed by T must have one type,
// and something must fix T (R-07-PARAM-5): `Math.quotient(7, 2)` is
// written `Math.quotient(Small(7), 2)`.
func (c *checker) ruleQuotientPlaceholder(call *parse.CallExpr) {
	if !c.isMathDivision(call) {
		return
	}
	t, conflict, allLit := c.quotientPlaceholder(call)
	name := "Math." + call.Func.(*parse.MemberExpr).Member.Name
	switch {
	case allLit:
		c.errorf(parse.NodeSpan(call), "E_TYPE",
			"every argument of %q is a literal, so nothing fixes its placeholder T: convert one (`%s(T(x), y)`) (R-07-PARAM-5)",
			name, name)
	case conflict != nil:
		c.errorf(parse.NodeSpan(call), "E_TYPE",
			"arguments typed by placeholder T of %q must have one type: %s and %s (R-07-PARAM-5)",
			name, c.typeName(t), c.typeName(conflict))
	}
}

// mathOrderResult types `Math.abs(x)`, `Math.min(a, b)` and `Math.max(a, b)`
// over a scalar as their argument's type (§17.4: `return T`). Core declares
// one overload per family (Real64, Exact, Discrete), and a qualified call to
// an overloaded package function kept its placeholder result (FX14: a
// Word64's `Math.abs` was untyped and read signed at its binding).
func (c *checker) mathOrderResult(call *parse.CallExpr) *TypeInfo {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok {
		return nil
	}
	obj, ok := m.Object.(*parse.IdentExpr)
	if !ok || obj.Name.Name != "Math" {
		return nil
	}
	if ps := c.cr.Refs[obj]; ps == nil || ps.Kind != SymPackage {
		return nil
	}
	switch {
	case m.Member.Name == "abs" && len(call.Args) == 1:
	case (m.Member.Name == "min" || m.Member.Name == "max") && len(call.Args) == 2:
	default:
		return nil
	}
	for _, a := range call.Args {
		if isLiteralArg(a.Value) {
			continue
		}
		if ti := c.cr.TypeOf[a.Value]; ti != nil && ti.Kind != TkBad && ti.Kind != TkTypeParam {
			return ti
		}
	}
	return nil
}
