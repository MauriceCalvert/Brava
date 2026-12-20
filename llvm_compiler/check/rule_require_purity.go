package check

import "bravac/parse"

// checkRequirePurity enforces R-11-REQUIRE-4 / §11.4: `require` and
// `ensure` expressions must be pure. The resolver only links their
// identifiers (resolve.go); nothing checked that a precondition does not
// reach an impure function. After brief 80 made `is separate` slots impure
// leaves and computePurity propagates impurity one level to same-package
// callers, the data needed to enforce this exists — a precondition that
// calls an impure function (an impure built-in, a separate slot, or a
// user function computePurity marked impure) is now rejected E_TYPE.
//
// Runs as its own pass (Check, after computePurity) because cr.PurityOf is
// not yet populated during the main rule walk. Emits at the offending
// call's span. The qualified `Pkg.f(...)` separate-slot case is not caught
// here — consistent with computePurity's same-package-only propagation.
func (c *checker) checkRequirePurity() {
	walkDecls(c.file, func(fd *parse.FunctionDecl) {
		for _, req := range append(append([]parse.Expr{}, fd.Requires...), fd.Ensures...) {
			if call := c.firstImpureCall(req); call != nil {
				c.errorf(call.Span, "E_TYPE",
					"require/ensure expression must be pure (R-11-REQUIRE-4); "+
						"it calls an impure function")
			}
		}
		// R-10-INVARIANT-2: a loop invariant is a pure Boolean
		w := &astWalker{stmtPred: func(s parse.Stmt) bool {
			var invs []parse.Expr
			switch st := s.(type) {
			case *parse.WhileStmt:
				invs = st.Invariants
			case *parse.ForStmt:
				invs = st.Invariants
			}
			for _, inv := range invs {
				if call := c.firstImpureCall(inv); call != nil {
					c.errorf(call.Span, "E_TYPE",
						"a loop invariant must be pure (R-10-INVARIANT-2); it calls an impure function")
				}
			}
			return false
		}}
		w.walkBlock(fd.Body)
	})
}

// firstImpureCall returns the first call to an impure callee within e, or
// nil when the expression is pure.
func (c *checker) firstImpureCall(e parse.Expr) *parse.CallExpr {
	var found *parse.CallExpr
	w := &astWalker{exprPred: func(ex parse.Expr) bool {
		if call, ok := ex.(*parse.CallExpr); ok && c.isImpureCallee(call) {
			found = call
			return true
		}
		return false
	}}
	w.walkExpr(e)
	return found
}

// isImpureCallee reports whether a call's resolved callee is impure: an
// impure built-in (send / receive / …), an Io call, an `is separate` slot, or
// a user function computePurity classified impure (PurityOf == false).
func (c *checker) isImpureCallee(call *parse.CallExpr) bool {
	if _, io := IoCallee(call, c.cr); io {
		return true
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	if impureNames[id.Name.Name] {
		return true
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil {
		return false
	}
	if fd.IsSeparate {
		return true
	}
	if pure, ok := c.cr.PurityOf[fd]; ok && !pure {
		return true
	}
	return false
}
