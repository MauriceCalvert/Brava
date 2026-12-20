package check

import (
	"bravac/parse"
)

// ---- a rebinding through any function (R-00-MUTABLE-18 rule 2) -------------
//
// `x = f(…, x, …)`: the call's result replaces the binding's value, and
// the compiler hands the old value to f as its sole holder (operator
// ruling 2026-12-18, finding #2285). Two consequences for the checker:
//
//   - R-00-MUTABLE-21: an argument that is the rebound binding itself is
//     not a borrow that could outlive the call. Whatever f keeps of it is
//     the binding's new value (or a holder the binding's own copy-if-
//     shared then separates from, rule 2), so f retaining that parameter
//     is no escape (as for a template rebinding, selfTemplateFrom).
//   - R-00-MUTABLE-20 rule 10: inside a `try` body or a `with` body with a
//     `when panic` handler, such a rebinding of a `mutable` binding through
//     a declared function makes the binding dead in the handler and after
//     the construct until it is reassigned, as a loan does: f held the
//     value when it panicked and may have half-updated it.

// selfRebindArgs is, when st rebinds a binding x to a call naming x as a
// whole argument, `x = f(…, x, …)`, those argument expressions; nil
// otherwise. A template constructor's own `from` is selfTemplateFrom's.
func (c *checker) selfRebindArgs(st *parse.NameBindStmt) map[parse.Expr]bool {
	call, ok := st.RHS.(*parse.CallExpr)
	if !ok || call.CtorTemplate {
		return nil
	}
	lhs, ok := st.LHS.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	ls := c.cr.Refs[lhs]
	if ls == nil {
		return nil
	}
	var out map[parse.Expr]bool
	for _, a := range call.Args {
		if a.Mutable {
			continue
		}
		if id, ok := a.Value.(*parse.IdentExpr); ok && c.cr.Refs[id] == ls {
			if out == nil {
				out = map[parse.Expr]bool{}
			}
			out[a.Value] = true
		}
	}
	return out
}

// rebindTakesValue reports whether st is a rebinding of the `mutable`
// binding sym (of collection or class type) through a call of a declared
// function that takes the binding's value: `x = f(…, x, …)`, f a function
// with a Brava body, Core or the program's, not a template constructor
// (whose in-place closing construction raises nothing, rebind.go). These
// are the rebindings the compiler may hand the value to f by move.
func (c *checker) rebindTakesValue(st *parse.NameBindStmt) *Symbol {
	if len(c.selfRebindArgs(st)) == 0 {
		return nil
	}
	call := st.RHS.(*parse.CallExpr)
	if c.isFunctionValueCall(call) {
		return nil
	}
	fd := c.retentionCallee(call)
	if fd == nil || fd.IsSeparate || fd.IntrinsicName != "" || fd.IsExternal || (fd.Ctor != nil && fd.Ctor.Template) {
		return nil
	}
	sym, ok := c.mutableBindingOf(st.LHS)
	if !ok || sym.Type == nil || !mutableOwnerKind(sym.Type.Kind) {
		return nil
	}
	return sym
}

// reboundIn adds to lent the `mutable` bindings b rebinds through a call
// that takes their value (rebindTakesValue).
func (w *panicLoanWalk) reboundIn(b *parse.Block, lent map[*Symbol]bool) {
	parse.Walk(b, func(n parse.Node) {
		st, ok := n.(*parse.NameBindStmt)
		if !ok {
			return
		}
		if sym := w.c.rebindTakesValue(st); sym != nil {
			lent[sym] = true
		}
	})
}

// rebindCallArg reports whether value is a direct argument of call.
func (c *checker) rebindCallArg(call *parse.CallExpr, value parse.Expr) bool {
	for _, a := range call.Args {
		if a.Value == value {
			return true
		}
	}
	return false
}
