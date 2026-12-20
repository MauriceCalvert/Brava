package check

import (
	"fmt"

	"bravac/parse"
)

// checkDestructureResults checks a destructuring of a call of a declared
// function (R-11-RET-4, finding #1123): it has one target per result,
// and each result binds to its target as a declaration or an assignment
// binds its value (R-04-ANNOT-1, R-02-CONV-1). Neither was checked: a
// missing target dropped a result, a surplus one read past the results,
// and a result of another type was bound to the target's storage (a
// 128-bit result to a 64-bit target, a String to an integer). A
// generic callee's results are taken under the type arguments its
// arguments bind (instantiatedCallResult); a result still naming a type
// parameter is not judged.
func (c *checker) checkDestructureResults(st *parse.DestructureStmt) {
	call, ok := st.RHS.(*parse.CallExpr)
	if !ok {
		return
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.callTargetSym(call)
	}
	if sym == nil || sym.Kind != SymFunction || sym.Decl == nil || sym.Type == nil || sym.Type.Kind != TkFunc {
		return
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.Yields || calleeName(call.Func) == "channel" {
		return // a generator's stream; channel() is checkChannelEnds'
	}
	if c.callbackReceive(call) {
		return // a callback's several parameters (R-16-CB-2)
	}
	rets := sym.Type.Returns
	if len(rets) != len(st.Names) {
		c.errorf(st.Span, "E_TYPE",
			"%s returns %d value(s); the destructuring names %d target(s): one target per result, `_` for a result not kept (R-11-RET-4)",
			lit(fd.Name.Name), len(rets), len(st.Names))
		return
	}
	for i, name := range st.Names {
		if name.Name == "_" {
			continue
		}
		var to *TypeInfo
		if i < len(st.Types) && st.Types[i] != nil {
			to = c.cr.TypeOf[st.Types[i]]
		} else if s := c.scope.Lookup(name.Name); s != nil {
			to = s.Type
		}
		from := c.instantiatedCallResult(call, rets[i])
		if to == nil || from == nil || mentionsTypeParam(from) || mentionsTypeParam(to) {
			continue
		}
		if c.bindCompatible(&parse.IdentExpr{}, from, to) {
			continue
		}
		tn, fn := c.bindTypeName(to), c.bindTypeName(from)
		if tn == fn {
			tn, fn = c.qualifiedTypeName(to, tn), c.qualifiedTypeName(from, fn)
		}
		c.errorf(name.Span, "E_TYPE",
			"destructuring target %s expects %s, got %s, result %d of %s; there is no implicit conversion (R-02-CONV-1, R-11-RET-4)",
			lit(name.Name), tn, fn, i+1, lit(fd.Name.Name))
	}
}

// checkForwardedResults checks `return f(…)` in a function of several
// results (the call-site proxy, R-11-RET-3): each of f's results binds
// to the function's own result in its position (R-02-CONV-1, finding
// #1123), as each value of `return a, b` does (checkReturnBindings).
func (c *checker) checkForwardedResults(st *parse.ReturnStmt) {
	fd := c.currentFn
	if fd == nil || fd.Yields || len(st.Values) != 1 {
		return
	}
	own := c.cr.Symbols[fd]
	if own == nil || own.Type == nil || len(own.Type.Returns) < 2 {
		return
	}
	call, ok := st.Values[0].(*parse.CallExpr)
	if !ok {
		return
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.callTargetSym(call)
	}
	if sym == nil || sym.Type == nil || sym.Type.Kind != TkFunc || len(sym.Type.Returns) != len(own.Type.Returns) {
		return
	}
	for i, r := range sym.Type.Returns {
		from, to := c.instantiatedCallResult(call, r), own.Type.Returns[i]
		if from == nil || to == nil || mentionsTypeParam(from) || mentionsTypeParam(to) {
			continue
		}
		if c.bindCompatible(&parse.IdentExpr{}, from, to) {
			continue
		}
		c.errorf(parse.NodeSpan(call), "E_TYPE",
			"%s",
			fmt.Sprintf("result %d of %s expects %s, got %s, result %d of the forwarded call; there is no implicit conversion (R-02-CONV-1, R-11-RET-3)",
				i+1, lit(fd.Name.Name), c.bindTypeName(to), c.bindTypeName(from), i+1))
	}
}

// callbackReceive reports a receive from a callback value, which
// delivers the callback's parameters (R-16-CB-2), not a function's
// results.
func (c *checker) callbackReceive(call *parse.CallExpr) bool {
	var recv parse.Expr
	if m, ok := call.Func.(*parse.MemberExpr); ok && c.cr.TypeOf[m.Object] != nil && c.cr.TypeOf[m.Object].Callback != nil {
		recv = m.Object
	} else if len(call.Args) > 0 {
		recv = call.Args[0].Value
	}
	if recv == nil {
		return false
	}
	t := c.cr.TypeOf[recv]
	return t != nil && t.Callback != nil
}
