package check

import "bravac/parse"

// collapsedCollectionOps is the set of collection-mutation operations
// that, after BRIEF 241-4, have a single value-returning form. Calling
// one in statement position (discarding the result) is a silent no-op,
// so it is rejected. `set` is excluded — `s[i] = x` is the assignment
// sugar, not a discardable call.
var collapsedCollectionOps = map[string]bool{
	"append":      true,
	"prepend":     true,
	"insert":      true,
	"put":         true,
	"add":         true,
	"remove":      true,
	"clear":       true,
	"sort":        true,
	"sort_minrun": true,
	"enqueue":     true,
}

// ruleDiscardedResult enforces R-00-MUTABLE-16 (BRIEF 241-4 Stage 2):
// discarding the result of a collection-mutation op is a compile error.
// Under the single value-returning form, `append(s, e)` in statement
// position computes a new collection and throws it away — a silent
// no-op, exactly the class of bug finding #241 set out to remove. The
// correct form is the rebind `s = op(s, …)` (or `_ = op(s, …)` to
// deliberately discard, e.g. to provoke a panic).
//
// Detection keys on the op NAME plus the kind of the first argument
// (the receiver collection) — TkSequence / TkSet / TkCollection — NOT on
// the call's resolved type, which the checker leaves Unit in discard
// position. PriorityQueue (a TkClass) is matched by its own test:
// `enqueue` returns the new queue (R-17-PQ-1, finding #717).
func (c *checker) ruleDiscardedResult(st *parse.ExprStmt) {
	call, ok := st.Expr.(*parse.CallExpr)
	if !ok {
		return
	}
	var name string
	var recv parse.Expr
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		name = fn.Name.Name
		if len(call.Args) >= 1 {
			recv = call.Args[0].Value
		}
	case *parse.MemberExpr:
		name = fn.Member.Name
		recv = fn.Object
	default:
		return
	}
	if !collapsedCollectionOps[name] || recv == nil {
		return
	}
	ti := c.cr.TypeOf[recv]
	if ti == nil {
		return
	}
	isQueue := name == "enqueue" && c.isPriorityQueueType(ti)
	if name == "enqueue" && !isQueue {
		return
	}
	switch {
	case isQueue, ti.Kind == TkSequence, ti.Kind == TkSet, ti.Kind == TkCollection:
		c.errorf(st.Span, "E_DISCARDED_RESULT",
			"the result of `%s` is discarded — collection mutation is "+
				"value-returning (`s = %s(s, …)`); rebind it, or write "+
				"`_ = %s(…)` to discard deliberately (§17.1 R-00-MUTABLE-16)",
			name, name, name)
	}
}

// checkDiscardedPureCalls enforces R-11-DISCARD-2 (finding #435):
// discarding the result of a pure call is a compile error — the call has
// no observable effect. A call statement is pure here when its callee is
// a bodied user function that reaches no effect, transitively, and its
// arguments reach none either. Anything the analysis cannot see into — a
// stdlib, member, external or separate function, a function value — is
// treated as possibly effectful, so only provably pure calls are
// rejected. `_ = f(x)` is the deliberate form.
func (c *checker) checkDiscardedPureCalls() {
	if c.inRuntimeUnit() {
		return
	}
	memo := map[*parse.FunctionDecl]bool{}
	parse.Walk(c.file, func(n parse.Node) {
		st, ok := n.(*parse.ExprStmt)
		if !ok {
			return
		}
		call, ok := st.Expr.(*parse.CallExpr)
		if !ok {
			return
		}
		fd := c.userCallee(call)
		if fd == nil || len(fd.Returns) == 0 || fd.Yields {
			return
		}
		if !c.fnPure(fd, memo) {
			return
		}
		for _, a := range call.Args {
			if ti := c.cr.TypeOf[a.Value]; ti == nil || ti.Kind == TkFunc || c.exprMayHaveEffect(a.Value, memo) {
				return
			}
		}
		c.errorf(st.Span, "E_DISCARDED_RESULT",
			"the result of pure call `%s` is discarded, so the call has no effect; use the result, or write `_ = %s(…)` to discard it deliberately (R-11-DISCARD-2)",
			fd.Name.Name, fd.Name.Name)
	})
}

// userCallee returns the bodied user FunctionDecl a plain call resolves
// to, or nil (member calls, stdlib stubs, externals, separate slots).
func (c *checker) userCallee(call *parse.CallExpr) *parse.FunctionDecl {
	if _, ok := call.Func.(*parse.IdentExpr); !ok {
		return nil
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.cr.Refs[call.Func.(*parse.IdentExpr)]
	}
	if sym == nil || sym.Kind != SymFunction {
		return nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.Body == nil || fd.IsExternal || fd.IsSeparate || fd.IntrinsicName != "" {
		return nil
	}
	return fd
}

// fnPure reports whether fd's body reaches no possibly effectful call.
// Recursion assumes purity on a cycle.
func (c *checker) fnPure(fd *parse.FunctionDecl, memo map[*parse.FunctionDecl]bool) bool {
	if v, ok := memo[fd]; ok {
		return v
	}
	memo[fd] = true
	w := astWalker{exprPred: func(e parse.Expr) bool { return c.callMayHaveEffect(e, memo) }}
	pure := !w.walkBlock(fd.Body)
	memo[fd] = pure
	return pure
}

func (c *checker) exprMayHaveEffect(e parse.Expr, memo map[*parse.FunctionDecl]bool) bool {
	w := astWalker{exprPred: func(x parse.Expr) bool { return c.callMayHaveEffect(x, memo) }}
	return w.walkExpr(e)
}

// callMayHaveEffect: any call that is not to a provably pure user
// function may have an effect.
func (c *checker) callMayHaveEffect(e parse.Expr, memo map[*parse.FunctionDecl]bool) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	if id, ok := call.Func.(*parse.IdentExpr); ok {
		if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymType {
			return false // a conversion or constructor
		}
	}
	fd := c.userCallee(call)
	if fd == nil {
		return true
	}
	return !c.fnPure(fd, memo)
}
