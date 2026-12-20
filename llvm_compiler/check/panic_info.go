package check

import "bravac/parse"

// HandlerKeepsInfo reports whether the handler of st may keep its `info`
// binding beyond the handler: anything but a read in place. A read in place
// is `info.source`, `info.line`, `info.utc_microseconds` (scalars and the
// static name of the raising function), `count(info.stack)`,
// `count(info.suppressed)`, and a `for` over `info.stack` (whose elements
// are static function names).
//
// The handler's info is a copy of the task's reserved panic block, which
// every later raise of the task reuses (R-00-MUTABLE-17: a value a holder
// keeps never changes under it). A handler that reads in place gets its
// copy in its own frame and allocates nothing; one that may keep it gets a
// heap copy, which the no-allocation profile counts as an allocation
// (R-14-NOALLOC-3). The checker (alloc.go) and the lowerer
// (lower/panic_info.go) decide by this one function.
func HandlerKeepsInfo(cr *CheckResult, st *parse.TryStmt) bool {
	if st == nil || st.InfoVar.Name == "" || st.InfoVar.Name == "_" {
		return false
	}
	scope := cr.Scopes[st]
	if scope == nil {
		return true
	}
	syms := scope.Symbols[st.InfoVar.Name]
	if len(syms) == 0 {
		return true
	}
	sym := syms[0]
	isInfo := func(e parse.Expr) bool {
		id, ok := e.(*parse.IdentExpr)
		return ok && cr.Refs[id] == sym
	}
	member := func(e parse.Expr, names ...string) (*parse.IdentExpr, bool) {
		me, ok := e.(*parse.MemberExpr)
		if !ok || !isInfo(me.Object) {
			return nil, false
		}
		for _, n := range names {
			if me.Member.Name == n {
				return me.Object.(*parse.IdentExpr), true
			}
		}
		return nil, false
	}
	inPlace := map[*parse.IdentExpr]bool{}
	var uses []*parse.IdentExpr
	visit := func(n parse.Node) {
		switch x := n.(type) {
		case *parse.MemberExpr:
			if id, ok := member(x, "source", "line", "utc_microseconds"); ok {
				inPlace[id] = true
			}
		case *parse.CallExpr:
			if fid, ok := x.Func.(*parse.IdentExpr); ok && fid.Name.Name == "count" && len(x.Args) == 1 {
				if id, ok := member(x.Args[0].Value, "stack", "suppressed"); ok {
					inPlace[id] = true
				}
			}
		case *parse.ForStmt:
			if id, ok := member(x.Iter, "stack"); ok {
				inPlace[id] = true
			}
		case *parse.IdentExpr:
			if cr.Refs[x] == sym {
				uses = append(uses, x)
			}
		}
	}
	if st.Handler != nil {
		parse.Walk(st.Handler, visit)
	}
	if st.HandlerCase != nil {
		parse.Walk(st.HandlerCase, visit)
	}
	for _, id := range uses {
		if !inPlace[id] {
			return true
		}
	}
	return false
}
