package core

import (
	"sort"

	"bravac/check"
	"bravac/parse"
)

// chainSum (finding #863, R-17-QUERY-32): the chain form `xs.sum(it)` (also
// `xs.sum(it.f)`, `xs.from(e).where(..).sum(e.f)`) of an integer projection is
// the function form `sum(xs, f)` of the same source: a call of the instance of
// `Query.sum` at the element type T and the projection's type N, whose require
// `count(xs) <= BOUND` the caller's own require discharges and whose ensure
// gives the result its computed range (sumContract). The projection is an
// expression over the element (`it`, a field of it, the binder), so it has no
// obligation: the function value passed is one of type function(T) return N.
// BOUND is read from the receiver by callerCountBound (a parameter with a
// `require count(xs) <= n`, else MAX_LENGTH). ok is false when the call is not
// that form; it then stays the opaque call it was.
func (t *translator) chainSum(c *parse.CallExpr) (T, bool) {
	m, ok := c.Func.(*parse.MemberExpr)
	if !t.proof || !ok || m.Member.Name != "sum" || len(c.Args) != 1 || !positionalArgs(c) || t.px.importing {
		return nil, false
	}
	rt := t.typeOf(m.Object)
	if rt == nil || rt.Kind != check.TkSequence {
		if lt := t.chainListType(m.Object); lt != nil {
			rt = lt
		} else if ct := t.chainSeqType(m.Object, 0); ct != nil {
			rt = ct
		} else {
			return nil, false
		}
	}
	if rt.Kind != check.TkSequence || hasTypeParam(rt, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	elem := typeArg(rt, rt.Elem, 0)
	if elem == nil || elem.Kind == check.TkBad || hasTypeParam(elem, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	ti := t.projectionType(m.Object, c.Args[0].Value, elem)
	if ti == nil {
		return nil, false
	}
	if _, _, isInt := intBounds(ti); !isInt {
		return nil, false
	}
	var fds []*parse.FunctionDecl
	for fd, pkg := range t.px.libPkg {
		if pkg == "Query" && fd.Name.Name == "sum" && len(fd.Params) == 2 && hasBody(fd) {
			fds = append(fds, fd)
		}
	}
	sort.Slice(fds, func(i, j int) bool { return parse.NodeSpan(fds[i]).Start < parse.NodeSpan(fds[j]).Start })
	for _, fd := range fds {
		cr := t.px.crOf(fd)
		if cr == nil || cr.Symbols[fd] == nil || cr.Symbols[fd].Type == nil {
			continue
		}
		ft := cr.Symbols[fd].Type
		if ft.Kind != check.TkFunc || len(ft.Returns) != 1 || ft.Returns[0].Kind != check.TkIntegral {
			continue // the real-projection overloads
		}
		fnTy := &check.TypeInfo{Kind: check.TkFunc, Params: []*check.TypeInfo{elem}, Returns: []*check.TypeInfo{ti}}
		as := []parse.Expr{m.Object, c.Args[0].Value}
		savedAt := t.px.callAt
		t.px.callAt = t.at(c)
		t.argTyOver = []*check.TypeInfo{rt, fnTy}
		inst, ok := t.instanceAt(fd, cr.Symbols[fd], nil, as, false)
		t.argTyOver = nil
		t.px.callAt = savedAt
		if !ok {
			return nil, false
		}
		proj := eOpaque(t.ty(fnTy, c), nil, "the projection of a query chain", "", true)
		return eCall(inst, []T{t.expr(m.Object), proj}), true
	}
	return nil, false
}
