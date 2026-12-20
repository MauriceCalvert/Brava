package check

import "bravac/parse"

// multiYieldTypes returns the element types of a call of a multi-value
// yield function (`yield T, U`, R-11-YIELD-2), or nil when e is no such
// call. Each element of the stream is the tuple of those values.
func (c *checker) multiYieldTypes(e parse.Expr) []*TypeInfo {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return nil
	}
	fd := c.calleeDecl(call)
	sym := c.cr.Overload[call]
	if fd == nil {
		// the method form `a.zip(b)`: the function its overload names
		for _, s := range []*Symbol{c.cr.MethodOverload[call], c.cr.ForeignMethods[call], c.cr.CoreMethodOverload[call]} {
			if s != nil {
				if d, ok := s.Decl.(*parse.FunctionDecl); ok {
					fd, sym = d, s
					break
				}
			}
		}
	}
	if m, ok := call.Func.(*parse.MemberExpr); ok && fd == nil && c.scope != nil {
		// the method form `a.zip(b)` the checker left unbound: the visible
		// multi-value yield function of that name taking a first
		if obj, ok := m.Object.(*parse.IdentExpr); !ok || c.cr.Refs[obj] == nil || c.cr.Refs[obj].Kind != SymPackage {
			for _, s := range c.scope.LookupAll(m.Member.Name) {
				if d, ok := s.Decl.(*parse.FunctionDecl); ok && d.Yields && len(d.Returns) >= 2 && len(d.Params) == len(call.Args)+1 {
					fd, sym = d, s
					break
				}
			}
		}
	}
	if fd == nil || !fd.Yields || len(fd.Returns) < 2 {
		return nil
	}
	if sym == nil {
		if id, ok := call.Func.(*parse.IdentExpr); ok {
			sym = c.cr.Refs[id]
		}
	}
	out := make([]*TypeInfo, len(fd.Returns))
	for i := range fd.Returns {
		if sym != nil && sym.Type != nil && i < len(sym.Type.Returns) {
			out[i] = sym.Type.Returns[i]
		}
	}
	if t := c.cr.TypeOf[call]; t != nil && t.Kind != TkBad {
		out[0] = t // the call's own (instantiated) element type
	}
	// A type parameter takes the element type of the List argument it
	// is the element of (`indexed(s: List(T)) yield Position(s), T`).
	if sym != nil && sym.Type != nil {
		bind := map[string]*TypeInfo{}
		for j, pt := range sym.Type.Params {
			if j >= len(call.Args) || pt == nil || pt.Kind != TkSequence {
				continue
			}
			pe, ae := seqElementType(pt), seqElementType(c.cr.TypeOf[call.Args[j].Value])
			if pe != nil && pe.Kind == TkTypeParam && ae != nil {
				bind[pe.ParamName] = ae
			}
		}
		for i, t := range out {
			if t != nil && t.Kind == TkTypeParam && bind[t.ParamName] != nil {
				out[i] = bind[t.ParamName]
			}
		}
	}
	return out
}

// yieldCalleeName names the function a yield call calls, for a diagnostic.
func (c *checker) yieldCalleeName(e parse.Expr) string {
	if call, ok := e.(*parse.CallExpr); ok {
		if fd := c.calleeDecl(call); fd != nil {
			return lit(fd.Name.Name)
		}
	}
	return "the function"
}

// ruleMultiYieldPlace enforces R-11-YIELD-2: a call of a multi-value
// yield function (`yield T, U`) is consumed by destructuring in a `for`
// (`for a, b in zip(xs, ys)`); its stream has no one element type, so
// anywhere else — bound to a List, passed, returned, a chain's source —
// it is E_TYPE (finding #1265).
func (c *checker) ruleMultiYieldPlace(call *parse.CallExpr) {
	if c.forIterCalls[call] {
		return
	}
	ts := c.multiYieldTypes(call)
	if ts == nil {
		return
	}
	name := c.yieldCalleeName(call)
	if m, ok := call.Func.(*parse.MemberExpr); ok {
		name = lit(m.Member.Name)
	}
	c.errorf(parse.NodeSpan(call), "E_TYPE",
		"%s yields %d values per element: its stream is consumed only by a `for` with one loop variable per value, never bound or passed as a value (R-11-YIELD-2)",
		name, len(ts))
}
