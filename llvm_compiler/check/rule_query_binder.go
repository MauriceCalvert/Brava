package check

import "bravac/parse"

// queryReceiverElem is the element type of a query call's receiver (the
// source collection or the previous step's result), nil when the checker
// cannot see it.
func (c *checker) queryReceiverElem(recv parse.Expr) *TypeInfo {
	t := c.cr.TypeOf[recv]
	if t == nil || t.Kind == TkBad {
		t = c.cr.ExprTypes[recv] // a step of a chain: the previous step's List
	}
	if t == nil || t.Kind == TkBad {
		t = c.chainSourceType(recv) // a chain over an Iterable value: its source's
	}
	el := iterableElemType(t)
	if el == nil || el.Kind == TkBad || el.Kind == TkTypeParam {
		return nil
	}
	return el
}

// chainKeepsElement reports whether the steps of the chain between its
// `.from(binder)` and the step `call` leave the element unchanged, so the
// binder still names the element `call`'s receiver yields (R-09-QUERY-3).
func chainKeepsElement(call *parse.CallExpr) bool {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok {
		return false
	}
	for x := m.Object; ; {
		ce, ok := x.(*parse.CallExpr)
		if !ok {
			return false
		}
		cm, ok := ce.Func.(*parse.MemberExpr)
		if !ok {
			return false
		}
		if cm.Member.Name == "from" {
			return true
		}
		if !isElementPreservingDSL(cm.Member.Name) {
			return false
		}
		x = cm.Object
	}
}

// typeQueryBinder gives the element name a `.from(name)` binds (R-09-QUERY-3)
// the type of the element, at every read of it in the arguments of a step
// whose receiver still yields that element (a step after a projection or an
// aggregation binds a different element, which the checker does not name:
// the binder stays untyped there). The rest of the checker then sees the
// binder as it sees any typed name: a field read through it is checked, and
// a predicate that reads it is judged by its type (R-09-QUANT-1).
func (c *checker) typeQueryBinder(call *parse.CallExpr) {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || !isQueryDSLMethod(mem.Member.Name) {
		return
	}
	binder := chainBinder(call)
	if binder == "" || !chainKeepsElement(call) {
		return
	}
	el := c.queryReceiverElem(mem.Object)
	if el == nil {
		return
	}
	for _, a := range call.Args {
		if a.Value == nil {
			continue
		}
		parse.Walk(a.Value, func(n parse.Node) {
			id, ok := n.(*parse.IdentExpr)
			if !ok || id.Name.Name != binder || c.cr.Refs[id] != nil {
				return
			}
			if c.elemFieldIdents == nil {
				c.elemFieldIdents = make(map[*parse.IdentExpr]*TypeInfo)
			}
			c.elemFieldIdents[id] = el
		})
	}
}

// chainSourceType is the type of the source a chain of element-preserving
// steps starts from (`src.from(x).where(...)`: src's), nil when recv is no
// such chain. The checker records no type for the `from` step of a source
// that is an Iterable value, so the binder takes the source's element.
func (c *checker) chainSourceType(recv parse.Expr) *TypeInfo {
	for x := recv; ; {
		ce, ok := x.(*parse.CallExpr)
		if !ok {
			return nil
		}
		cm, ok := ce.Func.(*parse.MemberExpr)
		if !ok || !isElementPreservingDSL(cm.Member.Name) {
			return nil
		}
		if cm.Member.Name == "from" {
			return c.cr.TypeOf[cm.Object]
		}
		x = cm.Object
	}
}
