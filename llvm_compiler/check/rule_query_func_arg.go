package check

import (
	"fmt"

	"bravac/parse"
)

// ruleQueryFuncProjection rejects a bare function reference passed as a
// Query combinator's projection / predicate argument — `xs.select(doubled)`.
//
// Brava query combinators take an *element-bound expression* (§9.6.2 field
// names resolve from the element; §9.6.3 an alias names it), never a
// function value: there is no function-valued projection in the language.
// Without this rule the checker accepts the bare name under dslPermissive
// and the lowerer emits the function's *address* as each element rather than
// applying it — a silent defined-behaviour breach (finding #295). The arg
// types `TkFunc` only for a bare function reference (Brava has no
// higher-order expressions), so that is the exact discriminator; a genuine
// application `select(doubled(g))` types as the function's return type and is
// untouched.
func (c *checker) ruleQueryFuncProjection(call *parse.CallExpr) {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || !isQueryDSLMethod(mem.Member.Name) {
		return
	}
	for _, a := range call.Args {
		if a.Value == nil {
			continue
		}
		if t := c.cr.TypeOf[a.Value]; t == nil || t.Kind != TkFunc {
			continue
		}
		ref := "a function"
		if id, ok := a.Value.(*parse.IdentExpr); ok {
			ref = fmt.Sprintf("the function %q", id.Name.Name)
		}
		c.errorf(parse.NodeSpan(a.Value), "E_QUERY_FUNC_PROJECTION",
			"a Query %q argument must be an element-bound expression, not %s; "+
				"apply it to the element (e.g. f(<elem>)) or name the element "+
				"with a field or alias",
			mem.Member.Name, ref)
	}
}

// preferElementFields applies R-09-QUERY-2 to a Query combinator call:
// in its arguments a bare name is resolved from the element type first,
// then from the enclosing scope. The resolver, which knows no types,
// bound every name it could find in scope — `select(power)` after `use
// Math` bound Math.power, a function, though the element has a field
// `power`. Here, with the receiver typed, a bare name (not in callee
// position) that names a field of the element type is unbound again, so
// the lowerer reads it from the element like any other element field.
func (c *checker) preferElementFields(call *parse.CallExpr) {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || !isQueryDSLMethod(mem.Member.Name) {
		return
	}
	elem := iterableElemType(c.cr.TypeOf[mem.Object])
	if elem == nil || len(elem.Fields) == 0 {
		return
	}
	fields := map[string]*TypeInfo{}
	for _, f := range elem.Fields {
		fields[f.Name] = f.Type
	}
	for _, a := range call.Args {
		if a.Value == nil {
			continue
		}
		callees := map[*parse.IdentExpr]bool{}
		parse.Walk(a.Value, func(n parse.Node) {
			if ce, ok := n.(*parse.CallExpr); ok {
				if id, ok := ce.Func.(*parse.IdentExpr); ok {
					callees[id] = true
				}
			}
		})
		parse.Walk(a.Value, func(n parse.Node) {
			id, ok := n.(*parse.IdentExpr)
			if !ok || callees[id] {
				return
			}
			ft, isField := fields[id.Name.Name]
			if !isField {
				return
			}
			delete(c.cr.Refs, id)
			if ft == nil {
				ft = BadType
			}
			if c.elemFieldIdents == nil {
				c.elemFieldIdents = make(map[*parse.IdentExpr]*TypeInfo)
			}
			c.elemFieldIdents[id] = ft
		})
	}
}

// ruleQueryItField applies R-04-PROP-1's field-read check (E_TYPE, the
// same diagnostic ruleMemberField gives an ordinary `x.f`) to the query
// element `it` (R-09-QUERY-4): in a Query combinator's argument, `it.f`
// names a field of the receiver's element type — a group's declared
// field, or `key` / `value` of a Map's KeyValue(K, V) (R-17-MAP-9). A
// field the element does not declare used to compile and crash at run
// time (finding #625). Arguments of a nested combinator bind their own
// `it` and are checked at that call.
func (c *checker) ruleQueryItField(call *parse.CallExpr) {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || !isQueryDSLMethod(mem.Member.Name) {
		return
	}
	recv := c.cr.TypeOf[mem.Object]
	if recv == nil {
		return
	}
	var elem *TypeInfo
	elemName := ""
	if recv.Kind == TkCollection {
		k, v := mapKeyValue(recv)
		if k != nil && v != nil {
			elem = c.keyValueType([]*TypeInfo{k, v})
			elemName = "KeyValue(" + c.bindTypeName(k) + ", " + c.bindTypeName(v) + ")"
		}
		if elem == nil {
			elem = &TypeInfo{Kind: TkGroup, Fields: []Field{{Name: "key"}, {Name: "value"}}}
		}
	} else {
		elem = iterableElemType(recv)
	}
	if elem == nil || (elem.Kind != TkGroup && elem.Kind != TkClass) || len(elem.Fields) == 0 {
		return
	}
	if elemName == "" {
		elemName = c.bindTypeName(elem)
	}
	nested := map[parse.Node]bool{}
	callees := map[*parse.MemberExpr]bool{}
	for _, a := range call.Args {
		if a.Value == nil {
			continue
		}
		parse.Walk(a.Value, func(n parse.Node) {
			ce, ok := n.(*parse.CallExpr)
			if !ok {
				return
			}
			if m, ok := ce.Func.(*parse.MemberExpr); ok {
				callees[m] = true
				if isQueryDSLMethod(m.Member.Name) {
					for _, na := range ce.Args {
						if na.Value != nil {
							parse.Walk(na.Value, func(x parse.Node) { nested[x] = true })
						}
					}
				}
			}
		})
	}
	for _, a := range call.Args {
		if a.Value == nil {
			continue
		}
		parse.Walk(a.Value, func(n parse.Node) {
			m, ok := n.(*parse.MemberExpr)
			if !ok || nested[m] || callees[m] {
				return
			}
			id, ok := m.Object.(*parse.IdentExpr)
			if !ok || id.Name.Name != "it" || c.cr.Refs[id] != nil {
				return
			}
			for _, f := range elem.Fields {
				if f.Name == m.Member.Name {
					return
				}
			}
			c.errorf(m.Member.Span, "E_TYPE",
				"%s has no field %q", elemName, m.Member.Name)
		})
	}
}

// ruleQueryBareNames completes R-09-QUERY-2 for the bare names in a
// Query combinator's arguments: such a name is a field of the element
// (of this combinator or of an enclosing one), the element `it`, an alias
// bound by `.from`, or a name in scope. The resolver tolerates every bare
// name under dslPermissive because it cannot type the element; here, with
// the receivers typed, a name that is none of these is
// E_UNRESOLVED_IDENTIFIER, as outside a query (finding #641). outer holds
// the names the enclosing combinators bind. A receiver whose element type
// is unknown binds names the checker cannot see, so its arguments are left
// alone.
func (c *checker) ruleQueryBareNames(call *parse.CallExpr, outer map[string]bool) {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || !isQueryDSLMethod(mem.Member.Name) {
		return
	}
	elem := iterableElemType(c.cr.TypeOf[mem.Object])
	if elem == nil || elem.Kind == TkBad || elem.Kind == TkTypeParam {
		return
	}
	known := map[string]bool{"it": true}
	for n := range outer {
		known[n] = true
	}
	for _, f := range elem.Fields {
		known[f.Name] = true
	}
	// Aliases bound by a `.from(a, ...)` earlier in the chain.
	for o := mem.Object; o != nil; {
		ce, ok := o.(*parse.CallExpr)
		if !ok {
			break
		}
		m, ok := ce.Func.(*parse.MemberExpr)
		if !ok {
			break
		}
		if m.Member.Name == "from" {
			for _, a := range ce.Args {
				if id, ok := a.Value.(*parse.IdentExpr); ok {
					known[id.Name.Name] = true
				}
			}
		}
		o = m.Object
	}
	nested := map[parse.Node]bool{}
	var inner []*parse.CallExpr
	callees := map[*parse.IdentExpr]bool{}
	for _, a := range call.Args {
		if a.Value == nil {
			continue
		}
		parse.Walk(a.Value, func(n parse.Node) {
			ce, ok := n.(*parse.CallExpr)
			if !ok {
				return
			}
			if id, ok := ce.Func.(*parse.IdentExpr); ok {
				callees[id] = true
			}
			if m, ok := ce.Func.(*parse.MemberExpr); ok && isQueryDSLMethod(m.Member.Name) && !nested[ce] {
				inner = append(inner, ce)
				for _, na := range ce.Args {
					if na.Value != nil {
						parse.Walk(na.Value, func(x parse.Node) { nested[x] = true })
					}
				}
			}
		})
	}
	for _, a := range call.Args {
		if a.Value == nil {
			continue
		}
		parse.Walk(a.Value, func(n parse.Node) {
			id, ok := n.(*parse.IdentExpr)
			if !ok || nested[id] || callees[id] || known[id.Name.Name] {
				return
			}
			if c.cr.Refs[id] != nil || c.elemFieldIdents[id] != nil ||
				isIntrinsicallyResolvedIdent(id.Name.Name) {
				return
			}
			c.errorf(parse.NodeSpan(id), "E_UNRESOLVED_IDENTIFIER",
				"unresolved identifier %q: it is neither a field of the query element %s nor a name in scope (R-09-QUERY-2)",
				id.Name.Name, c.bindTypeName(elem))
		})
	}
	for _, ce := range inner {
		c.ruleQueryBareNames(ce, known)
	}
}

// ruleQueryAverageReal: `average` exists for a real projection only (finding
// #837, R-17-QUERY-5): the mean divides, and integer `/` is E_NEQ_OPERATOR
// (R-02-ARITH). The chain form `xs.average(proj)` of an integer projection
// (the element `it`, a field of the element, or an expression of known type)
// is rejected as the function form is (R-07-PARAM-3). A projection whose type
// the checker cannot see is left alone.
func (c *checker) ruleQueryAverageReal(call *parse.CallExpr) {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || mem.Member.Name != "average" || len(call.Args) != 1 || call.Args[0].Value == nil {
		return
	}
	arg := call.Args[0].Value
	elem := iterableElemType(c.cr.TypeOf[mem.Object])
	var pt *TypeInfo
	if id, ok := arg.(*parse.IdentExpr); ok && elem != nil {
		if id.Name.Name == "it" {
			pt = elem
		}
		for _, f := range elem.Fields {
			if f.Name == id.Name.Name {
				pt = f.Type
			}
		}
	}
	if pt == nil {
		pt = c.cr.TypeOf[arg]
	}
	if pt == nil {
		return
	}
	switch pt.Kind {
	case TkRange, TkIntegral, TkCountable, TkByte:
		c.errorf(parse.NodeSpan(arg), "E_CONTRACT_MISSING",
			"the projection of \"average\" has type %s, which does not satisfy contract Approximate or Exact: `average` exists for a real projection only, integer `/` being E_NEQ_OPERATOR (R-07-PARAM-3, R-02-ARITH)",
			c.typeName(pt))
	}
}
