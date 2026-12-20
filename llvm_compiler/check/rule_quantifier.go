package check

import "bravac/parse"

// ruleQuantifierNested enforces two rules of the `any` / `all` terminals,
// which a quantifier `all x in xs: p` / `some x in xs: p` is the chain of
// (the parser desugars it to `xs.from(x).all(p)` / `xs.from(x).any(p)` with
// CallExpr.Quant set, so the body is that call's predicate argument):
//
//   - the predicate is Boolean (R-09-QUANT-1, R-17-QUERY-24/25): a number,
//     character, string or enumeration is E_TYPE. The element a `.from`
//     name binds is typed (typeQueryBinder), so a bare binder of a
//     non-Boolean element is judged like any other expression.
//   - R-09-QUANT-5: the body of a quantifier holds no other quantifier. The
//     inner quantifier (which may use the outer element) is written as a
//     call of a function that holds it. A nested query chain
//     (`xs.from(x).all(ys.from(y).any(y >= x))`, R-09-QUERY-3) is not a
//     quantifier and is allowed.
func (c *checker) ruleQuantifierNested(call *parse.CallExpr) {
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok || (mem.Member.Name != "any" && mem.Member.Name != "all") || len(call.Args) != 1 ||
		call.Args[0].Name.Name != "" || call.Args[0].Value == nil {
		return
	}
	if call.Quant == "" && (c.cr.MethodOverload[call] != nil || c.cr.Overload[call] != nil) {
		return // a class's own method of that name, not the query terminal
	}
	body := call.Args[0].Value
	ti := c.cr.TypeOf[body]
	if id, ok := body.(*parse.IdentExpr); ok && (ti == nil || ti.Kind == TkBad) && c.cr.Refs[id] == nil && id.Name.Name == "it" {
		// the implicit element `it` as the whole predicate: the
		// receiver's element type
		ti = c.queryReceiverElem(mem.Object)
	}
	if ti != nil && isClearlyNotBoolean(ti) {
		what, rule := "the predicate of `"+mem.Member.Name+"`", "R-17-QUERY-24"
		if mem.Member.Name == "all" {
			rule = "R-17-QUERY-25"
		}
		if call.Quant != "" {
			what, rule = "the body of a quantifier", "R-09-QUANT-1"
		}
		c.errorf(parse.NodeSpan(body), "E_TYPE",
			"%s is Boolean, got %s: write a comparison (%s)",
			what, DisplayName(c.cr, ti), rule)
	}
	if call.Quant == "" {
		return
	}
	parse.Walk(body, func(n parse.Node) {
		inner, ok := n.(*parse.CallExpr)
		if !ok || inner.Quant == "" {
			return
		}
		c.errorf(inner.Span, "E_QUANTIFIER_NESTED",
			"a quantifier cannot appear in the body of another quantifier: move the inner `%s` into a function and call it (R-09-QUANT-5)",
			inner.Quant)
	})
}
