package check

import "bravac/parse"

// Loans of handle-carrying values (finding #811), the strict rules the
// featherweight core's `Check.checkLoanCall` states (rationale 27 §8):
//
//   - a `mutable` argument whose type carries a handle (a Releasable class
//     or a collection of one, R-15-WITH-16) is lent at exactly its
//     parameter's type: the copy-back conforms the final value at the
//     lender's type, and a final conformed at a wider type could fail that
//     range check after some lenders were copied back, with the handles of
//     the rest in flight;
//   - a call that lends handles lends only handle carriers and takes
//     handle-free value arguments: every `mutable` parameter of the callee
//     carries a handle and no other parameter does;
//   - a `try` body lends no owner declared outside it (the lender is a
//     touched owner, which a `try` body leaves untouched). A loop body may
//     lend an owner of the enclosing block: each iteration's loan is the
//     straight-line loan repeated, and the chapter 15 builder `open_all`
//     does exactly that (finding #2279, decision 2026-12-18).
//
// Each is E_TYPE.
func (c *checker) ruleLoanHandles(fd *parse.FunctionDecl) {
	if fd == nil || fd.Body == nil || c.inRuntimeUnit() { // (Core too, #3471)
		return
	}
	var bodies []parse.Span // `try` bodies of fd
	parse.Walk(fd.Body, func(n parse.Node) {
		if s, ok := n.(*parse.TryStmt); ok && s.Body != nil {
			bodies = append(bodies, s.Body.Span)
		}
	})
	within := func(a, b parse.Span) bool { return b.Start <= a.Start && a.End <= b.End }
	parse.Walk(fd.Body, func(n parse.Node) {
		ce, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		id, ok := ce.Func.(*parse.IdentExpr)
		if !ok {
			return
		}
		sym := c.cr.Refs[id]
		if sym == nil {
			return
		}
		callee, ok := sym.Decl.(*parse.FunctionDecl)
		if !ok || sym.Type == nil || sym.Type.Kind != TkFunc || len(sym.Type.Params) != len(callee.Params) {
			return
		}
		pts := sym.Type.Params
		lends := false
		for i, p := range callee.Params {
			if p.Mutable && c.containsRelTI(pts[i], map[*TypeInfo]bool{}) {
				lends = true
			}
		}
		if !lends {
			return
		}
		for i, p := range callee.Params {
			carries := c.containsRelTI(pts[i], map[*TypeInfo]bool{})
			if p.Mutable != carries {
				c.errorf(ce.Span, "E_TYPE",
					"a call of %s lends handles, so every `mutable` parameter of %s carries a handle and no other parameter does (%s does not) (#811, R-15-WITH-16)",
					callee.Name.Name, callee.Name.Name, p.Name.Name)
				return
			}
		}
		for i, a := range ce.Args {
			pi := i
			if a.Name.Name != "" {
				pi = -1
				for j, p := range callee.Params {
					if p.Name.Name == a.Name.Name {
						pi = j
					}
				}
			}
			if pi < 0 || pi >= len(pts) || !a.Mutable {
				continue
			}
			lid, ok := a.Value.(*parse.IdentExpr)
			if !ok {
				continue
			}
			lsym := c.cr.Refs[lid]
			if lsym == nil {
				continue
			}
			if lsym.Type != pts[pi] && DisplayName(c.cr, lsym.Type) != DisplayName(c.cr, pts[pi]) {
				c.errorf(a.Span, "E_TYPE",
					"%s lends handles at type %s, not the parameter type %s: a lender of handles has exactly its parameter's type (#811, R-15-WITH-16)",
					lid.Name.Name, DisplayName(c.cr, lsym.Type), DisplayName(c.cr, pts[pi]))
			}
			if lsym.Decl == nil {
				continue
			}
			decl := parse.NodeSpan(lsym.Decl)
			for _, b := range bodies {
				if within(ce.Span, b) && !within(decl, b) {
					c.errorf(a.Span, "E_TYPE",
						"%s is lent inside a `try` body but owned outside it: a `try` body lends no owner of the enclosing block (#811, R-15-WITH-16)",
						lid.Name.Name)
					break
				}
			}
		}
	})
}
