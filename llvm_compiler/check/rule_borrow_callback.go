package check

import (
	"slices"

	"bravac/parse"
)

// Borrows through a function parameter (R-00-MUTABLE-22, finding #2286).
//
// A function that passes one of its `mutable` bindings to a call of its
// own function parameter — `visit(xs)`, `visit` a parameter, `xs`
// `mutable` — lends the binding read-only to whatever function its caller
// passes. Whether that function retains the argument is the passed
// function's record, known at each call site, not in the body: the
// borrow is recorded as a borrow dependency of the function (Callback =
// the parameter, Argument = the callback's parameter), and every call
// site checks it against the function it passes (checkBorrowCallSites).
// A call site that passes its own function parameter inherits the
// dependency; one that passes any other function value, whose record is
// unknown, is rejected. A function with borrow dependencies is called
// directly only: as a value its call sites could not be checked.

// borrowedBinding reports whether a call argument is a `mutable` binding
// of collection or class type passed bare: the read-only borrow
// R-00-MUTABLE-21 checks (mutCheckBorrow).
func (c *checker) borrowedBinding(a parse.Argument) bool {
	if a.Mutable || a.Name.Name != "" {
		return false
	}
	sym, ok := c.mutableBindingOf(a.Value)
	return ok && sym.Type != nil && mutableOwnerKind(sym.Type.Kind)
}

// deferredCallbackBorrow reports whether value, passed to call, is a
// borrow through a function parameter of the function being checked
// whose dependency that function records: its call sites check it.
func (c *checker) deferredCallbackBorrow(call *parse.CallExpr, value parse.Expr) bool {
	fd := c.borrowFn
	if fd == nil || !c.unitBorrowScanned(fd) || c.ownParamCalled(fd, call) < 0 {
		return false
	}
	for _, a := range call.Args {
		if a.Value == value && c.borrowedBinding(a) {
			return true
		}
	}
	return false
}

// unitBorrowScanned reports whether fd's borrows are computed with the
// unit's (unitBorrowDependencies).
func (c *checker) unitBorrowScanned(fd *parse.FunctionDecl) bool {
	c.unitBorrowDependencies()
	_, ok := c.borrowDeps[fd]
	return ok
}

// unitBorrowDependencies computes, to a fixed point, the borrow
// dependencies of every function of the unit with a body. A function's
// entry is present (possibly empty) once it is scanned. A library unit,
// which skips the mutable discipline in its own bodies, records its
// borrows all the same, so its callers are checked; the runtime records
// none.
func (c *checker) unitBorrowDependencies() map[*parse.FunctionDecl][]RetentionDependency {
	if c.borrowDeps != nil {
		return c.borrowDeps
	}
	deps := map[*parse.FunctionDecl][]RetentionDependency{}
	c.borrowDeps = deps
	if c.inRuntimeUnit() {
		return deps
	}
	var fds []*parse.FunctionDecl
	for _, fd := range fileFunctions(c.file) {
		if fd.Body != nil && !fd.Interface {
			fds = append(fds, fd)
			deps[fd] = []RetentionDependency{}
		}
	}
	for changed := true; changed; {
		changed = false
		for _, fd := range fds {
			for _, d := range c.scanBorrows(fd) {
				if !slices.Contains(deps[fd], d) {
					deps[fd] = append(deps[fd], d)
					changed = true
				}
			}
		}
	}
	return deps
}

// borrowDependenciesOf returns g's borrow dependencies: computed for a
// function of this unit, read from the shared effect table (its unit's
// record or interface) for another.
func (c *checker) borrowDependenciesOf(g *parse.FunctionDecl) []RetentionDependency {
	if g == nil {
		return nil
	}
	if ds, ok := c.unitBorrowDependencies()[g]; ok {
		return ds
	}
	if eff := c.cr.Effects; eff != nil {
		return eff.BorrowDependencies[g]
	}
	return nil
}

// ownParameter returns the function whose parameter e names, when its
// borrows are this unit's, and the parameter's index.
func (c *checker) ownParameter(e parse.Expr) (*parse.FunctionDecl, int) {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil, -1
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymParameter {
		return nil, -1
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || !c.unitBorrowScanned(fd) {
		return nil, -1
	}
	return fd, paramIndex(fd, id.Name.Name)
}

// scanBorrows lists the borrows fd's body makes through its function
// parameters: a `mutable` binding passed bare to a call of one of them,
// and a call passing one of them where the callee borrows through it.
func (c *checker) scanBorrows(fd *parse.FunctionDecl) []RetentionDependency {
	var out []RetentionDependency
	parse.Walk(fd.Body, func(n parse.Node) {
		call, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		if p := c.ownParamCalled(fd, call); p >= 0 && c.isFunctionValueCall(call) {
			for j, a := range call.Args {
				if c.borrowedBinding(a) {
					out = append(out, RetentionDependency{Callback: p, Argument: j})
				}
			}
			return
		}
		g := c.retentionCallee(call)
		if g == nil {
			return
		}
		for _, d := range c.borrowDependenciesOf(g) {
			if owner, k := c.ownParameter(c.argForParam(call, g, d.Callback)); owner == fd && k >= 0 {
				out = append(out, RetentionDependency{Callback: k, Argument: d.Argument})
			}
		}
	})
	return out
}

// checkBorrowCallSites checks every call in fd's body of a function with
// borrow dependencies against the function it passes, and rejects a
// reference to such a function other than as a call's callee.
func (c *checker) checkBorrowCallSites(fd *parse.FunctionDecl) {
	if fd == nil || fd.Body == nil {
		return
	}
	callees := map[parse.Expr]bool{}
	parse.Walk(fd.Body, func(n parse.Node) {
		call, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		callees[call.Func] = true
		g := c.retentionCallee(call)
		if g == nil {
			return
		}
		for _, d := range c.borrowDependenciesOf(g) {
			arg := c.argForParam(call, g, d.Callback)
			if owner, k := c.ownParameter(arg); owner != nil && k >= 0 {
				continue // the enclosing function's own dependency
			}
			cb := "the callback"
			if d.Callback < len(g.Params) {
				cb = g.Params[d.Callback].Name.Name
			}
			if sym := c.namedFunction(arg); sym != nil {
				target, _ := sym.Decl.(*parse.FunctionDecl)
				if target != nil && !c.parameterRetains(target, d.Argument) && len(c.borrowDependenciesOf(target)) == 0 {
					continue
				}
				c.errorf(call.Span, "E_MUTABLE_ESCAPE",
					"%s lends a `mutable` binding read-only to its function parameter %s, and %s, passed here, retains that argument (or lends a binding of its own through a function parameter); a mutable binding may only be borrowed read-only (§0.3.1 R-00-MUTABLE-21, R-00-MUTABLE-22)",
					g.Name.Name, cb, sym.Name)
				continue
			}
			c.errorf(call.Span, "E_MUTABLE_ESCAPE",
				"%s lends a `mutable` binding read-only to its function parameter %s, so it must be passed a named function whose record says it does not retain that argument, or a function parameter of the caller (§0.3.1 R-00-MUTABLE-21, R-00-MUTABLE-22)",
				g.Name.Name, cb)
		}
	})
	parse.Walk(fd.Body, func(n parse.Node) {
		e, ok := n.(parse.Expr)
		if !ok || callees[e] {
			return
		}
		switch e.(type) {
		case *parse.IdentExpr, *parse.MemberExpr:
		default:
			return
		}
		sym := c.namedFunction(e)
		if sym == nil {
			return
		}
		target, _ := sym.Decl.(*parse.FunctionDecl)
		if target == nil || len(c.borrowDependenciesOf(target)) == 0 {
			return
		}
		c.errorf(parse.NodeSpan(e), "E_MUTABLE_ESCAPE",
			"%s lends a `mutable` binding read-only to one of its function parameters, so it is called directly only: through a function value the function passed to it could not be checked (§0.3.1 R-00-MUTABLE-22)",
			sym.Name)
	})
}
