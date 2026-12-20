package check

import "bravac/parse"

// checkRegisterReachable enforces §15.9.6 R-15-REG-11: `Panic.register`
// may be called only from `main` and from functions transitively
// reachable from `main`'s body. Calls in functions outside that
// graph are rejected at compile time. The §12.9 const-init purity
// rule (rule_const_purity.go) already catches register inside
// package-level constant initialisers (register is impure); this
// pass complements that by closing the broader "unreachable
// function" gap.
//
// Scope:
//   - Library packages (no `main` at file top level) skip the check
//     — the unit of concern is the executable, not the library.
//   - Only TOP-LEVEL FunctionDecls are subject to the check. Class
//     methods are considered reachable by dispatch (the runtime
//     invokes `deliver` on a registered sink, etc.) and are not
//     flagged even when no explicit IdentExpr call into them
//     exists.
//
// Diagnostic: E_REGISTER_OUT_OF_REACH at the call site.
//
// Closes finding #72 step 2.
func (c *checker) checkRegisterReachable() {
	mainFn := c.findMainFunction()
	if mainFn == nil {
		return
	}
	reachable := c.reachableFromMain(mainFn)
	c.scanTopLevelForRegisterCalls(reachable)
}

// findMainFunction returns the top-level `main` FunctionDecl in the
// file (under an optional PackageDecl wrapper), or nil when none
// exists. A `main` method on a class is NOT treated as the entry
// point.
func (c *checker) findMainFunction() *parse.FunctionDecl {
	var search func(decls []parse.Node) *parse.FunctionDecl
	search = func(decls []parse.Node) *parse.FunctionDecl {
		for _, d := range decls {
			switch x := d.(type) {
			case *parse.FunctionDecl:
				if x.Name.Name == "main" {
					return x
				}
			case *parse.PackageDecl:
				if fd := search(x.Decls); fd != nil {
					return fd
				}
			}
		}
		return nil
	}
	return search(c.file.Decls)
}

// reachableFromMain computes the set of FunctionDecls transitively
// callable from main's body via direct IdentExpr callees. Member
// expression callees (class method dispatch) are not followed —
// dispatch is dynamic, and class methods are treated as reachable
// by default in scanTopLevelForRegisterCalls.
func (c *checker) reachableFromMain(mainFn *parse.FunctionDecl) map[*parse.FunctionDecl]bool {
	reachable := make(map[*parse.FunctionDecl]bool)
	worklist := []*parse.FunctionDecl{mainFn}
	for len(worklist) > 0 {
		fn := worklist[len(worklist)-1]
		worklist = worklist[:len(worklist)-1]
		if reachable[fn] {
			continue
		}
		reachable[fn] = true
		if fn.Body == nil {
			continue
		}
		w := astWalker{
			exprPred: func(e parse.Expr) bool {
				if call, ok := e.(*parse.CallExpr); ok {
					if callee := resolveCallToFunctionDecl(c.cr, call); callee != nil {
						worklist = append(worklist, callee)
					}
				}
				return false
			},
		}
		w.walkBlock(fn.Body)
	}
	return reachable
}

// scanTopLevelForRegisterCalls walks every top-level FunctionDecl
// in the file (skipping ClassDecls). For each that is NOT in the
// main-reachable set, emits E_REGISTER_OUT_OF_REACH on every
// Panic.register call site inside its body.
func (c *checker) scanTopLevelForRegisterCalls(reachable map[*parse.FunctionDecl]bool) {
	var visit func(parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.FunctionDecl:
			if !reachable[d] {
				c.scanFunctionForRegisterCalls(d)
			}
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
			// Class methods: not visited (see header comment).
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
}

// scanFunctionForRegisterCalls emits E_REGISTER_OUT_OF_REACH for
// every Panic.register call in fn's body.
func (c *checker) scanFunctionForRegisterCalls(fn *parse.FunctionDecl) {
	if fn == nil || fn.Body == nil {
		return
	}
	w := astWalker{
		exprPred: func(e parse.Expr) bool {
			if call, ok := e.(*parse.CallExpr); ok && c.callResolvesToPanicRegister(call) {
				c.errorf(call.Span, "E_REGISTER_OUT_OF_REACH",
					"Panic.register may only be called from main and from functions transitively reachable from main's body (§15.9.6 R-15-REG-11); %q is unreachable",
					fn.Name.Name)
			}
			return false
		},
	}
	w.walkBlock(fn.Body)
}

// callResolvesToPanicRegister reports whether call's callee is the
// universe-bound Panic.register symbol — either as a bare identifier
// `register(...)` (after `use Panic`, or via universe-scope leak)
// or as a qualified `Panic.register(...)` member access. The
// universe Panic.register symbol is registered in check/universe.go
// without a Decl pointer; the nil-Decl entry is the discriminator
// from any user-defined `register` function (which would have a
// non-nil Decl).
func (c *checker) callResolvesToPanicRegister(call *parse.CallExpr) bool {
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		if fn.Name.Name != "register" {
			return false
		}
		sym, ok := c.cr.Refs[fn]
		if !ok || sym == nil {
			return false
		}
		return sym.Kind == SymFunction && sym.Decl == nil
	case *parse.MemberExpr:
		if fn.Member.Name != "register" {
			return false
		}
		obj, ok := fn.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Panic" {
			return false
		}
		return true
	}
	return false
}
