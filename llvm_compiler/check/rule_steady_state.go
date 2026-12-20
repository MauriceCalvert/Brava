package check

import (
	"strings"

	"bravac/diag"
	"bravac/parse"
)

// checkSteadyState enforces the certified no-allocation profile (§14.5)
// when the build manifest selects memory_discipline =
// Static(steady_state_function = "name") (cr.SteadyStateFunction).
//
// The steady state (R-14-NOALLOC-2) is every function reachable from the
// steady-state function, from every task body (a function passed to
// `Task.start` / `Task.detach`) and from every registered panic sink (a
// function passed to `Panic.register`), anywhere in the program. The
// walk is whole-program: a program function by its body, a function of
// a used package — the standard library included — by the summary that
// package published (computeAlloc, alloc.go; its `.bravai` record on an
// incremental cache hit, R-12-MULTIFILE-9).
//
//   - R-14-NOALLOC-3: a steady-state function that contains an operation
//     that may allocate, or calls a used-package function whose summary
//     marks it allocating, is E_ALLOCATION_IN_STEADY_STATE, naming the
//     operation and the call chain.
//   - R-14-NOALLOC-6: a call through a function value other than a
//     function-typed parameter is E_ALLOCATION_IN_STEADY_STATE (its callee
//     and frame are unknown).
//   - R-11-RECUR-2: the steady-state call graph is acyclic; a cycle
//     reachable from a steady-state root is E_RECURSION.
func (c *checker) checkSteadyState() {
	root := c.cr.SteadyStateFunction
	if root == "" {
		return
	}
	var start *parse.FunctionDecl
	walkDecls(c.file, func(fd *parse.FunctionDecl) {
		if start == nil && fd.Name.Name == root {
			start = fd
		}
	})
	if start == nil || start.Body == nil {
		c.errorf(diag.NoSpan, "E_UNRESOLVED_IDENTIFIER",
			"the manifest's memory_discipline names steady-state function %q, which is not a top-level function of the program (R-14-NOALLOC-1)",
			root)
		return
	}
	roots := []steadyRootRef{{fd: start}}
	for _, fd := range fileFunctions(c.file) {
		roots = append(roots, c.taskAndSinkRoots(fd)...)
	}

	const (
		white = iota
		grey
		black
	)
	color := map[*parse.FunctionDecl]int{}
	reportedCycle := map[string]bool{}
	reportedForeign := map[*parse.FunctionDecl]bool{}
	var stack []string
	var role string
	chain := func(extra ...string) string {
		return strings.Join(append(append([]string{}, stack...), extra...), " -> ")
	}
	where := func(fd *parse.FunctionDecl) string {
		if role != "" && len(stack) == 1 {
			return fd.Name.Name + " (" + role + ")"
		}
		return fd.Name.Name
	}
	allocErr := func(span diag.Span, what, fn, ch string) {
		c.errorf(span, "E_ALLOCATION_IN_STEADY_STATE",
			"%s may allocate, but %s is in the steady state (call chain %s) of the certified no-allocation profile; "+
				"build the value at start-up or use a bounded collection (R-14-NOALLOC-3)",
			what, fn, ch)
	}
	indirectErr := func(span diag.Span, what, fn, ch string) {
		c.errorf(span, "E_ALLOCATION_IN_STEADY_STATE",
			"%s has an unknown callee and frame, but %s is in the steady state (call chain %s) of the certified no-allocation profile; "+
				"call the function by name or pass it as a function-typed parameter (R-14-NOALLOC-6)",
			what, fn, ch)
	}
	cycleErr := func(span diag.Span, cycle string) {
		if reportedCycle[cycle] {
			return
		}
		reportedCycle[cycle] = true
		c.errorf(span, "E_RECURSION",
			"the steady-state call graph has the cycle %s: under the certified no-allocation profile it must be acyclic "+
				"so each task's worst-case stack is computable (R-11-RECUR-2, R-14-NOALLOC-9)",
			cycle)
	}
	// foreign checks a call of a used-package function by its summary.
	foreign := func(span diag.Span, g *parse.FunctionDecl, fn string) {
		if reportedForeign[g] {
			return
		}
		reportedForeign[g] = true
		f := c.cr.Effects.Facts[g]
		if f == nil {
			return
		}
		if f.Alloc != nil {
			allocErr(span, f.Alloc.Op+" (in "+f.Alloc.Chain[len(f.Alloc.Chain)-1]+")", fn, chain(f.Alloc.Chain...))
		}
		if f.Indirect != nil {
			indirectErr(span, f.Indirect.Op+" (in "+f.Indirect.Chain[len(f.Indirect.Chain)-1]+")", fn, chain(f.Indirect.Chain...))
		}
		if f.Cycle != "" {
			cycleErr(span, f.Cycle)
		}
	}
	var visit func(fd *parse.FunctionDecl)
	visit = func(fd *parse.FunctionDecl) {
		color[fd] = grey
		stack = append(stack, fd.Name.Name)
		allocDone, indirectDone := false, false
		for _, s := range c.allocSites[fd] {
			switch {
			case s.op != "":
				if !allocDone {
					allocDone = true
					allocErr(s.span, s.op, where(fd), chain())
				}
			case s.indirect != "":
				if !indirectDone {
					indirectDone = true
					indirectErr(s.span, s.indirect, where(fd), chain())
				}
			case s.target != nil:
				if _, local := c.allocFacts[s.target]; !local {
					foreign(s.span, s.target, where(fd))
					continue
				}
				if s.target.Body == nil {
					continue
				}
				switch color[s.target] {
				case white:
					visit(s.target)
				case grey:
					i := 0
					for j := range stack {
						if stack[j] == s.target.Name.Name {
							i = j
							break
						}
					}
					cycleErr(s.target.Span, strings.Join(append(append([]string{}, stack[i:]...), s.target.Name.Name), " -> "))
				}
			}
		}
		stack = stack[:len(stack)-1]
		color[fd] = black
	}
	for _, r := range roots {
		role = r.role
		if _, local := c.allocFacts[r.fd]; !local {
			stack = []string{r.fd.Name.Name}
			foreign(r.span, r.fd, r.fd.Name.Name+" ("+r.role+")")
			stack = nil
			continue
		}
		if r.fd.Body != nil && color[r.fd] == white {
			visit(r.fd)
		}
	}
}

// steadyRootRef is a steady-state root: the steady-state function, or a
// task body or registered sink a call names.
type steadyRootRef struct {
	fd   *parse.FunctionDecl
	role string    // "", "a task body", "a registered panic sink"
	span diag.Span // the start / register call of a task or sink root
}

// taskAndSinkRoots returns the functions fd passes to Task.start /
// Task.detach (task bodies) and Panic.register (sinks): steady-state
// roots by R-14-NOALLOC-2.
func (c *checker) taskAndSinkRoots(fd *parse.FunctionDecl) []steadyRootRef {
	if fd.Body == nil {
		return nil
	}
	var out []steadyRootRef
	w := astWalker{exprPred: func(e parse.Expr) bool {
		call, ok := e.(*parse.CallExpr)
		if !ok {
			return false
		}
		name, qual := "", ""
		switch f := call.Func.(type) {
		case *parse.IdentExpr:
			name = f.Name.Name
		case *parse.MemberExpr:
			name = f.Member.Name
			if id, ok := f.Object.(*parse.IdentExpr); ok {
				qual = id.Name.Name
			}
		}
		role := ""
		switch {
		case isTaskQual(qual) && (name == "start" || name == "detach"):
			role = "a task body"
		case c.callResolvesToPanicRegister(call):
			role = "a registered panic sink"
		default:
			return false
		}
		for _, a := range call.Args {
			if sym := c.namedFunction(a.Value); sym != nil {
				if g, ok := sym.Decl.(*parse.FunctionDecl); ok {
					out = append(out, steadyRootRef{fd: g, role: role, span: parse.NodeSpan(call)})
				}
				continue
			}
			// A sink object: its class's `deliver` method runs the walk
			// (R-15-SINK-9).
			if ti := c.cr.TypeOf[a.Value]; role != "a task body" && ti != nil && ti.Kind == TkClass {
				if sym := c.cr.SymbolForType(ti); sym != nil {
					if cd, ok := sym.Decl.(*parse.ClassDecl); ok {
						if g := classMethod(cd, "deliver"); g != nil {
							out = append(out, steadyRootRef{fd: g, role: role, span: parse.NodeSpan(call)})
						}
					}
				}
			}
		}
		return false
	}}
	w.walkBlock(fd.Body)
	return out
}
