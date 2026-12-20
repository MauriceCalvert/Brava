package check

import "bravac/parse"

// R-11-RETPATH-1 (finding #419): every execution path through a function
// with a return type reaches a `return` or a `panic`. Before this rule a
// function could fall off its `end` and the lowerer silently returned a
// zero value.
//
// A block terminates when its last statement does:
//   - `return` and `panic` terminate;
//   - an `if` terminates when it has an `else` and every branch does;
//   - a `case` terminates when every `when` arm does (case exhaustiveness
//     is a separate check, R-10-CASE);
//   - a `try` terminates when its body and its handler both do;
//   - a `with` terminates when its body does (and its handler, if any);
//   - `while TRUE` with no `exit` leaving it never falls through.
//
// A yield function (`yield T`) and a bodyless declaration are exempt.
func (c *checker) ruleReturnPath(fd *parse.FunctionDecl) {
	if fd == nil || fd.Body == nil || len(fd.Returns) == 0 || fd.Yields {
		return
	}
	// The compiler-private runtime package ends paths in calls to its
	// no-return panic helpers (`panic_index_out_of_range()`), which are
	// not `panic` statements; it is exempt like the other shipped-code
	// form rules (ruleFunctionContract).
	if c.inRuntimeUnit() {
		return
	}
	if blockTerminates(fd.Body) {
		return
	}
	c.errorf(fd.Name.Span, "E_FUNCTION_FORM",
		"function %q can reach `end %s` without a `return` or `panic` (R-11-RETPATH-1); every path through a function with a return type must return a value",
		fd.Name.Name, fd.Name.Name)
}

func blockTerminates(b *parse.Block) bool {
	if b == nil || len(b.Stmts) == 0 {
		return false
	}
	return stmtTerminates(b.Stmts[len(b.Stmts)-1])
}

func stmtTerminates(s parse.Stmt) bool {
	switch st := s.(type) {
	case *parse.ReturnStmt, *parse.PanicStmt:
		return true
	case *parse.IfStmt:
		if st.Else == nil || !blockTerminates(st.Then) || !blockTerminates(st.Else) {
			return false
		}
		for _, e := range st.Elsifs {
			if !blockTerminates(e.Body) {
				return false
			}
		}
		return true
	case *parse.CaseStmt:
		if len(st.Whens) == 0 {
			return false
		}
		for _, w := range st.Whens {
			if !blockTerminates(w.Body) {
				return false
			}
		}
		return true
	case *parse.TryStmt:
		if !blockTerminates(st.Body) {
			return false
		}
		if st.HandlerCase != nil {
			return stmtTerminates(st.HandlerCase)
		}
		return blockTerminates(st.Handler)
	case *parse.WithStmt:
		if !blockTerminates(st.Body) {
			return false
		}
		if st.Fail != nil && !blockTerminates(st.Fail.Body) {
			return false
		}
		return st.Handler == nil || blockTerminates(st.Handler)
	case *parse.WhileStmt:
		return isTrueCond(st.Cond) && !blockExitsLoop(st.Body, st.Label.Name, 0)
	}
	return false
}

// isTrueCond reports whether a loop condition is the constant TRUE (a
// BoolLit, or the universe constant reached as an identifier).
func isTrueCond(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.BoolLit:
		return x.Val
	case *parse.IdentExpr:
		return x.Name.Name == "TRUE"
	}
	return false
}

// blockExitsLoop reports whether b contains an `exit` that leaves the
// loop under analysis: an unlabelled exit at nesting depth 0 (not inside
// an inner loop), or an exit naming the loop's label at any depth.
func blockExitsLoop(b *parse.Block, label string, depth int) bool {
	if b == nil {
		return false
	}
	for _, s := range b.Stmts {
		if stmtExitsLoop(s, label, depth) {
			return true
		}
	}
	return false
}

func stmtExitsLoop(s parse.Stmt, label string, depth int) bool {
	switch st := s.(type) {
	case *parse.ExitWhenStmt:
		if st.Label.Name == "" {
			return depth == 0
		}
		return st.Label.Name == label
	case *parse.IfStmt:
		if blockExitsLoop(st.Then, label, depth) || blockExitsLoop(st.Else, label, depth) {
			return true
		}
		for _, e := range st.Elsifs {
			if blockExitsLoop(e.Body, label, depth) {
				return true
			}
		}
	case *parse.CaseStmt:
		for _, w := range st.Whens {
			if blockExitsLoop(w.Body, label, depth) {
				return true
			}
		}
	case *parse.TryStmt:
		if blockExitsLoop(st.Body, label, depth) || blockExitsLoop(st.Handler, label, depth) {
			return true
		}
		if st.HandlerCase != nil && stmtExitsLoop(st.HandlerCase, label, depth) {
			return true
		}
	case *parse.WithStmt:
		return blockExitsLoop(st.Body, label, depth) || blockExitsLoop(st.FailBody(), label, depth) ||
			blockExitsLoop(st.Handler, label, depth)
	case *parse.WhileStmt:
		return blockExitsLoop(st.Body, label, depth+1)
	case *parse.ForStmt:
		return blockExitsLoop(st.Body, label, depth+1)
	case *parse.SelectStmt:
		for _, br := range st.Branches {
			if blockExitsLoop(br.Body, label, depth) {
				return true
			}
		}
	}
	return false
}
