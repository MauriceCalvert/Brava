package check

import "bravac/parse"

// astWalker provides a single recursive walk over the AST. Both the
// panic and purity analyses use the same statement/expression tree
// structure; this type factors out the traversal so new statement types
// only need to be added in one place.
//
// The walker checks stmtPred on every statement and exprPred on every
// expression. If either predicate returns true, the walk short-circuits
// and returns true. A nil predicate is never called (treated as always
// false).
//
// skipTryBody controls whether the body of a TryStmt is walked. Panic
// and call-graph analyses set this to true (panics inside try are
// caught); purity analysis sets it to false.
type astWalker struct {
	stmtPred    func(parse.Stmt) bool
	exprPred    func(parse.Expr) bool
	skipTryBody bool
}

func (w *astWalker) walkBlock(b *parse.Block) bool {
	if b == nil {
		return false
	}
	for _, s := range b.Stmts {
		if w.walkStmt(s) {
			return true
		}
	}
	return false
}

func (w *astWalker) walkStmt(s parse.Stmt) bool {
	// Check the statement-level predicate first.
	if w.stmtPred != nil && w.stmtPred(s) {
		return true
	}
	// Recurse into sub-statements and sub-expressions.
	switch st := s.(type) {
	case *parse.NameBindStmt:
		return w.walkExpr(st.LHS) || w.walkExpr(st.RHS)
	case *parse.CompoundAssignStmt:
		return w.walkExpr(st.LHS) || w.walkExpr(st.RHS)
	case *parse.DestructureStmt:
		return w.walkExpr(st.RHS)
	case *parse.IfStmt:
		if w.walkExpr(st.Cond) || w.walkBlock(st.Then) || w.walkBlock(st.Else) {
			return true
		}
		for _, e := range st.Elsifs {
			if w.walkExpr(e.Cond) || w.walkBlock(e.Body) {
				return true
			}
		}
	case *parse.CaseStmt:
		if w.walkExpr(st.Subject) {
			return true
		}
		for _, wh := range st.Whens {
			for _, v := range wh.Pattern.Values {
				if w.walkExpr(v) {
					return true
				}
			}
			if w.walkBlock(wh.Body) {
				return true
			}
		}
	case *parse.LoopStmt:
		return w.walkBlock(st.Body)
	case *parse.WhileStmt:
		return w.walkExpr(st.Cond) || w.walkExprs(st.Invariants) || w.walkBlock(st.Body)
	case *parse.ForStmt:
		return w.walkExpr(st.Iter) || w.walkExprs(st.Invariants) || w.walkBlock(st.Body)
	case *parse.ReturnStmt:
		for _, v := range st.Values {
			if w.walkExpr(v) {
				return true
			}
		}
	case *parse.YieldStmt:
		for _, v := range st.More {
			if w.walkExpr(v) {
				return true
			}
		}
		return w.walkExpr(st.Value)
	case *parse.YieldFromStmt:
		return w.walkExpr(st.Iter)
	case *parse.AssertStmt:
		if w.walkExpr(st.Cond) {
			return true
		}
		if st.Message != nil {
			return w.walkExpr(st.Message)
		}
	case *parse.ExitWhenStmt:
		if st.Cond != nil {
			return w.walkExpr(st.Cond)
		}
	case *parse.NextWhenStmt:
		if st.Cond != nil {
			return w.walkExpr(st.Cond)
		}
	case *parse.TryStmt:
		// A handler that re-raises its own binder (R-15-TRY-10) lets
		// what the body raised propagate: its body is walked as well.
		if w.skipTryBody && !ReraisesBinder(st) {
			return w.walkBlock(st.Handler)
		}
		return w.walkBlock(st.Body) || w.walkBlock(st.Handler)
	case *parse.WithStmt:
		for _, b := range st.Bindings {
			if w.walkExpr(b.Init) {
				return true
			}
		}
		if w.walkBlock(st.Body) {
			return true
		}
		if st.Fail != nil && w.walkBlock(st.Fail.Body) {
			return true
		}
		if st.Handler != nil {
			return w.walkBlock(st.Handler)
		}
		return false
	case *parse.SpawnStmt:
		return w.walkBlock(st.Body)
	case *parse.SelectStmt:
		for _, br := range st.Branches {
			if w.walkExpr(br.Recv) || w.walkExpr(br.Timeout) || w.walkBlock(br.Body) {
				return true
			}
		}
	case *parse.ExprStmt:
		return w.walkExpr(st.Expr)
	case *parse.TypedVarDecl:
		if st.Init != nil {
			return w.walkExpr(st.Init)
		}
	case *parse.MutableVarDecl:
		if st.Init != nil {
			return w.walkExpr(st.Init)
		}
	}
	return false
}

func (w *astWalker) walkExpr(e parse.Expr) bool {
	if e == nil {
		return false
	}
	if w.exprPred != nil && w.exprPred(e) {
		return true
	}
	switch x := e.(type) {
	case *parse.CallExpr:
		if w.walkExpr(x.Func) {
			return true
		}
		for _, a := range x.Args {
			if w.walkExpr(a.Value) {
				return true
			}
		}
	case *parse.BinaryExpr:
		return w.walkExpr(x.Left) || w.walkExpr(x.Right)
	case *parse.UnaryExpr:
		return w.walkExpr(x.X)
	case *parse.ConcatExpr:
		return w.walkExpr(x.Left) || w.walkExpr(x.Right)
	case *parse.RangeExpr:
		return w.walkExpr(x.Low) || w.walkExpr(x.High)
	case *parse.MemberExpr:
		return w.walkExpr(x.Object)
	case *parse.IndexExpr:
		return w.walkExpr(x.Array) || w.walkExpr(x.Index)
	case *parse.SafeNavExpr:
		return w.walkExpr(x.Object)
	case *parse.ExistenceExpr:
		return w.walkExpr(x.X)
	case *parse.AttrExpr:
		return w.walkExpr(x.X)
	case *parse.StringLiteral:
		// The interpolations of an f-string are expressions too: a
		// call there is a call of the enclosing function (finding #462).
		for _, p := range x.Parts {
			if p.IsExpr && w.walkExpr(p.Expr) {
				return true
			}
		}
	}
	return false
}

// walkDecls visits every FunctionDecl reachable from the file's
// top-level declarations, calling fn for each one.
func walkDecls(f *parse.File, fn func(*parse.FunctionDecl)) {
	var visit func(n parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.FunctionDecl:
			fn(d)
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m)
			}
			for _, m := range d.Private {
				visit(m)
			}
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		}
	}
	for _, d := range f.Decls {
		visit(d)
	}
}

func (w *astWalker) walkExprs(es []parse.Expr) bool {
	for _, e := range es {
		if w.walkExpr(e) {
			return true
		}
	}
	return false
}

// ReraisesBinder reports whether t's handler re-raises its own payload
// binder unchanged, `panic e` with `e` the `when panic(e)` binder
// (R-15-TRY-10). What the protected body raised then propagates past
// the try, so the panic and call-graph analyses count the body's panics
// as the try's own (a sound over-approximation: payloads an earlier arm
// catches are counted too).
func ReraisesBinder(t *parse.TryStmt) bool {
	name := t.PanicVar.Name
	if name == "" {
		return false
	}
	w := astWalker{stmtPred: func(s parse.Stmt) bool {
		return IsBinderReraise(s, name)
	}}
	if w.walkBlock(t.Handler) {
		return true
	}
	return t.HandlerCase != nil && w.walkStmt(t.HandlerCase)
}

// IsBinderReraise reports whether s is `panic <binder>`.
func IsBinderReraise(s parse.Stmt, binder string) bool {
	p, ok := s.(*parse.PanicStmt)
	if !ok || binder == "" {
		return false
	}
	id, ok := p.Value.(*parse.IdentExpr)
	return ok && id.Name.Name == binder
}

// reraiseOfAny reports whether s re-raises one of the enclosing handler
// binders in scope.
func reraiseOfAny(s parse.Stmt, binders []string) bool {
	for _, b := range binders {
		if IsBinderReraise(s, b) {
			return true
		}
	}
	return false
}
