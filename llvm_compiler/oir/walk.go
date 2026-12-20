package oir

import "bravac/parse"

// walk visits n and its statements and expressions in source order; fn
// returning false keeps the walk out of the node's children. It is the
// builder's walker: parse.Walk reflects over every field and is too slow
// for a pass that runs on every function of every compile (the P4 budget,
// compile time <= +15%). A nested function's declaration is a child of its
// NestedFuncStmt.
func walk(n parse.Node, fn func(parse.Node) bool) {
	if n == nil || !fn(n) {
		return
	}
	switch x := n.(type) {
	case *parse.FunctionDecl:
		for _, r := range x.Requires {
			walkE(r, fn)
		}
		for _, e := range x.Ensures {
			walkE(e, fn)
		}
		for _, l := range x.Locals {
			walk(l, fn)
		}
		if x.Body != nil {
			walk(x.Body, fn)
		}
	case *parse.Block:
		for _, s := range x.Stmts {
			walk(s, fn)
		}
	case *parse.TypedVarDecl:
		walkE(x.Init, fn)
	case *parse.MutableVarDecl:
		walkE(x.Init, fn)
	case *parse.ConstDecl:
		walkE(x.Init, fn)
	case *parse.NameBindStmt:
		walkE(x.LHS, fn)
		walkE(x.RHS, fn)
	case *parse.CompoundAssignStmt:
		walkE(x.LHS, fn)
		walkE(x.RHS, fn)
	case *parse.DestructureStmt:
		walkE(x.RHS, fn)
	case *parse.IfStmt:
		walkE(x.Cond, fn)
		walkB(x.Then, fn)
		for _, e := range x.Elsifs {
			walkE(e.Cond, fn)
			walkB(e.Body, fn)
		}
		walkB(x.Else, fn)
	case *parse.CaseStmt:
		walkE(x.Subject, fn)
		for _, w := range x.Whens {
			for _, v := range w.Pattern.Values {
				walkE(v, fn)
			}
			walkB(w.Body, fn)
		}
	case *parse.LoopStmt:
		walkB(x.Body, fn)
	case *parse.WhileStmt:
		walkE(x.Cond, fn)
		for _, e := range x.Invariants {
			walkE(e, fn)
		}
		walkB(x.Body, fn)
	case *parse.ForStmt:
		walkE(x.Iter, fn)
		walkE(x.Step, fn)
		for _, e := range x.Invariants {
			walkE(e, fn)
		}
		walkB(x.Body, fn)
	case *parse.ReturnStmt:
		for _, e := range x.Values {
			walkE(e, fn)
		}
	case *parse.YieldStmt:
		walkE(x.Value, fn)
		for _, e := range x.More {
			walkE(e, fn)
		}
	case *parse.YieldFromStmt:
		walkE(x.Iter, fn)
	case *parse.PanicStmt:
		walkE(x.Value, fn)
		walkE(x.LocationID, fn)
	case *parse.AssertStmt:
		walkE(x.Cond, fn)
		walkE(x.Message, fn)
	case *parse.ExitWhenStmt:
		walkE(x.Cond, fn)
	case *parse.NextWhenStmt:
		walkE(x.Cond, fn)
	case *parse.TryStmt:
		walkB(x.Body, fn)
		walkB(x.Handler, fn)
		if x.HandlerCase != nil {
			walk(x.HandlerCase, fn)
		}
	case *parse.WithStmt:
		for _, wb := range x.Bindings {
			walkE(wb.Init, fn)
		}
		walkB(x.Body, fn)
		walkB(x.FailBody(), fn)
		walkB(x.Handler, fn)
	case *parse.SelectStmt:
		for _, br := range x.Branches {
			walkE(br.Channel, fn)
			walkE(br.Value, fn)
			walkE(br.Timeout, fn)
			if br.Recv != nil && br.Recv != br.Channel {
				walkE(br.Recv, fn)
			}
			walkB(br.Body, fn)
		}
	case *parse.RespondStmt:
		walkE(x.Request, fn)
		walkE(x.Value, fn)
	case *parse.ExprStmt:
		walkE(x.Expr, fn)
	case *parse.NestedFuncStmt:
		if x.Decl != nil {
			walk(x.Decl, fn)
		}
	case *parse.StringLiteral:
		for _, p := range x.Parts {
			if p.IsExpr {
				walkE(p.Expr, fn)
			}
		}
	case *parse.BinaryExpr:
		walkE(x.Left, fn)
		walkE(x.Right, fn)
	case *parse.UnaryExpr:
		walkE(x.X, fn)
	case *parse.ConcatExpr:
		walkE(x.Left, fn)
		walkE(x.Right, fn)
	case *parse.RangeExpr:
		walkE(x.Low, fn)
		walkE(x.High, fn)
	case *parse.CallExpr:
		walkE(x.Func, fn)
		for _, a := range x.Args {
			walkE(a.KeyExpr, fn)
			walkE(a.Value, fn)
		}
	case *parse.MemberExpr:
		walkE(x.Object, fn)
	case *parse.IndexExpr:
		walkE(x.Array, fn)
		walkE(x.Index, fn)
	case *parse.SafeNavExpr:
		walkE(x.Object, fn)
	case *parse.ExistenceExpr:
		walkE(x.X, fn)
	case *parse.AttrExpr:
		walkE(x.X, fn)
	}
}

func walkE(e parse.Expr, fn func(parse.Node) bool) {
	if e != nil {
		walk(e, fn)
	}
}

func walkB(b *parse.Block, fn func(parse.Node) bool) {
	if b != nil {
		walk(b, fn)
	}
}

// Walk is walk for the lowerer's OIR emitter (its pre-check of a
// function's source).
func Walk(n parse.Node, fn func(parse.Node) bool) { walk(n, fn) }
