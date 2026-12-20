package check

import "bravac/parse"

// checkPanicToType enforces §13.2.4 R-13-PANICTO-3: the `panic_to`
// named argument on Task.start / Task.detach must be a
// `Channel(PanicRecord)`. Other Channel(T) shapes or non-channel
// types are rejected at compile time with E_TYPE. The codegen
// side of panic_to= (binding the child task's panic boundary to
// the channel) is deferred to finding #64 (chapter-13 task
// scheduler runtime).
//
// Scope:
//   - Only `Task.start` and `Task.detach` MemberExpr callees are
//     inspected (matched by Object.Name == "Task" and Member.Name
//     in {start, detach}).
//   - The pass walks every CallExpr in every top-level function
//     and class method body.
//   - When `cr.TypeOf` is missing for the argument value (unknown
//     type, parser bail, etc.) the pass stays silent — the
//     upstream type checker owns the report.
//
// Closes finding #137 (finding #73 child C, compile-time gate).
func (c *checker) checkPanicToType() {
	var visit func(n parse.Node)
	visit = func(n parse.Node) {
		switch d := n.(type) {
		case *parse.PackageDecl:
			for _, m := range d.Decls {
				visit(m)
			}
		case *parse.FunctionDecl:
			c.scanFunctionForPanicTo(d)
		case *parse.ClassDecl:
			for _, m := range d.Public {
				visit(m)
			}
			for _, m := range d.Private {
				visit(m)
			}
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
}

func (c *checker) scanFunctionForPanicTo(fn *parse.FunctionDecl) {
	if fn == nil || fn.Body == nil {
		return
	}
	w := astWalker{
		exprPred: func(e parse.Expr) bool {
			if call, ok := e.(*parse.CallExpr); ok && isTaskStartOrDetach(call) {
				c.checkPanicToArg(call)
			}
			return false
		},
	}
	w.walkBlock(fn.Body)
}

// isTaskStartOrDetach reports whether call's callee is the
// MemberExpr `Task.start` or `Task.detach`. Bare-name `start` /
// `detach` calls (without the qualifier) are NOT matched — the
// Task package's signatures are stdlib-bound and qualified
// access is the conventional form (per R-13-PANICTO-*).
func isTaskStartOrDetach(call *parse.CallExpr) bool {
	me, ok := call.Func.(*parse.MemberExpr)
	if !ok {
		return false
	}
	if me.Member.Name != "start" && me.Member.Name != "detach" {
		return false
	}
	obj, ok := me.Object.(*parse.IdentExpr)
	if !ok {
		return false
	}
	return isTaskQual(obj.Name.Name)
}

// checkPanicToArg locates the panic_to= named argument on call
// and verifies its type. Multiple matches (parser nonsense)
// are reported individually; the first match returns to keep
// the diagnostic stream tidy when the user has misspelt and
// duplicated the name.
func (c *checker) checkPanicToArg(call *parse.CallExpr) {
	for _, arg := range call.Args {
		if arg.Name.Name != "panic_to" {
			continue
		}
		if me, ok := call.Func.(*parse.MemberExpr); ok {
			if id, ok := me.Object.(*parse.IdentExpr); ok && id.Name.Name == "Task" {
				c.errorf(arg.Span, "E_TYPE",
					"Task.%s takes no panic_to=: delivering a panic record to a channel is Concurrent's (`Concurrent.%s`, R-13-DET-5, R-13-DET-6)",
					me.Member.Name, me.Member.Name)
				return
			}
		}
		// The universe-bound Panic group catalogue (PanicRecord,
		// RangeOverflow, DivisionByZero, …) all share a single
		// fields-less TkGroup singleton (check/universe.go); the
		// TypeInfo route therefore cannot distinguish PanicRecord
		// from any other catalogue group by pointer identity.
		// Inspect the source-level type expression instead:
		// follow the argument's IdentExpr → declared TypedVarDecl
		// → TypeExpr and structurally match `Channel(PanicRecord)`.
		// Non-identifier arguments (literal NONE, call expressions
		// returning a Channel) stay silent — the type checker owns
		// the upstream diagnostic in those shapes.
		if isPanicToSourceShape(c.cr, arg.Value) {
			return
		}
		if got, fired := describePanicToActualShape(c.cr, arg.Value); fired {
			c.errorf(arg.Span, "E_TYPE",
				"panic_to= argument must be a Sender(PanicRecord); got %s (§13.2.4 R-13-PANICTO-3)",
				got)
		}
	}
}

// isPanicToSourceShape returns true when expr is a reference to a
// variable whose declared type is the source-form
// `Channel(PanicRecord)` (or any package qualification ending in
// Channel / PanicRecord).
func isPanicToSourceShape(cr *CheckResult, expr parse.Expr) bool {
	te := declaredTypeExpr(cr, expr)
	if te == nil {
		return false
	}
	return typeExprIsChannelPanicRecord(te)
}

// describePanicToActualShape returns a one-line render of expr's
// declared type for the diagnostic, plus a bool indicating whether
// to fire at all. Returns (_, false) when the value's declared
// type is unknown — staying silent yields control to upstream type
// checking.
func describePanicToActualShape(cr *CheckResult, expr parse.Expr) (string, bool) {
	te := declaredTypeExpr(cr, expr)
	if te == nil {
		return "", false
	}
	return renderTypeExprShort(te), true
}

// declaredTypeExpr walks from an expression to the TypeExpr the
// source declared for the referenced variable. Returns nil for
// shapes other than a single IdentExpr whose ref binds to a
// Typed / Mutable / Const decl carrying a TypeExpr.
func declaredTypeExpr(cr *CheckResult, expr parse.Expr) parse.TypeExpr {
	id, ok := expr.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym, ok := cr.Refs[id]
	if !ok || sym == nil {
		return nil
	}
	switch d := sym.Decl.(type) {
	case *parse.DestructureStmt:
		for i, n := range d.Names {
			if n.Name == id.Name.Name && i < len(d.Types) {
				return d.Types[i]
			}
		}
		return nil
	case *parse.TypedVarDecl:
		return d.Typ
	case *parse.MutableVarDecl:
		return d.Typ
	case *parse.ConstDecl:
		return d.Typ
	}
	return nil
}

// typeExprIsChannelPanicRecord reports whether te is the source-
// level form `Channel(PanicRecord)`. Accepts package-qualified
// names for both halves so `Concurrent.Channel(Panic.PanicRecord)`
// is matched (leaf-name comparison).
func typeExprIsChannelPanicRecord(te parse.TypeExpr) bool {
	pt, ok := te.(*parse.ParamType)
	if !ok {
		return false
	}
	if !namedTypeLeafIs(pt.Base, "Sender") {
		return false
	}
	if len(pt.Args) != 1 {
		return false
	}
	return namedTypeLeafIs(pt.Args[0], "PanicRecord")
}

// namedTypeLeafIs reports whether te is a NamedType whose final
// path component matches name.
func namedTypeLeafIs(te parse.TypeExpr, name string) bool {
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return false
	}
	return nt.Name[len(nt.Name)-1].Name == name
}

// renderTypeExprShort returns a compact human-readable rendering
// for the diagnostic. Handles NamedType and ParamType; falls back
// to "<expr>" for unrecognised shapes.
func renderTypeExprShort(te parse.TypeExpr) string {
	switch x := te.(type) {
	case *parse.NamedType:
		if len(x.Name) == 0 {
			return "<expr>"
		}
		return x.Name[len(x.Name)-1].Name
	case *parse.ParamType:
		base := renderTypeExprShort(x.Base)
		args := make([]string, len(x.Args))
		for i, a := range x.Args {
			args[i] = renderTypeExprShort(a)
		}
		return base + "(" + joinStrings(args, ", ") + ")"
	}
	return "<expr>"
}

// joinStrings is a local strings.Join replacement to keep this
// file's imports minimal.
func joinStrings(parts []string, sep string) string {
	if len(parts) == 0 {
		return ""
	}
	out := parts[0]
	for _, p := range parts[1:] {
		out += sep + p
	}
	return out
}
