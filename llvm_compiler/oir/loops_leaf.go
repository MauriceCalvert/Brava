package oir

import (
	"fmt"

	"bravac/parse"
)

// leafNote describes the callee of a call the loop pass refuses
// (`call:<name>`), for -loop-report: whether the callee is a leaf the
// inlining note (docs/implement/loop_inlining_note.md, section 3) would
// inline, and its size in syntax nodes. A callee is a leaf when its body calls
// no user function and holds no loop, `try`, `with` or `yield`; a function of
// another unit (no body here) and a call the checker did not resolve are
// named so. Report only: nothing in the pass reads it.
func (bl *Builder) leafNote(call *parse.CallExpr) string {
	sym := calleeSymOf(bl.cr, call)
	if sym == nil {
		return " [unresolved]"
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.Body == nil {
		return " [no-body]"
	}
	if fd.IntrinsicName != "" {
		return " [intrinsic]"
	}
	depth, nodes, why := bl.leafDepth(fd, 3)
	if why != "" {
		return fmt.Sprintf(" [not-leaf:%s nodes=%d]", why, nodes)
	}
	return fmt.Sprintf(" [leaf%d nodes=%d]", depth, nodes)
}

// leafDepth classifies fd's body: depth 0 when it calls no user function, 1
// when it calls only depth-0 functions (compiler accessors and constructors
// among them), and so on up to limit; why names what disqualifies it (a loop,
// `try`, `with`, `yield`, a call deeper than limit or to a function with no
// body here). nodes counts the syntax nodes of the whole chain, so it is the
// size the inlined code would have. A call cycle is cut by the limit.
func (bl *Builder) leafDepth(fd *parse.FunctionDecl, limit int) (depth, nodes int, why string) {
	parse.Walk(fd.Body, func(n parse.Node) {
		nodes++
		if why != "" {
			return
		}
		switch x := n.(type) {
		case *parse.WhileStmt, *parse.ForStmt, *parse.LoopStmt:
			why = "loop"
		case *parse.TryStmt, *parse.WithStmt, *parse.YieldStmt:
			why = "try-with-yield"
		case *parse.CallExpr:
			c := calleeSymOf(bl.cr, x)
			if c == nil {
				return
			}
			cd, ok := c.Decl.(*parse.FunctionDecl)
			if !ok || cd.IntrinsicName != "" {
				return
			}
			if cd.Body == nil {
				why = "other-unit-" + c.Name
				return
			}
			if limit <= 0 {
				why = "deep-" + c.Name
				return
			}
			d, cn, cw := bl.leafDepth(cd, limit-1)
			if cw != "" {
				why = cw
				return
			}
			nodes += cn
			if d+1 > depth {
				depth = d + 1
			}
		}
	})
	return depth, nodes, why
}
