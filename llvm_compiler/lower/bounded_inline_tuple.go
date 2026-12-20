package lower

import (
	"bravac/check"
	"bravac/parse"
)

// Finding #847 (R-14-NOALLOC-3): a multi-result function with a bounded
// List result position also has a result-slot variant (the `.sret` name
// of the single-result variant). The variant takes the caller's tuple
// buffer, an [N x i64] frame slot: a bounded position's cell holds the
// block the result is written into, every other position's cell
// receives its value. The variant returns the buffer. A destructuring
// whose right-hand side is a direct call to such a function reads the
// cells from the buffer, so neither the tuple nor a bounded result
// takes the heap; the plain function keeps its heap tuple for every
// other caller.

// inlineResultType reports a result type written into a caller block.
func (l *lowerer) inlineResultType(rt *check.TypeInfo) bool {
	return rt != nil && check.IsBounded(rt) && rt.Kind == check.TkSequence &&
		rt.BoundedCap <= maxInlineCap && !l.collPartsHold(rt)
}

// tupEligible reports whether fd has a tuple result-slot variant. The
// predicate depends on fd alone, so every module agrees on it.
func (l *lowerer) tupEligible(fd *parse.FunctionDecl) bool {
	if fd == nil || fd.Body == nil || fd.IntrinsicName != "" || fd.IsExternal ||
		fd.IsSeparate || functionYields(fd) || len(fd.Returns) < 2 || fd.Name.Name == "main" {
		return false
	}
	sym := l.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != len(fd.Returns) {
		return false
	}
	for _, pt := range sym.Type.Params {
		if pt == nil || pt.Kind == check.TkTypeParam {
			return false
		}
	}
	any := false
	for i, rt := range sym.Type.Returns {
		if rt == nil || rt.Kind == check.TkTypeParam || rt.Kind == check.TkBad {
			return false
		}
		if endTypeSide(fd.Returns[i]) >= 0 {
			return false
		}
		if l.inlineResultType(rt) {
			any = true
		}
	}
	if !any {
		return false
	}
	ok := true
	parse.Walk(fd.Body, func(n parse.Node) {
		switch n.(type) {
		case *parse.NestedFuncStmt, *parse.SpawnStmt:
			ok = false
		case *parse.ReturnStmt:
			// `return f(…)` forwards f's pack (lowerForwardReturn)
			if r := n.(*parse.ReturnStmt); len(r.Values) == 1 {
				ok = false
			}
		}
	})
	return ok
}

// tupCall returns the callee of a destructuring's right-hand side when
// it has a tuple result-slot variant and the call passes plain
// arguments.
func (l *lowerer) tupCall(rhs parse.Expr) (*parse.CallExpr, *parse.FunctionDecl, bool) {
	x, ok := rhs.(*parse.CallExpr)
	if !ok {
		return nil, nil, false
	}
	picked := l.cr.Overload[x]
	if picked == nil {
		return nil, nil, false
	}
	fd, ok := picked.Decl.(*parse.FunctionDecl)
	if !ok || !l.tupEligible(fd) {
		return nil, nil, false
	}
	for _, a := range x.Args {
		if a.Mutable || a.From || a.Name.Name != "" {
			return nil, nil, false
		}
	}
	return x, fd, true
}

// tupCellOffsets is the first cell of each result in a tuple variant's
// buffer, and the buffer's cell count: a result takes its type's cells
// (resultCells), a bounded position the one cell of its block's address.
func tupCellOffsets(rts []*check.TypeInfo) ([]int, int) {
	offs := make([]int, len(rts))
	n := 0
	for i, rt := range rts {
		offs[i] = n
		n += resultCells(resultLLVM(rt))
	}
	return offs, n
}
