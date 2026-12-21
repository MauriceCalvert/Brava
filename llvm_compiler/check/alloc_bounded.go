package check

import (
	"strconv"

	"bravac/parse"
)

// Bounded values held on the heap (R-17-BOUNDED-2, R-14-NOALLOC-3,
// finding #1490). A bounded value is frame storage up to the frame limit
// (finding #1480); this file decides, for the steady-state allocation
// scan, which bounded locals this compiler nevertheless keeps on the heap
// at a capacity below the limit:
//
//   - a BoundedPriorityQueue local has the frame form (bounded_pq.go) when
//     its element type is one the frame form orders and its uses stay in
//     place; a queue of another element type, one the function is handed
//     and one it passes on is the heap PriorityQueue instance, which every
//     enqueue / dequeue rebuilds (boundedHeapKind, finding #1530);
//   - a bounded local passed as a `from` argument takes the heap
//     representation (boundedLocalHeapUse);
//   - a BoundedSet or BoundedMap local that is also a subscript-store
//     target, a compound-assignment target, an operand of `&`, a
//     destructure target, a `mutable` argument, or captured by a nested
//     function takes the heap representation too.
//
// The remaining reasons the lowerer has (an element type that itself holds
// heap data, a generator body, a generic instance, a `mutable` list
// argument to a callee without result slots) are not judged here: they
// are the documented bound of this check (finding #1490).

// boundedHeapKind reports a bounded type this compiler holds on the heap
// whatever its capacity: a priority queue whose element type the frame form
// does not order (finding #1530).
func boundedHeapKind(ti *TypeInfo) bool {
	return IsBoundedPQ(ti) && !BoundedPQElemInline(BoundedPQElem(ti))
}

// heapBoundedReason is the diagnostic fragment for a bounded type held on
// the heap by its type alone (above the frame limit, or a priority queue),
// or "".
func (c *checker) heapBoundedReason(ti *TypeInfo) string {
	switch {
	case BoundedAboveFrameStorage(ti):
		return "the " + c.boundedTypeName(ti) + " value (its " +
			strconv.FormatInt(BoundedStorageWords(ti), 10) + " words of storage exceed the " +
			strconv.Itoa(MaxFrameStorageWords) + "-word frame limit, so it is held on the heap, R-17-BOUNDED-2)"
	case boundedHeapKind(ti):
		return "the " + c.boundedTypeName(ti) + " value (the frame form of a priority queue orders signed integer, " +
			"code point and real elements only, so this one is held on the heap, R-17-BOUNDED-2)"
	}
	return ""
}

// boundedLocalHeapUse reports why the bounded local sym of fd takes the
// heap representation although its type fits the frame, or "".
func (c *checker) boundedLocalHeapUse(fd *parse.FunctionDecl, sym *Symbol) string {
	if sym == nil || sym.Kind != SymVariable || !IsBounded(sym.Type) || fd.Body == nil {
		return ""
	}
	ti := AsList(sym.Type)
	setMap := ti.Kind != TkSequence
	refs := func(e parse.Expr) bool {
		id, ok := e.(*parse.IdentExpr)
		return ok && c.cr.Refs[id] == sym
	}
	reason := ""
	set := func(r string) {
		if reason == "" {
			reason = r
		}
	}
	parse.Walk(fd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.NestedFuncStmt:
			if !setMap {
				return // a list read in place by a nested function stays inline
			}
			parse.Walk(x, func(m parse.Node) {
				if id, ok := m.(*parse.IdentExpr); ok && c.cr.Refs[id] == sym {
					set("it is captured by a nested function")
				}
			})
		case *parse.CallExpr:
			for _, a := range x.Args {
				if !refs(a.Value) {
					continue
				}
				if a.From {
					set("it is passed as a `from` argument")
				} else if a.Mutable && setMap {
					set("it is passed as a `mutable` argument")
				}
			}
		case *parse.CompoundAssignStmt:
			if !setMap {
				return
			}
			if refs(x.LHS) {
				set("it is the target of a compound assignment")
			}
			if ix, ok := x.LHS.(*parse.IndexExpr); ok && refs(ix.Array) {
				set("it is the target of a compound subscript assignment")
			}
		case *parse.NameBindStmt:
			if ix, ok := x.LHS.(*parse.IndexExpr); ok && refs(ix.Array) && setMap {
				set("it is the target of a subscript store")
			}
		case *parse.DestructureStmt:
			if !setMap {
				return
			}
			for _, nm := range x.Names {
				if nm.Name == sym.Name {
					set("it is a destructure target")
				}
			}
		case *parse.ConcatExpr:
			if setMap && (refs(x.Left) || refs(x.Right)) {
				set("it is an operand of `&`")
			}
		}
	})
	return reason
}

// boundedLocalSite is the allocation site for a bounded local declaration
// st whose representation is the heap although its type fits the frame.
func (c *checker) boundedLocalSite(fd *parse.FunctionDecl, st parse.Node) (allocSite, bool) {
	ti := c.localDeclType(st)
	if !IsBounded(ti) || c.heapBoundedReason(ti) != "" {
		return allocSite{}, false
	}
	if IsBoundedPQ(ti) {
		// the frame form or the heap instance, by the uses (bounded_pq.go)
		for _, loc := range c.pqScan.Locals {
			if loc.Decl == st {
				if r := PQHeapReason(loc); r != "" {
					return allocSite{op: "the " + c.boundedTypeName(ti) + " local (" + r +
						", R-17-BOUNDED-2)"}, true
				}
			}
		}
		return allocSite{}, false
	}
	sym := c.cr.Symbols[st]
	if sym == nil {
		// A function-local typed declaration has no recorded symbol: it is
		// the one its references resolve to.
		parse.Walk(fd.Body, func(n parse.Node) {
			if id, ok := n.(*parse.IdentExpr); ok && sym == nil {
				if r := c.cr.Refs[id]; r != nil && r.Decl == st {
					sym = r
				}
			}
		})
	}
	reason := c.boundedLocalHeapUse(fd, sym)
	if reason == "" {
		return allocSite{}, false
	}
	return allocSite{
		op: "the " + c.boundedTypeName(ti) + " local (" + reason +
			", so it is held on the heap, R-17-BOUNDED-2)"}, true
}

// boundedResultSite is the allocation site of a function whose result is a
// bounded value of frame size that the lowerer returns through the
// caller's own storage (a result slot) for every function but two kinds:
// a function that contains a nested function, and a generic one. Their
// result is a heap value, which the steady state has no memory for
// (R-17-BOUNDED-2, R-14-NOALLOC-3, finding #2830).
func (c *checker) boundedResultSite(fd *parse.FunctionDecl) (allocSite, bool) {
	if fd.Body == nil || len(fd.Returns) != 1 {
		return allocSite{}, false
	}
	sym := c.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != 1 {
		return allocSite{}, false
	}
	rt := sym.Type.Returns[0]
	if !IsBounded(rt) || IsBoundedPQ(rt) || c.heapBoundedReason(rt) != "" {
		return allocSite{}, false
	}
	reason := ""
	switch {
	case c.isNestedDecl(fd):
		reason = "it is a nested function"
	case mentionsTypeParamFn(sym.Type):
		reason = "it is generic"
	default:
		parse.Walk(fd.Body, func(n parse.Node) {
			if _, ok := n.(*parse.NestedFuncStmt); ok && reason == "" {
				reason = "it contains a nested function"
			}
		})
	}
	if reason == "" {
		return allocSite{}, false
	}
	return allocSite{op: "the " + c.boundedTypeName(rt) + " result of " + fd.Name.Name + " (" + reason +
		", so its result is built on the heap, R-17-BOUNDED-2)", span: fd.Span}, true
}
