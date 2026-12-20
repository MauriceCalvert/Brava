package check

import (
	"bravac/parse"
)

// The frame form of a BoundedPriorityQueue (R-17-BOUNDED-2, R-14-NOALLOC-3,
// finding #1530). A BoundedPriorityQueue(T, Capacity) local of a function
// whose uses stay in place is stored in the function's frame: one block
// holds the PriorityQueue instance, its heap sequence of Capacity slots and
// Capacity heap entries (an element and its enqueue ticket each), so it is
// a valid PriorityQueue value that no operation allocates for. `enqueue`
// and `dequeue` sift in the block; the queue is never copied, so no holder
// outside the frame points into it.
//
// This file is the decision both the steady-state allocation scan
// (alloc.go) and the lowerer take: which locals have the frame form, and
// which calls run in place. A local that does not (a queue the function is
// handed, a queue passed on or returned, an element type the frame form
// does not order) is the heap PriorityQueue instance the generic bodies in
// Collections work on, and the steady-state scan rejects it.

// BoundedPQEntryWords is the frame storage of one queue slot in words: the
// slot (a pointer to its entry) and the entry (its Store header, element
// and ticket).
const BoundedPQEntryWords = 5

// IsBoundedPQ reports a BoundedPriorityQueue type.
func IsBoundedPQ(ti *TypeInfo) bool {
	return IsBounded(ti) && ti.Kind == TkClass
}

// BoundedPQElem is the element type T of a BoundedPriorityQueue(T, N).
func BoundedPQElem(ti *TypeInfo) *TypeInfo {
	if IsBoundedPQ(ti) && len(ti.Params) >= 1 {
		return ti.Params[0]
	}
	return nil
}

// BoundedPQElemInline reports an element type the frame form orders in
// place: a signed integer (a range, an integer or count type, a code
// point) or a real, each one 64-bit slot compared by `<`.
func BoundedPQElemInline(el *TypeInfo) bool {
	if el == nil || hasTypeParamTI(el) {
		return false
	}
	switch el.Kind {
	case TkIntegral, TkCountable, TkRange:
		return !IsWord(el) && !IsWide(el) && !IsRangeValue(el)
	case TkChar, TkReal:
		return true
	}
	return false
}

// PQOp is a call the frame form runs in place.
type PQOp int

const (
	PQOpInit    PQOp = iota + 1 // `priority_queue()` initialising or resetting the local
	PQOpEnqueue                 // `q = enqueue(q, e)`
	PQOpDequeue                 // `dequeue(mutable q)`
)

// PQLocal is one BoundedPriorityQueue local of a function.
type PQLocal struct {
	Sym  *Symbol
	Decl parse.Node
	Type *TypeInfo
	// Reason is why the local is the heap instance; "" for the frame form.
	Reason string
}

// PQAnalysis is the result of AnalyzeBoundedPQ for one function.
type PQAnalysis struct {
	Locals map[*Symbol]*PQLocal
	// Ops are the calls run in place, of the locals with the frame form.
	Ops map[*parse.CallExpr]PQOp
	// Targets maps each such call to its local.
	Targets map[*parse.CallExpr]*PQLocal
}

var pqReadCalls = map[string]bool{"count": true, "is_empty": true, "peek": true}

// pqCallName returns the name a call's callee spells (`f` or `P.f`).
func pqCallName(x *parse.CallExpr) string {
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		return f.Name.Name
	case *parse.MemberExpr:
		return f.Member.Name
	}
	return ""
}

// AnalyzeBoundedPQ decides, for the BoundedPriorityQueue locals declared in
// fd's body, which have the frame form. typeOf gives the declared type of a
// local declaration (the checker's record, or the symbol's type).
func AnalyzeBoundedPQ(cr *CheckResult, fd *parse.FunctionDecl, typeOf func(parse.Node) *TypeInfo) *PQAnalysis {
	an := &PQAnalysis{
		Locals:  map[*Symbol]*PQLocal{},
		Ops:     map[*parse.CallExpr]PQOp{},
		Targets: map[*parse.CallExpr]*PQLocal{},
	}
	if fd == nil || fd.Body == nil {
		return an
	}
	// nodes of nested functions: their locals are their own
	nested := map[parse.Node]bool{}
	var nestedDecls []*parse.NestedFuncStmt
	parse.Walk(fd.Body, func(n parse.Node) {
		if ns, ok := n.(*parse.NestedFuncStmt); ok {
			nestedDecls = append(nestedDecls, ns)
		}
	})
	for _, ns := range nestedDecls {
		parse.Walk(ns, func(n parse.Node) { nested[n] = true })
	}
	var declSyms map[parse.Node]*Symbol
	symOf := func(st parse.Node) *Symbol {
		if s := cr.Symbols[st]; s != nil {
			return s
		}
		if declSyms == nil {
			declSyms = map[parse.Node]*Symbol{}
			for _, s := range cr.Refs {
				if s != nil && s.Decl != nil {
					declSyms[s.Decl] = s
				}
			}
		}
		return declSyms[st]
	}
	var decls []parse.Node
	parse.Walk(fd.Body, func(n parse.Node) {
		if nested[n] {
			return
		}
		switch st := n.(type) {
		case *parse.TypedVarDecl:
			if IsBoundedPQ(typeOf(st)) {
				decls = append(decls, st)
			}
		case *parse.MutableVarDecl:
			if IsBoundedPQ(typeOf(st)) {
				decls = append(decls, st)
			}
		}
	})
	if len(decls) == 0 {
		return an
	}
	generic := false
	if fs := cr.Symbols[fd]; fs != nil && fs.Type != nil && mentionsTypeParamFn(fs.Type) {
		generic = true
	}
	for _, st := range decls {
		sym := symOf(st)
		if sym == nil {
			continue
		}
		loc := &PQLocal{Sym: sym, Decl: st, Type: typeOf(st)}
		an.Locals[sym] = loc
		switch {
		case fd.Yields:
			loc.Reason = "it is declared in a generator body"
		case generic:
			loc.Reason = "it is declared in a generic function"
		case BoundedAboveFrameStorage(loc.Type):
			loc.Reason = "its storage exceeds the frame limit"
		case !BoundedPQElemInline(BoundedPQElem(loc.Type)):
			loc.Reason = "its element type is not a signed integer, code point or real, the elements the frame form orders"
		}
	}
	// the references to each local, and the uses that stay in place
	allowed := map[*parse.IdentExpr]bool{}
	refsOf := func(e parse.Expr) *PQLocal {
		id, ok := e.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		if s := cr.Refs[id]; s != nil {
			return an.Locals[s]
		}
		return nil
	}
	isInitCall := func(e parse.Expr) *parse.CallExpr {
		c, ok := e.(*parse.CallExpr)
		if ok && len(c.Args) == 0 && pqCallName(c) == "priority_queue" {
			return c
		}
		return nil
	}
	record := func(loc *PQLocal, c *parse.CallExpr, op PQOp) {
		an.Ops[c] = op
		an.Targets[c] = loc
	}
	setReason := func(loc *PQLocal, r string) {
		if loc != nil && loc.Reason == "" {
			loc.Reason = r
		}
	}
	for _, st := range decls {
		loc := an.Locals[symOf(st)]
		if loc == nil {
			continue
		}
		var init parse.Expr
		switch d := st.(type) {
		case *parse.TypedVarDecl:
			init = d.Init
		case *parse.MutableVarDecl:
			init = d.Init
		}
		if c := isInitCall(init); c != nil {
			record(loc, c, PQOpInit)
		} else {
			setReason(loc, "it is initialised by an expression other than `priority_queue()`")
		}
	}
	parse.Walk(fd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.NameBindStmt:
			loc := refsOf(x.LHS)
			if loc == nil {
				return
			}
			allowed[x.LHS.(*parse.IdentExpr)] = true
			if c := isInitCall(x.RHS); c != nil {
				record(loc, c, PQOpInit)
				return
			}
			if c, ok := x.RHS.(*parse.CallExpr); ok && pqCallName(c) == "enqueue" && len(c.Args) == 2 {
				if refsOf(c.Args[0].Value) == loc && !c.Args[0].Mutable && !c.Args[0].From &&
					!c.Args[1].Mutable && !c.Args[1].From {
					if _, isMember := c.Func.(*parse.MemberExpr); !isMember || pqPackageCall(cr, c) {
						allowed[c.Args[0].Value.(*parse.IdentExpr)] = true
						record(loc, c, PQOpEnqueue)
						return
					}
				}
			}
			setReason(loc, "it is assigned by an expression other than `priority_queue()` and `enqueue` of itself")
		case *parse.CallExpr:
			name := pqCallName(x)
			if m, ok := x.Func.(*parse.MemberExpr); ok {
				// the method form `q.count()`: a read of the receiver
				if loc := refsOf(m.Object); loc != nil && !pqPackageCall(cr, x) {
					if pqReadCalls[name] && len(x.Args) == 0 {
						allowed[m.Object.(*parse.IdentExpr)] = true
					}
					return
				}
			}
			if len(x.Args) == 0 {
				return
			}
			loc := refsOf(x.Args[0].Value)
			if loc == nil || x.Args[0].From {
				return
			}
			id := x.Args[0].Value.(*parse.IdentExpr)
			switch {
			case name == "dequeue" && x.Args[0].Mutable && len(x.Args) == 1:
				allowed[id] = true
				record(loc, x, PQOpDequeue)
			case pqReadCalls[name] && !x.Args[0].Mutable && len(x.Args) == 1:
				allowed[id] = true
			}
		}
	})
	parse.Walk(fd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.IdentExpr:
			if allowed[x] {
				return
			}
			s := cr.Refs[x]
			if s == nil {
				return
			}
			loc := an.Locals[s]
			if loc == nil {
				return
			}
			if nested[x] {
				setReason(loc, "it is captured by a nested function")
				return
			}
			setReason(loc, "it is used other than by `enqueue`, `dequeue`, `peek`, `count` and `is_empty` on it")
		case *parse.DestructureStmt:
			for _, nm := range x.Names {
				for _, loc := range an.Locals {
					if loc.Sym.Name == nm.Name {
						setReason(loc, "it is a destructure target")
					}
				}
			}
		}
	})
	// a local that is the heap instance runs nothing in place
	for c, loc := range an.Targets {
		if loc.Reason != "" {
			delete(an.Ops, c)
			delete(an.Targets, c)
		}
	}
	return an
}

// pqPackageCall reports a member call whose object is a package name
// (`Collections.enqueue(q, e)`), not a receiver.
func pqPackageCall(cr *CheckResult, x *parse.CallExpr) bool {
	m, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return false
	}
	id, ok := m.Object.(*parse.IdentExpr)
	if !ok {
		return false
	}
	s := cr.Refs[id]
	return s != nil && s.Kind == SymPackage
}

// PQHeapReason is the diagnostic fragment for a BoundedPriorityQueue local
// of a function the frame form does not cover.
func PQHeapReason(loc *PQLocal) string {
	if loc == nil || loc.Reason == "" {
		return ""
	}
	return loc.Reason + ", so it is the heap PriorityQueue instance"
}
