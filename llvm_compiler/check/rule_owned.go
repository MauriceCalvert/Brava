package check

import (
	"bravac/parse"
)

// ---- owned parameters (finding #1277, D-RC-7's reserved bit) ---------------
//
// A parameter is OWNED when the function's body gives its whole value to a
// holder: it returns it, stores it in a group, class or collection, assigns
// it to a field or an element, hands it to a channel or a task, or passes it
// to a parameter that is itself owned. The caller then moves a reference it
// no longer needs into the call (a temporary: `Pair(make(1), make(2))`)
// instead of keeping it and dropping it after, and the body moves the
// reference on instead of duplicating it: the dup/drop pair across the call
// is gone. Every other parameter is borrowed (D-RC-12).
//
// The fact is a function of the declaration alone, so a caller of another
// unit reads the same fact its callee's unit computed: this unit's own
// records are written by recordOwned and the unit's interface states them
// (`owns`, R-12-MULTIFILE-9). It only claims what the body does with the
// parameter as a whole value: a field read of a parameter takes its own
// reference to the field, so a function that only reads parts keeps its
// parameter borrowed (an owned parameter would cost each caller that still
// holds its value a dup).
//
// An owned parameter is a convention of the compiled function, not an
// aliasing rule: the checker's borrow rules read `retains`, never this. A
// value the callee keeps is never a frame block either way: the frame's
// escape rule passes one only to a parameter the body reads in place.
//
// Rule P (docs/implement/ir_codegen_review.md 5.6): the fact is the LEAST
// FIXPOINT over the unit's call graph. Every parameter starts borrowed; a
// parameter becomes owned when the body has a consuming use of it reached by
// whole-value bindings alone (the list above, a store into an element of it,
// a Core update of it, or an argument at an owned parameter of a callee),
// the callee's fact taken from the current approximation for a function of
// this unit and from its interface for one of another unit; the unit's
// functions are re-examined until nothing changes (recordOwned). Raising a
// fact only ever raises others, so the iteration ends, at the same answer
// whatever the order of the declarations (a memo of "in progress = borrowed"
// gave a recursion's members an answer that depended on which was asked
// first). A generic function of a program package takes part (Som's
// `Vector(T)`): a parameter whose type is a List, Set, Map or class over
// its type parameters holds a counted reference whatever they are; an
// instance whose parameter type is a Releasable one keeps that parameter
// borrowed, at the function and at each call alike (the lowerer's
// effective mask, oir.Builder.OwnedBit). Core's generic functions take part
// too (finding #2274): an instance is emitted as owned body plus borrowed
// entry under the instance's symbol, so a call the lowering writes by hand
// still reaches a borrowing function; the runtime's keep borrowed
// parameters.
//
// Rule T (5.7) adds one consuming use: a part of the parameter, a counted
// field read from it (`bag.items`) or a local bound whole from one, used
// as the list above uses a value. An owned parameter is taken apart at its
// first read (oir/take.go), so the part's consumption is the parameter's.

// ownedEligible reports whether fd may have owned parameters at all: a
// function with a body of its own, with no nested function and no yield; a
// generic one only in a program package.
func (c *checker) ownedEligible(fd *parse.FunctionDecl) bool {
	if fd == nil || fd.Body == nil || fd.Interface || fd.IsExternal || fd.IsSeparate || fd.IntrinsicName != "" ||
		fd.Yields || fd.InvariantOf != "" || fd.ExportSym != "" {
		return false
	}
	sym := c.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || sym.Type.Kind != TkFunc || len(sym.Type.Params) != len(fd.Params) {
		return false
	}
	if c.ownedGeneric[fd] && !c.genericOwnedUnit() {
		return false
	}
	for i, p := range fd.Params {
		if (p.TypeParam != nil || hasTypeParamTI(sym.Type.Params[i])) && !c.genericOwnedUnit() {
			return false
		}
	}
	// A function generic in its results alone (`connect_link`'s link
	// types) is emitted as instances as well, which take every parameter
	// as a loan (lower/oir_auto.go, emit:owned-instance).
	for _, r := range sym.Type.Returns {
		if hasTypeParamTI(r) && !c.genericFn(fd, sym) {
			return false
		}
	}
	nested := false
	parse.Walk(fd.Body, func(n parse.Node) {
		if _, ok := n.(*parse.NestedFuncStmt); ok {
			nested = true
		}
	})
	return !nested
}

// genericFn reports whether fd is generic: a member of a generic class or a
// function over a type parameter.
func (c *checker) genericFn(fd *parse.FunctionDecl, sym *Symbol) bool {
	if c.ownedGeneric[fd] {
		return true
	}
	for i, p := range fd.Params {
		if p.TypeParam != nil || (i < len(sym.Type.Params) && hasTypeParamTI(sym.Type.Params[i])) {
			return true
		}
	}
	return false
}

// genericOwnedUnit reports whether this unit's generic functions take part
// in the inference: a program package's and Core's (finding #2274: Core's
// generic operations, PriorityQueue's `enqueue`, are functions like any
// other), not the runtime's. A Core instance is split like any other
// (instanceOwnedSplit): its borrowed entry keeps the symbol a call the
// lowering writes by hand reaches, and emitCall's calls honour the mask.
func (c *checker) genericOwnedUnit() bool {
	return !c.inRuntimeUnit()
}

// ownedParamType reports whether a parameter of type ti can be owned: a
// counted value that is not Releasable. One whose type mentions a type
// parameter is a List, Set, Map or class over it (counted whatever the type
// arguments are; Releasable or not per instance, which the lowerer decides).
func (c *checker) ownedParamType(ti *TypeInfo) bool {
	if ti == nil || !holdsReference(ti.Kind) {
		return false
	}
	if mentionsTypeParam(ti) || hasTypeParamTI(ti) {
		switch ti.Kind {
		case TkSequence, TkSet, TkCollection, TkClass:
		default:
			return false
		}
	}
	return !typeImplementsReleasable(c.cr, ti) && !c.relTI(ti)
}

// parameterOwned reports whether fd takes its i-th argument by move: the
// recorded fact (another unit's interface, or this unit's settled
// fixpoint), else the fixpoint's current approximation (ownedCur), else
// borrowed.
func (c *checker) parameterOwned(fd *parse.FunctionDecl, i int) bool {
	if fd == nil || i < 0 || i >= len(fd.Params) {
		return false
	}
	if eff := c.cr.Effects; eff != nil {
		if rec, ok := eff.Owned[fd]; ok {
			return i < len(rec) && rec[i]
		}
	}
	if rec, ok := c.ownedCur[fd]; ok {
		return i < len(rec) && rec[i]
	}
	return false
}

// computeOwned is one step of the fixpoint for parameter i of fd: whether,
// with the callees' facts as parameterOwned gives them now, the body
// consumes the parameter.
func (c *checker) computeOwned(fd *parse.FunctionDecl, i int) bool {
	p := fd.Params[i]
	if p.Mutable || p.Default != nil || p.From || p.TypeParam != nil {
		return false
	}
	sym := c.cr.Symbols[fd]
	if !c.ownedParamType(sym.Type.Params[i]) {
		return false
	}
	if pt := sym.Type.Params[i]; c.isStdlib && c.genericFn(fd, sym) && (pt.Kind != TkClass || len(pt.Fields) == 0) {
		// a Core generic function's collection parameter: a List, Set or
		// Map operation (the built-in collection classes, which declare no
		// field) is the lowering's own (its in-place update at the
		// argument's last use, coreUpdates), never a call of the
		// function's instance; a class with fields (PriorityQueue's
		// `enqueue`, #2274) is called like any other
		return false
	}
	param := c.paramSymbol(fd, i)
	if param == nil {
		return false
	}
	// the locals bound whole from the parameter (`field_l: Box = a`: the
	// body a constructor desugars to) hold the same reference
	aliases := map[*Symbol]bool{param: true}
	// a counted field of the parameter (`bag.items`), and the locals bound
	// whole from one (`stuff: List(T) = bag.items`): a part of the
	// parameter, which rule T takes out of an owned parameter (docs/
	// implement/ir_codegen_review.md 5.7, "a take" among the consuming
	// uses of 5.6), so that a consuming use of the part is the parameter's
	parts := map[*Symbol]bool{}
	isRootRead := func(e parse.Expr) bool {
		m, ok := e.(*parse.MemberExpr)
		if !ok {
			return false
		}
		id, ok := m.Object.(*parse.IdentExpr)
		if !ok || !aliases[c.cr.Refs[id]] {
			return false
		}
		ot := c.cr.TypeOf[m.Object]
		ft := c.cr.TypeOf[m]
		return ot != nil && ot.Kind == TkClass && ft != nil && c.ownedParamType(ft)
	}
	for changed := true; changed; {
		changed = false
		parse.Walk(fd.Body, func(n parse.Node) {
			var lhs *Symbol
			var rhs parse.Expr
			switch st := n.(type) {
			case *parse.TypedVarDecl:
				rhs, lhs = st.Init, c.declSymbol(fd, st.Name.Name)
			case *parse.MutableVarDecl:
				rhs, lhs = st.Init, c.declSymbol(fd, st.Name.Name)
			case *parse.NameBindStmt:
				if id, ok := st.LHS.(*parse.IdentExpr); ok {
					lhs, rhs = c.cr.Refs[id], st.RHS
				}
			}
			if id, ok := rhs.(*parse.IdentExpr); ok && lhs != nil && lhs != param && !aliases[lhs] && aliases[c.cr.Refs[id]] {
				aliases[lhs] = true
				changed = true
			}
			if lhs != nil && lhs != param && !aliases[lhs] && !parts[lhs] && lhs.Kind != SymField {
				if id, ok := rhs.(*parse.IdentExpr); (ok && parts[c.cr.Refs[id]]) || isRootRead(rhs) {
					parts[lhs] = true
					changed = true
				}
			}
		})
	}
	isParam := func(e parse.Expr) bool {
		if id, ok := e.(*parse.IdentExpr); ok {
			return aliases[c.cr.Refs[id]] || parts[c.cr.Refs[id]]
		}
		return isRootRead(e)
	}
	isRoot := func(e parse.Expr) bool {
		id, ok := e.(*parse.IdentExpr)
		return ok && c.cr.Refs[id] == param
	}
	owned, reassigned := false, false
	parse.Walk(fd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.ReturnStmt:
			for _, v := range x.Values {
				if isParam(v) {
					owned = true
				}
			}
		case *parse.NameBindStmt:
			switch x.LHS.(type) {
			case *parse.IdentExpr:
				if isRoot(x.LHS) {
					reassigned = true
				}
				// a constructor's field assignment `field = param` (§7.4)
				if id := x.LHS.(*parse.IdentExpr); isParam(x.RHS) {
					if fs := c.cr.Refs[id]; fs != nil && fs.Kind == SymField {
						owned = true
					}
				}
			case *parse.MemberExpr:
				if isParam(x.RHS) {
					owned = true
				}
			case *parse.IndexExpr:
				if isParam(x.RHS) {
					owned = true
				}
				// a store into an element of the parameter (`xs[k] = v`,
				// `xs = set(xs, k, v)`): an update that consumes the
				// collection (rule P's `update:store-element`)
				if lhs := x.LHS.(*parse.IndexExpr); isParam(lhs.Array) {
					owned = true
				}
			}
		case *parse.CompoundAssignStmt:
			if isRoot(x.LHS) {
				reassigned = true
			}
		case *parse.CallExpr:
			if c.isConstructorCallee(x.Func) {
				for _, a := range x.Args {
					if isParam(a.Value) {
						owned = true
					}
				}
				return
			}
			if first, keeps := handsOver(x); keeps {
				for j, a := range x.Args {
					if j >= first && isParam(a.Value) {
						owned = true
					}
				}
				return
			}
			if callee := c.userCallee(x); callee != nil {
				if len(x.Args) == len(callee.Params) {
					for j, a := range x.Args {
						if !a.Mutable && isParam(a.Value) && c.parameterOwned(callee, j) {
							owned = true
						}
					}
				}
				return
			}
			if growsInPlace[calleeName(x.Func)] || c.collectionLiteral(x) {
				for _, a := range x.Args {
					if isParam(a.Value) {
						owned = true
					}
				}
				return
			}
			// a Core update of the parameter's collection (rule P: a Core
			// operation is a function whose collection parameter is owned;
			// the lowering updates it in place at its last use)
			if coreUpdates[calleeName(x.Func)] {
				if _, ident := x.Func.(*parse.IdentExpr); ident && len(x.Args) > 0 && !x.Args[0].Mutable && isParam(x.Args[0].Value) {
					owned = true
				}
			}
		}
	})
	return owned && !reassigned
}

// coreUpdates are the Core collection operations, beyond growsInPlace, that
// return their first (collection) argument updated, which the lowering
// updates in place when that argument dies with the call (rebindUpdate,
// lastUseUpdate).
var coreUpdates = map[string]bool{
	"remove": true, "set": true, "merge": true, "intersect": true, "difference": true,
	"sort": true, "clear": true, "slice": true,
}

// recordOwned writes, for every top-level function of the unit, which
// parameters it takes by move into the shared effect table: the least
// fixpoint of computeOwned over the unit's functions (rule P).
func (c *checker) recordOwned() {
	if c.cr.Effects == nil {
		c.cr.Effects = NewEffectTable()
	}
	if c.cr.Effects.Owned == nil {
		c.cr.Effects.Owned = map[*parse.FunctionDecl][]bool{}
	}
	recs := map[*parse.FunctionDecl][]bool{}
	generic := map[*parse.FunctionDecl]bool{} // the members of a generic class: emitted as instances
	for _, d := range c.file.Decls {
		var visit func(n parse.Node)
		visit = func(n parse.Node) {
			switch x := n.(type) {
			case *parse.ClassDecl:
				if len(x.Params) > 0 {
					for _, ms := range [][]parse.Node{x.Public, x.Private} {
						for _, m := range ms {
							if fd, ok := m.(*parse.FunctionDecl); ok {
								generic[fd] = true
							}
						}
					}
				}
			case *parse.PackageDecl:
				for _, m := range x.Decls {
					visit(m)
				}
			}
		}
		visit(d)
	}
	c.ownedGeneric = generic
	defer func() { c.ownedGeneric = nil }()
	var cands []*parse.FunctionDecl
	cur := map[*parse.FunctionDecl][]bool{}
	walkDecls(c.file, func(fd *parse.FunctionDecl) {
		if fd.Body == nil || fd.Interface || c.cr.Effects.Owned[fd] != nil || cur[fd] != nil || !c.ownedEligible(fd) {
			return
		}
		cands = append(cands, fd)
		cur[fd] = make([]bool, len(fd.Params))
	})
	c.ownedCur = cur
	defer func() { c.ownedCur = nil }()
	for changed := true; changed; {
		changed = false
		for _, fd := range cands {
			rec := cur[fd]
			for i := range fd.Params {
				if !rec[i] && c.computeOwned(fd, i) {
					rec[i] = true
					changed = true
				}
			}
		}
	}
	for _, fd := range cands {
		rec := cur[fd]
		for _, o := range rec {
			if o {
				recs[fd] = rec
				break
			}
		}
	}
	for fd, rec := range recs {
		c.cr.Effects.Owned[fd] = rec
	}
}

// OwnedParams is the fact recorded for fd: per parameter, whether the
// function takes the argument by move. Nil when it has none.
func (t *EffectTable) OwnedParams(fd *parse.FunctionDecl) []bool {
	if t == nil {
		return nil
	}
	return t.Owned[fd]
}
