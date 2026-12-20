package check

import (
	"fmt"

	"bravac/parse"
)

// iterAdvanceDecls supplies call-graph edges for the implicit calls made
// by a direct loop or yield delegation over a concrete Iterable.
func (c *checker) iterAdvanceDecls(n parse.Node) []*parse.FunctionDecl {
	var source parse.Expr
	switch stmt := n.(type) {
	case *parse.ForStmt:
		source = stmt.Iter
	case *parse.YieldFromStmt:
		source = stmt.Iter
	default:
		return nil
	}
	for {
		at, ok := source.(*parse.IndexExpr)
		if !ok || at.Via != "at" {
			break
		}
		source = at.Index
	}
	var out []*parse.FunctionDecl
	for _, sym := range c.classIterFunctions(source) {
		out = append(out, sym.Decl.(*parse.FunctionDecl))
	}
	return out
}

func (c *checker) blockIterAdvanceDecls(b *parse.Block) []*parse.FunctionDecl {
	var out []*parse.FunctionDecl
	w := astWalker{skipTryBody: true, stmtPred: func(s parse.Stmt) bool {
		out = append(out, c.iterAdvanceDecls(s)...)
		return false
	}}
	w.walkBlock(b)
	return out
}

// R-06-ITER-EFFECT-1 (finding #1294), the consumer half: advancing an
// effect-carrying Iterable/Iterator is a call with the effects its type
// states.

// advancedIterTypes returns the effect-carrying iterable types the node n
// advances: a `for` loop or `yield from` over one, and a call of a Core
// operation (a terminal such as to_list, count, next) given one. A call of
// a function of the unit itself does not advance at the call: the value is
// judged against its slot there, and the function's own body is analysed.
func (c *checker) advancedIterTypes(n parse.Node) []*TypeInfo {
	switch x := n.(type) {
	case *parse.ForStmt:
		return c.iterTypesOf(x.Iter)
	case *parse.YieldFromStmt:
		return c.iterTypesOf(x.Iter)
	case *parse.CallExpr:
		if isPipelineExpr(x) || c.isFunctionValueCall(x) {
			return nil
		}
		if fd := c.siteCallee(x); fd != nil && fd.Body != nil {
			if _, own := c.cr.Symbols[fd]; own {
				return nil
			}
		}
		var out []*TypeInfo
		if m, ok := x.Func.(*parse.MemberExpr); ok && !c.isPackageObject(m.Object) {
			out = append(out, c.iterTypesOf(m.Object)...)
		}
		for _, a := range x.Args {
			out = append(out, c.iterTypesOf(a.Value)...)
		}
		return out
	}
	return nil
}

// classIterEffects judges an object of a unit's own class that implements
// Iterable (class-based sources): advancing it runs the class's `iterator`
// function and the `next` function of the iterator class that returns, so
// the object has the union of their effects, read where it is created.
func (c *checker) classIterEffects(e parse.Expr) (valueEffects, string, bool) {
	var v valueEffects
	funcs := c.classIterFunctions(e)
	if len(funcs) == 0 {
		return v, "", false
	}
	seenP, seenR := map[string]bool{}, map[string]bool{}
	add := func(w valueEffects) {
		v.impure = v.impure || w.impure
		v.open = v.open || w.open
		for _, n := range w.payloads {
			if !seenP[n] {
				seenP[n] = true
				v.payloads = append(v.payloads, n)
			}
		}
		for _, n := range w.resources {
			if !seenR[n] {
				seenR[n] = true
				v.resources = append(v.resources, n)
			}
		}
	}
	for _, sym := range funcs {
		add(c.effectsOfFunction(sym))
	}
	t := unwrapRef(c.cr.TypeOf[e])
	return v, fmt.Sprintf("the class %s, whose iterator and next", DisplayName(c.cr, t)), true
}

func (c *checker) classIterFunctions(e parse.Expr) []*Symbol {
	t := unwrapRef(c.cr.TypeOf[e])
	if t == nil || t.Kind != TkClass {
		return nil
	}
	sym := c.cr.SymbolForType(t)
	if sym == nil {
		return nil
	}
	if cd, ok := sym.Decl.(*parse.ClassDecl); !ok || cd.External {
		return nil
	}
	var funcs []*Symbol
	firstParamIs := func(fd *parse.FunctionDecl, ct *TypeInfo) bool {
		fs := c.cr.Symbols[fd]
		if fs == nil || fs.Type == nil || len(fs.Type.Params) == 0 {
			return false
		}
		p := unwrapRef(fs.Type.Params[0])
		return p != nil && (p == ct || (p.Kind == TkClass && DisplayName(c.cr, p) == DisplayName(c.cr, ct)))
	}
	var iterClass *TypeInfo
	fds := fileFunctions(c.file)
	if c.classTypeListsContract(t, "Iterator") {
		iterClass = t
	} else if c.classTypeListsContract(t, "Iterable") {
		for _, fd := range fds {
			if fd.Name.Name == "iterator" && fd.Body != nil && len(fd.Params) == 1 && firstParamIs(fd, t) {
				if fs := c.cr.Symbols[fd]; fs != nil {
					funcs = append(funcs, fs)
					if !fd.Yields && fs.Type != nil && len(fs.Type.Returns) == 1 {
						iterClass = unwrapRef(fs.Type.Returns[0])
					}
				}
			}
		}
	}
	if iterClass != nil && iterClass.Kind == TkClass {
		for _, fd := range fds {
			if fd.Name.Name == "next" && fd.Body != nil && len(fd.Params) == 1 && fd.Params[0].Mutable && firstParamIs(fd, iterClass) {
				if fs := c.cr.Symbols[fd]; fs != nil {
					funcs = append(funcs, fs)
				}
			}
		}
	}
	return funcs
}

// blockAdvancedIterTypes returns every effect-carrying iterable type the
// statements of b advance outside a try body (whose panics are caught
// there).
func (c *checker) blockAdvancedIterTypes(b *parse.Block) []*TypeInfo {
	var out []*TypeInfo
	if b == nil {
		return nil
	}
	w := astWalker{skipTryBody: true,
		stmtPred: func(s parse.Stmt) bool {
			out = append(out, c.advancedIterTypes(s)...)
			return false
		},
		exprPred: func(e parse.Expr) bool {
			if call, ok := e.(*parse.CallExpr); ok {
				out = append(out, c.advancedIterTypes(call)...)
			}
			return false
		}}
	w.walkBlock(b)
	return out
}
