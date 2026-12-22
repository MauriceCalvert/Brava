package check

import (
	"strings"

	"bravac/parse"
)

// Position typing (§2.13, ruling R51; finding #432). `Position(xs)` is
// the type of the valid positions of the List (or String) bound to xs.
// The checks are made over the AST, per top-level function:
//
//   - R-02-POS-1 (E_TYPE): the argument of Position(...) is the name of a
//     parameter or local of a List or String type — not a field, element
//     or other expression. A parameter's list is an earlier parameter
//     (R-11-POSPARAM-1).
//   - R-02-POS-7 (E_POSITION_ESCAPE): a position type is the type of a
//     local, for variable, parameter or result only — never of a group
//     or class field, a collection element, a Map key or value, or a
//     channel payload.
//   - R-02-POS-2 / R-11-POSPARAM-1 (E_TYPE): what is bound or passed
//     where a Position(xs) is expected must be a position of that same
//     binding: an integer never narrows implicitly to a position, nor a
//     position of one list to another.
//   - R-02-POS-6 (E_POSITION_STALE): an assignment to xs other than an
//     element update `xs[p] = v`, a loan `f(mutable xs)` or a move out
//     of xs kills every position of xs; reading a dead one is rejected.
//     A for variable over xs'range is dead for the rest of the loop —
//     every later iteration included — once the body may kill xs.
func (c *checker) rulePositions(fd *parse.FunctionDecl) {
	if fd == nil || c.inRuntimeUnit() { // (Core too, #3471)
		return
	}
	pw := &posWalk{c: c, fd: fd, listOf: map[*Symbol]*Symbol{}, reported: map[parse.Span]bool{}}
	pw.checkSignature()
	if fd.Body == nil {
		return
	}
	pw.collect()
	pw.checkPositionOps()
	pw.checkBindings()
	pw.checkCaptures()
	pw.block(fd.Body, map[*Symbol]bool{})
}

// checkCaptures is R-02-POS-7's last clause (finding #466): a nested
// function may not capture a position binding of its enclosing function
// (E_POSITION_ESCAPE) — the closure could outlive the list's value.
// Names are unique within a function (no shadowing), so a name the
// nested function does not declare itself is a capture.
func (w *posWalk) checkCaptures() {
	parse.Walk(w.fd.Body, func(n parse.Node) {
		ns, ok := n.(*parse.NestedFuncStmt)
		if !ok || ns.Decl == nil || ns.Decl.Body == nil {
			return
		}
		own := map[string]bool{}
		for _, p := range ns.Decl.Params {
			own[p.Name.Name] = true
		}
		parse.Walk(ns.Decl.Body, func(m parse.Node) {
			switch d := m.(type) {
			case *parse.TypedVarDecl:
				own[d.Name.Name] = true
			case *parse.MutableVarDecl:
				own[d.Name.Name] = true
			case *parse.ForStmt:
				own[d.Var.Name] = true
			}
		})
		reported := map[string]bool{}
		parse.Walk(ns.Decl.Body, func(m parse.Node) {
			id, ok := m.(*parse.IdentExpr)
			if !ok || own[id.Name.Name] || reported[id.Name.Name] {
				return
			}
			sym := w.c.cr.Refs[id]
			if sym == nil || w.listOf[sym] == nil {
				return
			}
			reported[id.Name.Name] = true
			w.c.errorf(id.Span, "E_POSITION_ESCAPE",
				"the nested function %s captures %s, a position of %s: a position cannot be captured, it could outlive its list's value; pass it as a parameter, or capture the Integral value (R-02-POS-7)",
				ns.Decl.Name.Name, id.Name.Name, w.listOf[sym].Name)
		})
	})
}

// checkPositionEscape is the R-02-POS-7 pass over declarations: group
// and class fields, and every collection / channel type argument in the
// file.
func (c *checker) checkPositionEscape() {
	report := func(at parse.Span, where string) {
		c.errorf(at, "E_POSITION_ESCAPE",
			"a position type cannot be the type of %s: it could outlive its list's value; store the Integral value and narrow it back with 'try where it is used (R-02-POS-7)",
			where)
	}
	var visit func(d parse.Node)
	visit = func(d parse.Node) {
		switch x := d.(type) {
		case *parse.PackageDecl:
			for _, m := range x.Decls {
				visit(m)
			}
		case *parse.GroupDecl:
			for _, f := range x.Fields {
				if mentionsPosition(f.Typ) {
					report(f.Span, "the group field "+f.Name.Name)
				}
			}
		case *parse.ClassDecl:
			for _, m := range x.Private {
				switch v := m.(type) {
				case *parse.TypedVarDecl:
					if mentionsPosition(v.Typ) {
						report(v.Span, "the class field "+v.Name.Name)
					}
				case *parse.MutableVarDecl:
					if mentionsPosition(v.Typ) {
						report(v.Span, "the class field "+v.Name.Name)
					}
				}
			}
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
	parse.Walk(c.file, func(n parse.Node) {
		pt, ok := n.(*parse.ParamType)
		if !ok {
			return
		}
		switch contractName(pt.Base) {
		case "List", "Set", "Map", "Sender", "Receiver", "SharedSender", "SharedReceiver", "Iterable", "PriorityQueue":
		default:
			return
		}
		for _, a := range pt.Args {
			if mentionsPosition(a) {
				report(pt.Span, "a "+contractName(pt.Base)+" element, key or value")
				return
			}
		}
	})
}

// positionList returns the list name of a `Position(xs)`,
// `@Position(xs)` or `Range(Position(xs))` type expression, the
// argument expression, and whether te is one.
func positionList(te parse.TypeExpr) (string, parse.TypeExpr, bool) {
	switch t := te.(type) {
	case *parse.RefType:
		return positionList(t.Elem)
	case *parse.ParamType:
		switch contractName(t.Base) {
		case "Position":
			if len(t.Args) != 1 {
				return "", nil, true
			}
			if nt, ok := t.Args[0].(*parse.NamedType); ok && len(nt.Name) == 1 {
				return nt.Name[0].Name, t.Args[0], true
			}
			return "", t.Args[0], true
		case "Range":
			if len(t.Args) == 1 {
				return positionList(t.Args[0])
			}
		}
	}
	return "", nil, false
}

func mentionsPosition(te parse.TypeExpr) bool {
	switch t := te.(type) {
	case *parse.RefType:
		return mentionsPosition(t.Elem)
	case *parse.ParamType:
		if contractName(t.Base) == "Position" {
			return true
		}
		for _, a := range t.Args {
			if mentionsPosition(a) {
				return true
			}
		}
	}
	return false
}

func isListTypeExpr(te parse.TypeExpr) bool {
	switch contractName(te) {
	case "List", "String":
		return true
	}
	return false
}

type posWalk struct {
	c      *checker
	fd     *parse.FunctionDecl
	listOf map[*Symbol]*Symbol // position binding → its list binding
	// reported de-duplicates E_POSITION_STALE: a loop body is walked
	// twice (first and later iterations).
	reported map[parse.Span]bool
}

// checkSignature applies R-02-POS-1 / R-11-POSPARAM-1 to the parameters
// and result types.
func (w *posWalk) checkSignature() {
	earlier := map[string]parse.TypeExpr{}
	check := func(te parse.TypeExpr, at parse.Span, what string, params map[string]parse.TypeExpr) {
		name, arg, ok := positionList(te)
		if !ok {
			return
		}
		lt, known := params[name]
		if name == "" || !known || !isListTypeExpr(lt) {
			w.c.errorf(at, "E_TYPE",
				"the argument of Position(...) in %s must be an earlier List or String parameter of %s, not %s (R-02-POS-1, R-11-POSPARAM-1)",
				what, w.fd.Name.Name, typeExprText(arg))
		}
	}
	for _, p := range w.fd.Params {
		check(p.Typ, p.Span, "parameter "+p.Name.Name, earlier)
		earlier[p.Name.Name] = p.Typ
	}
	for _, r := range w.fd.Returns {
		check(r, w.fd.Name.Span, "the result type", earlier)
	}
}

func typeExprText(te parse.TypeExpr) string {
	switch t := te.(type) {
	case *parse.NamedType:
		parts := make([]string, len(t.Name))
		for i, n := range t.Name {
			parts[i] = n.Name
		}
		return strings.Join(parts, ".")
	case nil:
		return "nothing"
	}
	return "an expression"
}

// symbolNamed finds the Symbol of a parameter or local of fd by name,
// through a reference to it in the body.
func (w *posWalk) symbolNamed(name string) *Symbol {
	var found *Symbol
	parse.Walk(w.fd.Body, func(n parse.Node) {
		if found != nil {
			return
		}
		if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == name {
			if sym := w.c.cr.Refs[id]; sym != nil && (sym.Kind == SymVariable || sym.Kind == SymParameter) {
				found = sym
			}
		}
	})
	return found
}

// collect maps every position binding of fd to its list binding: typed
// parameters and locals, and for variables over xs'range.
func (w *posWalk) collect() {
	for _, p := range w.fd.Params {
		if name, _, ok := positionList(p.Typ); ok && name != "" {
			ps, ls := w.symbolNamed(p.Name.Name), w.symbolNamed(name)
			if ps != nil && ls != nil {
				w.listOf[ps] = ls
			}
		}
	}
	locals := map[string]parse.TypeExpr{}
	for _, p := range w.fd.Params {
		locals[p.Name.Name] = p.Typ
	}
	parse.Walk(w.fd.Body, func(n parse.Node) {
		var name string
		var te parse.TypeExpr
		switch d := n.(type) {
		case *parse.TypedVarDecl:
			name, te = d.Name.Name, d.Typ
		case *parse.MutableVarDecl:
			name, te = d.Name.Name, d.Typ
		case *parse.ForStmt:
			if a, ok := d.Iter.(*parse.AttrExpr); ok && a.Attr.Name == "range" {
				if id, ok := a.X.(*parse.IdentExpr); ok {
					if ls := w.c.cr.Refs[id]; ls != nil && (ls.Kind == SymVariable || ls.Kind == SymParameter) {
						if vs := w.forVarSymbol(d); vs != nil {
							w.listOf[vs] = ls
						}
					}
				}
			}
			return
		default:
			return
		}
		if listName, arg, ok := positionList(te); ok {
			lt, known := locals[listName]
			if listName == "" || !known || !isListTypeExpr(lt) {
				w.c.errorf(parse.NodeSpan(n), "E_TYPE",
					"the argument of Position(...) must be the name of a List or String parameter or local, not %s; bind it to a local first (R-02-POS-1)",
					typeExprText(arg))
			} else if ps, ls := w.declaredSymbol(n, name), w.symbolNamed(listName); ps != nil && ls != nil {
				w.listOf[ps] = ls
			}
		}
		locals[name] = te
	})
}

// declaredSymbol is the symbol the declaration d introduces: the one a
// reference named name resolves to whose Decl is d, not merely the first
// binding of that name in the function (another `id` before it, a `for`
// variable among them, is another binding); nil when nothing reads it.
func (w *posWalk) declaredSymbol(d parse.Node, name string) *Symbol {
	var found *Symbol
	parse.Walk(w.fd.Body, func(n parse.Node) {
		if found != nil {
			return
		}
		if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == name {
			if sym := w.c.cr.Refs[id]; sym != nil && sym.Decl == d {
				found = sym
			}
		}
	})
	return found
}

func (w *posWalk) forVarSymbol(st *parse.ForStmt) *Symbol {
	var found *Symbol
	parse.Walk(st.Body, func(n parse.Node) {
		if found != nil {
			return
		}
		if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == st.Var.Name {
			if sym := w.c.cr.Refs[id]; sym != nil && sym.Kind == SymVariable {
				found = sym
			}
		}
	})
	return found
}

// positionOf returns the list binding e is a position of, or nil.
func (w *posWalk) positionOf(e parse.Expr) *Symbol {
	switch x := e.(type) {
	case *parse.IdentExpr:
		if sym := w.c.cr.Refs[x]; sym != nil {
			return w.listOf[sym]
		}
	case *parse.CallExpr:
		// R-02-POS-4: next(p) / previous(p) are positions of p's list;
		// midpoint / min / max of two positions of one list are too (of
		// two different lists they widen to Integral).
		switch universePositionOp(w.c.cr, x) {
		case "next", "previous":
			return w.positionOf(x.Args[0].Value)
		case "midpoint", "min", "max":
			if a := w.positionOf(x.Args[0].Value); a != nil && a == w.positionOf(x.Args[1].Value) {
				return a
			}
			return nil
		}
		// `Position(zs)'try(n)` is a position of zs.
		if a := TryAttrCall(x); a != nil {
			if pc := PositionTypeCall(a.X); pc != nil {
				if id, ok := pc.Args[0].Value.(*parse.IdentExpr); ok {
					return w.c.cr.Refs[id]
				}
			}
			return nil
		}
		callee := w.c.userCallee(x)
		if callee == nil {
			// A stdlib producer declared without a body
			// (first_position, last_position, index_of:
			// @Position(s), R-02-POS-3; finding #466).
			callee = w.c.declaredCallee(x)
		}
		if callee == nil || len(callee.Returns) != 1 {
			return nil
		}
		name, _, ok := positionList(callee.Returns[0])
		if !ok {
			return nil
		}
		for i, p := range callee.Params {
			if p.Name.Name == name && i < len(x.Args) {
				if id, ok := x.Args[i].Value.(*parse.IdentExpr); ok {
					return w.c.cr.Refs[id]
				}
			}
		}
	}
	return nil
}

// checkPositionOps applies R-02-POS-4 to the position operations: the
// argument of next(p) / previous(p), and both of midpoint(a, b), must be
// positions (E_TYPE) — the result's validity rests on it. min / max of
// two integers that are not both positions are integer operations. For
// next / previous it records p's list for the lowerer (PositionList).
func (w *posWalk) checkPositionOps() {
	parse.Walk(w.fd.Body, func(n parse.Node) {
		x, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		op := universePositionOp(w.c.cr, x)
		switch op {
		case "next", "previous":
			ls := w.positionOf(x.Args[0].Value)
			if ls == nil {
				w.c.errorf(parse.NodeSpan(x.Args[0].Value), "E_TYPE",
					"%s(p) takes a position, a Position(xs) value; this is an integer — narrow with Position(xs)'try(n) (R-02-POS-4)", op)
				return
			}
			id := &parse.IdentExpr{Span: parse.NodeSpan(x), Name: parse.Ident{Name: ls.Name, Span: parse.NodeSpan(x)}}
			w.c.cr.Refs[id] = ls
			w.c.cr.TypeOf[id] = ls.Type
			w.c.cr.PositionList[x] = id
		case "midpoint":
			a, b := w.positionOf(x.Args[0].Value), w.positionOf(x.Args[1].Value)
			if a == nil || a != b {
				w.c.errorf(parse.NodeSpan(x), "E_TYPE",
					"midpoint(a, b) takes two positions of the same list (R-02-POS-4); for integers write lo + Math.quotient(hi - lo, 2)")
			}
		}
	})
}

func isNoneExpr(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	return ok && id.Name.Name == "NONE"
}

// checkBindings applies R-02-POS-2 / R-11-POSPARAM-1 to initialisers,
// assignments and call arguments.
func (w *posWalk) checkBindings() {
	mismatch := func(at parse.Node, want *Symbol, got *Symbol) {
		from := "an integer"
		if got != nil {
			from = "a position of " + got.Name
		}
		w.c.errorf(parse.NodeSpan(at), "E_TYPE",
			"a Position(%s) is expected but this is %s; no integer narrows implicitly to a position, nor a position of one list to another — narrow with Position(%s)'try(n) (R-02-POS-2)",
			want.Name, from, want.Name)
	}
	bindsTo := func(target *Symbol, init parse.Expr) {
		want := w.listOf[target]
		if want == nil || init == nil || isNoneExpr(init) {
			return
		}
		if got := w.positionOf(init); got != want {
			mismatch(init, want, got)
		}
	}
	parse.Walk(w.fd.Body, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.TypedVarDecl:
			bindsTo(w.declaredSymbol(x, x.Name.Name), x.Init)
		case *parse.MutableVarDecl:
			bindsTo(w.declaredSymbol(x, x.Name.Name), x.Init)
		case *parse.NameBindStmt:
			if id, ok := x.LHS.(*parse.IdentExpr); ok {
				if sym := w.c.cr.Refs[id]; sym != nil {
					bindsTo(sym, x.RHS)
				}
			}
		case *parse.CallExpr:
			callee := w.c.userCallee(x)
			if callee == nil {
				return
			}
			for i, p := range callee.Params {
				name, _, ok := positionList(p.Typ)
				if !ok || name == "" || i >= len(x.Args) {
					continue
				}
				arg := x.Args[i].Value
				if isNoneExpr(arg) {
					continue
				}
				var want *Symbol
				for j, q := range callee.Params {
					if q.Name.Name == name && j < len(x.Args) {
						if id, ok := x.Args[j].Value.(*parse.IdentExpr); ok {
							want = w.c.cr.Refs[id]
						}
					}
				}
				got := w.positionOf(arg)
				if want == nil || got != want {
					target := name
					if want != nil {
						target = want.Name
					}
					from := "an integer"
					if got != nil {
						from = "a position of " + got.Name
					}
					w.c.errorf(parse.NodeSpan(arg), "E_TYPE",
						"parameter %s of %s takes a position of the list passed for %s (%s), but this is %s (R-11-POSPARAM-1, R-02-POS-2)",
						p.Name.Name, callee.Name.Name, name, target, from)
				}
			}
		}
	})
}

// ---- R-02-POS-6: staleness ----------------------------------------------

// kills reports the list bindings a statement kills: assigned (other
// than an element update), lent, or moved out of.
func (w *posWalk) kills(s parse.Stmt) map[*Symbol]bool {
	out := map[*Symbol]bool{}
	isList := func(sym *Symbol) bool {
		for _, l := range w.listOf {
			if l == sym {
				return true
			}
		}
		return false
	}
	note := func(e parse.Expr) {
		if id, ok := e.(*parse.IdentExpr); ok {
			if sym := w.c.cr.Refs[id]; sym != nil && isList(sym) {
				out[sym] = true
			}
		}
	}
	switch st := s.(type) {
	case *parse.NameBindStmt:
		note(st.LHS) // `xs = ...`; `xs[p] = v` is an IndexExpr and keeps positions
		if id, ok := st.RHS.(*parse.IdentExpr); ok {
			if sym := w.c.cr.Refs[id]; sym != nil && sym.Mutable && isList(sym) {
				out[sym] = true // a move out of a mutable list
			}
		}
	case *parse.CompoundAssignStmt:
		note(st.LHS)
	case *parse.DestructureStmt:
		for _, n := range st.Names {
			for _, l := range w.listOf {
				if l.Name == n.Name {
					out[l] = true
				}
			}
		}
	}
	// Loans anywhere in the statement's own expressions.
	var exprs []parse.Node
	switch st := s.(type) {
	case *parse.ExprStmt:
		exprs = append(exprs, st.Expr)
	case *parse.NameBindStmt:
		exprs = append(exprs, st.RHS)
	case *parse.TypedVarDecl:
		exprs = append(exprs, st.Init)
	case *parse.MutableVarDecl:
		exprs = append(exprs, st.Init)
	case *parse.ReturnStmt:
		for _, v := range st.Values {
			exprs = append(exprs, v)
		}
	}
	for _, e := range exprs {
		if e == nil {
			continue
		}
		parse.Walk(e, func(n parse.Node) {
			call, ok := n.(*parse.CallExpr)
			if !ok {
				return
			}
			for _, a := range call.Args {
				if a.Mutable {
					note(a.Value)
				}
			}
		})
	}
	return out
}

func (w *posWalk) killPositions(dead map[*Symbol]bool, lists map[*Symbol]bool) map[*Symbol]bool {
	if len(lists) == 0 {
		return dead
	}
	dead = loanCopy(dead)
	for p, l := range w.listOf {
		if lists[l] {
			dead[p] = true
		}
	}
	return dead
}

func (w *posWalk) readsStale(e parse.Node, dead map[*Symbol]bool) {
	if e == nil || len(dead) == 0 {
		return
	}
	parse.Walk(e, func(n parse.Node) {
		id, ok := n.(*parse.IdentExpr)
		if !ok {
			return
		}
		sym := w.c.cr.Refs[id]
		if sym == nil || !dead[sym] {
			return
		}
		delete(dead, sym) // report once per expression
		if w.reported[parse.NodeSpan(e)] {
			return
		}
		w.reported[parse.NodeSpan(e)] = true
		w.c.errorf(parse.NodeSpan(e), "E_POSITION_STALE",
			"%s is a position of an earlier value of %s, which has since been reassigned, lent or moved; positions die with their list's value (R-02-POS-6)",
			sym.Name, w.listOf[sym].Name)
	})
}

func (w *posWalk) block(b *parse.Block, dead map[*Symbol]bool) map[*Symbol]bool {
	if b == nil {
		return dead
	}
	for _, s := range b.Stmts {
		dead = w.stmt(s, dead)
	}
	return dead
}

func (w *posWalk) stmt(s parse.Stmt, dead map[*Symbol]bool) map[*Symbol]bool {
	declares := false
	switch st := s.(type) {
	case *parse.IfStmt:
		w.readsStale(st.Cond, dead)
		out := w.block(st.Then, loanCopy(dead))
		for _, e := range st.Elsifs {
			w.readsStale(e.Cond, dead)
			loanUnion(out, w.block(e.Body, loanCopy(dead)))
		}
		if st.Else != nil {
			loanUnion(out, w.block(st.Else, loanCopy(dead)))
		} else {
			loanUnion(out, dead)
		}
		return out
	case *parse.CaseStmt:
		w.readsStale(st.Subject, dead)
		out := loanCopy(dead)
		for _, wh := range st.Whens {
			loanUnion(out, w.block(wh.Body, loanCopy(dead)))
		}
		return out
	case *parse.WhileStmt, *parse.ForStmt, *parse.LoopStmt:
		var body *parse.Block
		switch l := st.(type) {
		case *parse.WhileStmt:
			w.readsStale(l.Cond, dead)
			body = l.Body
		case *parse.ForStmt:
			w.readsStale(l.Iter, dead)
			body = l.Body
			// The for variable is bound afresh each time the loop is
			// entered, over the range of the list's value at entry
			// (finding #2251): a kill of the list before the loop does
			// not reach it.
			if vs := w.forVarSymbol(l); vs != nil && dead[vs] {
				dead = loanCopy(dead)
				delete(dead, vs)
			}
		case *parse.LoopStmt:
			body = l.Body
		}
		// A kill anywhere in the body reaches every later iteration, so
		// walk the body with its own kills already applied.
		killed := map[*Symbol]bool{}
		parse.Walk(body, func(n parse.Node) {
			if s, ok := n.(parse.Stmt); ok {
				for l := range w.kills(s) {
					killed[l] = true
				}
			}
		})
		w.block(body, loanCopy(dead))
		again := w.killPositions(dead, killed)
		// Only the loop's own range variables, and positions killed in
		// the body, are dead in later iterations; report through a
		// second pass restricted to those.
		extra := map[*Symbol]bool{}
		for p := range again {
			if !dead[p] {
				extra[p] = true
			}
		}
		if len(extra) > 0 {
			w.block(body, extra)
		}
		out := loanCopy(dead)
		loanUnion(out, again)
		return out
	case *parse.TryStmt:
		body := w.block(st.Body, loanCopy(dead))
		var hout map[*Symbol]bool
		if st.HandlerCase != nil {
			hout = w.stmt(st.HandlerCase, loanCopy(body))
		} else {
			hout = w.block(st.Handler, loanCopy(body))
		}
		loanUnion(body, hout)
		return body
	case *parse.WithStmt:
		for _, b := range st.Bindings {
			w.readsStale(b.Init, dead)
		}
		var fout map[*Symbol]bool
		if st.Fail != nil {
			// the failure arm (R-15-WITH-33) is a path of its own
			fout = w.block(st.Fail.Body, loanCopy(dead))
		}
		out := w.block(st.Body, dead)
		if st.Handler != nil {
			loanUnion(out, w.block(st.Handler, loanCopy(out)))
		}
		if fout != nil {
			loanUnion(out, fout)
		}
		return out
	case *parse.NameBindStmt:
		w.readsStale(st.RHS, dead)
		if ix, ok := st.LHS.(*parse.IndexExpr); ok {
			w.readsStale(ix.Index, dead)
		}
		dead = w.killPositions(dead, w.kills(st))
		if id, ok := st.LHS.(*parse.IdentExpr); ok {
			if sym := w.c.cr.Refs[id]; sym != nil && dead[sym] {
				dead = loanCopy(dead)
				delete(dead, sym) // a fresh position of the current value
			}
		}
		return dead
	case *parse.CompoundAssignStmt:
		w.readsStale(st.LHS, dead)
		w.readsStale(st.RHS, dead)
	case *parse.TypedVarDecl:
		w.readsStale(st.Init, dead)
		declares = true
	case *parse.MutableVarDecl:
		w.readsStale(st.Init, dead)
		declares = true
	case *parse.DestructureStmt:
		w.readsStale(st.RHS, dead)
	case *parse.ExprStmt:
		w.readsStale(st.Expr, dead)
	case *parse.ReturnStmt:
		for _, v := range st.Values {
			w.readsStale(v, dead)
		}
	case *parse.YieldStmt:
		w.readsStale(st.Value, dead)
	case *parse.PanicStmt:
		w.readsStale(st.Value, dead)
	case *parse.AssertStmt:
		w.readsStale(st.Cond, dead)
		w.readsStale(st.Message, dead)
	case *parse.ExitWhenStmt:
		w.readsStale(st.Cond, dead)
	case *parse.NextWhenStmt:
		w.readsStale(st.Cond, dead)
	}
	if declares {
		// collect includes later declarations, so an earlier list change
		// can mark a position that has yet to be initialized. Its new
		// initializer binds against the current list.
		for sym := range dead {
			if sym.Decl == s {
				dead = loanCopy(dead)
				delete(dead, sym)
				break
			}
		}
	}
	return w.killPositions(dead, w.kills(s))
}
