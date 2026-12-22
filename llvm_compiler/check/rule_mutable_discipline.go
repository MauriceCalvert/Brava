package check

import "bravac/parse"

// ruleMutableDiscipline enforces the §0.3.1 mutable linear discipline
// (finding #198 Half 2): R-00-MUTABLE-4 (no escape via return / channel),
// R-00-MUTABLE-21 (a borrow by a retaining parameter), R-00-MUTABLE-10
// (no alias / use-after-move), R-00-MUTABLE-11 (the same mutable variable
// not as two mutable arguments at one call). All violations are
// E_MUTABLE_ESCAPE.
//
// Intra-procedural, statement-ordered. Each `mutable` local is Live until
// it is *moved* — `regular = the_mutable` is a zero-cost ownership
// transfer (R-00-MUTABLE-6) that leaves it Dead; any later reference to a
// Dead mutable is the R-00-MUTABLE-10 alias/use-after-move violation. The
// sanctioned forms — passing to a `mutable` parameter (a linear loan,
// R-00-MUTABLE-5), and the in-place collection operations (count / append
// / put / add / remove …, which are stdlib/universe callees) — keep the
// mutable Live and are not escapes.
func (c *checker) ruleMutableDiscipline(fd *parse.FunctionDecl) {
	if fd == nil || fd.Body == nil || c.isStdlib || c.inRuntimeUnit() {
		// Core and the runtime skip these rules; their `mutable`
		// parameters therefore carry no noalias (MutableLoanRulesChecked,
		// finding #2094)
		return
	}
	saved := c.borrowFn
	c.borrowFn = fd
	c.mutWalkBlock(fd.Body, map[*Symbol]bool{})
	c.borrowFn = saved
	c.checkBorrowCallSites(fd)
}

// mutableLocalOf returns the mutable-local Symbol an expression names, or
// (nil,false). Only a `mutable` local variable of COLLECTION type
// (List / Set / Map) qualifies: the §0.3.1 linear discipline governs the
// ownership/aliasing of heap collections. Mutable scalars (range / delta /
// Boolean accumulators, loop counters) are value types — freely copied, no
// escape/alias concern — and are not tracked. Mutable parameters are the
// callee's own loan and are not tracked here.
func (c *checker) mutableLocalOf(e parse.Expr) (*Symbol, bool) {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil || !sym.Mutable || sym.Kind != SymVariable {
		return nil, false
	}
	if _, isMut := sym.Decl.(*parse.MutableVarDecl); !isMut {
		return nil, false
	}
	if sym.Type == nil {
		return nil, false
	}
	switch sym.Type.Kind {
	case TkSequence, TkSet, TkCollection:
		return sym, true
	}
	return nil, false
}

// mutableBindingOf returns the `mutable` binding an expression names — a
// `mutable` local variable or a `mutable` parameter, of any type — or
// (nil,false). Unlike mutableLocalOf it is not restricted to collection
// locals: it answers "is this a `mutable` binding eligible to fill a
// `mutable` loan argument" for the R-00-MUTABLE-15 symmetry check, where
// a `mutable` parameter forwarded onward is as valid a loan source as a
// `mutable` local. A temporary or any non-identifier expression is not a
// binding.
func (c *checker) mutableBindingOf(e parse.Expr) (*Symbol, bool) {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil || !sym.Mutable {
		return nil, false
	}
	if sym.Kind == SymVariable || sym.Kind == SymParameter {
		return sym, true
	}
	return nil, false
}

func (c *checker) mutWalkBlock(b *parse.Block, moved map[*Symbol]bool) {
	if b == nil {
		return
	}
	for _, s := range b.Stmts {
		c.mutWalkStmt(s, moved)
	}
}

// mutWalkBranch walks a block that runs on some paths only. A move in it
// makes the binding dead after the branch only when the branch can fall
// through: a branch that ends in `return` or `panic` has no later use
// (R-00-MUTABLE-6: "any later use" is later in execution).
func (c *checker) mutWalkBranch(b *parse.Block, moved map[*Symbol]bool) {
	if b == nil {
		return
	}
	inner := make(map[*Symbol]bool, len(moved))
	for k, v := range moved {
		inner[k] = v
	}
	c.mutWalkBlock(b, inner)
	if blockTerminates(b) {
		return
	}
	for k, v := range inner {
		if v {
			moved[k] = true
		}
	}
}

func (c *checker) mutWalkStmt(s parse.Stmt, moved map[*Symbol]bool) {
	switch st := s.(type) {
	case *parse.NameBindStmt:
		// A move: `regular = the_mutable`. Legal (R-00-MUTABLE-6); the
		// source becomes Dead. Detect before treating the RHS as a use.
		if src, ok := c.mutMovedSource(st); ok {
			c.mutCheckLiveUse(src, st.Span, moved) // dead → use-after-move
			moved[src] = true
			return
		}
		if from := c.selfTemplateFrom(st); from != nil {
			// `x = C(from x, …)`: the template is the binding's own old
			// value, replaced by the result, not kept by another holder
			saved := c.mutRebindFrom
			c.mutRebindFrom = from
			c.mutWalkExpr(st.RHS, moved)
			c.mutRebindFrom = saved
			return
		}
		if args := c.selfRebindArgs(st); args != nil {
			// `x = f(…, x, …)`: the old value is handed to f and replaced
			// by its result (R-00-MUTABLE-18 rule 2, finding #2285)
			saved := c.mutRebindArgs
			c.mutRebindArgs = args
			c.mutWalkExpr(st.RHS, moved)
			c.mutRebindArgs = saved
			return
		}
		c.mutWalkExpr(st.RHS, moved)
	case *parse.TypedVarDecl:
		if st.Init != nil {
			if src, ok := c.mutableLocalOf(st.Init); ok {
				c.mutCheckLiveUse(src, parse.NodeSpan(st), moved)
				moved[src] = true
				return
			}
			c.mutWalkExpr(st.Init, moved)
		}
	case *parse.MutableVarDecl:
		if st.Init != nil {
			c.mutWalkExpr(st.Init, moved)
		}
	case *parse.CompoundAssignStmt:
		c.mutWalkExpr(st.RHS, moved)
	case *parse.ExprStmt:
		c.mutWalkExpr(st.Expr, moved)
	case *parse.DestructureStmt:
		c.mutWalkExpr(st.RHS, moved)
	case *parse.YieldStmt:
		c.mutWalkExpr(st.Value, moved)
	case *parse.ReturnStmt:
		c.mutWalkReturn(st, moved)
	case *parse.IfStmt:
		c.mutWalkExpr(st.Cond, moved)
		c.mutWalkBranch(st.Then, moved)
		for _, ei := range st.Elsifs {
			c.mutWalkExpr(ei.Cond, moved)
			c.mutWalkBranch(ei.Body, moved)
		}
		c.mutWalkBranch(st.Else, moved)
	case *parse.WhileStmt:
		c.mutWalkExpr(st.Cond, moved)
		c.mutWalkBranch(st.Body, moved)
	case *parse.ForStmt:
		c.mutWalkExpr(st.Iter, moved)
		c.mutWalkBranch(st.Body, moved)
	case *parse.LoopStmt:
		c.mutWalkBranch(st.Body, moved)
	case *parse.CaseStmt:
		c.mutWalkExpr(st.Subject, moved)
		for _, w := range st.Whens {
			c.mutWalkBranch(w.Body, moved)
		}
	case *parse.TryStmt:
		c.mutWalkBlock(st.Body, moved)
		c.mutWalkBlock(st.Handler, moved)
	case *parse.WithStmt:
		for _, bnd := range st.Bindings {
			c.mutWalkExpr(bnd.Init, moved)
		}
		c.mutWalkBlock(st.Body, moved)
		c.mutWalkBlock(st.FailBody(), moved)
		c.mutWalkBlock(st.Handler, moved)
	case *parse.AssertStmt:
		c.mutWalkExpr(st.Cond, moved)
		c.mutWalkExpr(st.Message, moved)
	case *parse.PanicStmt:
		c.mutWalkExpr(st.Value, moved)
	case *parse.ExitWhenStmt:
		c.mutWalkExpr(st.Cond, moved)
	case *parse.NextWhenStmt:
		c.mutWalkExpr(st.Cond, moved)
	}
}

// mutCheckLiveUse reports R-00-MUTABLE-10 when a mutable already moved
// (Dead) is referenced again.
func (c *checker) mutCheckLiveUse(sym *Symbol, span parse.Span, moved map[*Symbol]bool) {
	if moved[sym] {
		c.errorf(span, "E_MUTABLE_ESCAPE",
			"`mutable` variable %q is used after it was moved (§0.3.1 "+
				"R-00-MUTABLE-6); a moved mutable is dead and cannot be aliased",
			sym.Name)
	}
}

// mutWalkReturn handles `return`: a `mutable` local returned hands it over,
// a move (R-00-MUTABLE-7, rule 6); a value returned twice, or one moved
// before, is a use after the move.
func (c *checker) mutWalkReturn(st *parse.ReturnStmt, moved map[*Symbol]bool) {
	for _, v := range st.Values {
		if src, ok := c.mutableLocalOf(v); ok {
			c.mutCheckLiveUse(src, parse.NodeSpan(v), moved)
			moved[src] = true
			continue
		}
		c.mutWalkExpr(v, moved)
	}
}

// mutWalkExpr walks an expression, applying the call-site rules
// (MUTABLE-5 / MUTABLE-21) and the dead-use rule (MUTABLE-6).
func (c *checker) mutWalkExpr(e parse.Expr, moved map[*Symbol]bool) {
	if e == nil {
		return
	}
	if call, ok := e.(*parse.CallExpr); ok {
		c.mutCheckCallAndStores(call, moved)
		return
	}
	if sym, ok := c.mutableLocalOf(e); ok {
		c.mutCheckLiveUse(sym, parse.NodeSpan(e), moved)
		return
	}
	switch x := e.(type) {
	case *parse.BinaryExpr:
		c.mutWalkExpr(x.Left, moved)
		c.mutWalkExpr(x.Right, moved)
	case *parse.UnaryExpr:
		c.mutWalkExpr(x.X, moved)
	case *parse.ConcatExpr:
		c.mutWalkExpr(x.Left, moved)
		c.mutWalkExpr(x.Right, moved)
	case *parse.MemberExpr:
		c.mutWalkExpr(x.Object, moved)
	case *parse.IndexExpr:
		c.mutWalkExpr(x.Array, moved)
		c.mutWalkExpr(x.Index, moved)
	case *parse.SafeNavExpr:
		c.mutWalkExpr(x.Object, moved)
	case *parse.ExistenceExpr:
		c.mutWalkExpr(x.X, moved)
	case *parse.AttrExpr:
		c.mutWalkExpr(x.X, moved)
	case *parse.RangeExpr:
		c.mutWalkExpr(x.Low, moved)
		c.mutWalkExpr(x.High, moved)
	}
}

// mutCheckCall applies the call-site mutable rules and recurses into
// non-mutable-ident argument expressions.
//
// For USER callees it enforces the §0.3.1 R-00-MUTABLE-15 three-place
// loan symmetry: a `mutable` argument requires a `mutable` parameter and
// vice versa, and a `mutable` argument must itself be a `mutable` binding
// (local or parameter), not a temporary. Stdlib mutating-receiver
// collection ops (`append(mutable s, e)`, …) are grandfathered (userFn
// is false for them) until the 241-4 collapse removes them; their bare
// call sites keep working. The pre-existing loan discipline
// (MUTABLE-6 / -21, E_MUTABLE_ESCAPE) is retained for the
// non-`mutable`-keyword arguments.
func (c *checker) mutCheckCall(call *parse.CallExpr, moved map[*Symbol]bool) {
	// Resolve the callee's parameter list (mutability per position) and
	// whether the callee is a user-package function (only those carry the
	// loan and trigger MUTABLE-21 — stdlib/universe collection ops like
	// count/append/put are the sanctioned in-place operations, exempt by
	// §0.3 MUTABLE-2/3).
	params, userFn := c.calleeParams(call)

	// `next(mutable it)` on a compiler-provided iterator (§6.4.1,
	// R-06-ITER-1) advances `it` in place: the loan needs a `mutable`
	// binding to write the advanced iterator back to (R-00-MUTABLE-15).
	if _, ok := c.cr.IteratorNext[call]; ok && len(call.Args) == 1 {
		if _, ok := c.mutableBindingOf(call.Args[0].Value); !ok {
			c.errorf(call.Span, "E_MUTABLE_LOAN_MISMATCH",
				"next(mutable it) advances the iterator in place, so it must be "+
					"a `mutable` local or `mutable` parameter (§0.3.1 "+
					"R-00-MUTABLE-15, §6.4.1)")
		}
	}

	// `enqueue(q, e)` takes the queue by value and returns the new queue
	// (R-17-PQ-1); only `dequeue` is a loan. A `mutable` queue argument
	// is a loan to a plain parameter (R-00-MUTABLE-15, finding #717).
	if id, ok := call.Func.(*parse.IdentExpr); ok && id.Name.Name == "enqueue" &&
		len(call.Args) >= 1 && call.Args[0].Mutable &&
		c.isPriorityQueueType(c.cr.TypeOf[call.Args[0].Value]) {
		c.errorf(call.Span, "E_MUTABLE_LOAN_MISMATCH",
			"`mutable` argument passed to the non-mutable queue parameter of "+
				"enqueue, which returns the new queue (§17.1.4 R-17-PQ-1, "+
				"§0.3.1 R-00-MUTABLE-15); write `q = enqueue(q, e)`")
	}

	if method := c.cr.MethodOverload[call]; method != nil {
		if decl, ok := method.Decl.(*parse.FunctionDecl); ok && len(decl.Params) > 0 && !decl.Params[0].Mutable {
			receiver := call.Func.(*parse.MemberExpr).Object
			if sym, ok := c.mutableBindingOf(receiver); ok && sym.Type != nil && mutableOwnerKind(sym.Type.Kind) {
				c.mutCheckBorrow(call, receiver, sym)
			}
		}
	}

	// First mutable arg per parameter (for MUTABLE-11 same-var detection).
	mutArgAt := map[int]*Symbol{}
	for i, a := range call.Args {
		c.mutWalkExpr(a.Value, moved) // dead-use + nested calls
		paramMutable := i < len(params) && params[i]

		if userFn {
			// R-00-MUTABLE-15 loan symmetry. The three sites — the
			// caller's `mutable` local, the `mutable` at the call site,
			// and the `mutable` parameter — must agree, both directions.
			if a.Mutable && !paramMutable {
				c.errorf(call.Span, "E_MUTABLE_LOAN_MISMATCH",
					"`mutable` argument passed to the non-mutable parameter "+
						"of %s (§0.3.1 R-00-MUTABLE-15); drop `mutable`, or "+
						"declare the parameter `mutable` for an in/out loan",
					calleeName(call.Func))
				continue
			}
			if paramMutable && !a.Mutable {
				c.errorf(call.Span, "E_MUTABLE_LOAN_MISMATCH",
					"a `mutable` parameter of %s must be passed a `mutable` "+
						"argument; mark the call site `mutable` (§0.3.1 "+
						"R-00-MUTABLE-15)",
					calleeName(call.Func))
				continue
			}
			if a.Mutable && paramMutable {
				if sym, ok := c.mutableBindingOf(a.Value); ok {
					mutArgAt[i] = sym
				} else {
					c.errorf(call.Span, "E_MUTABLE_LOAN_MISMATCH",
						"a `mutable` argument must be a `mutable` local or "+
							"`mutable` parameter, not a temporary or expression "+
							"(§0.3.1 R-00-MUTABLE-15)")
				}
				continue
			}
			// Neither side `mutable`: fall through to the MUTABLE-7
			// escape check (a bare mutable collection local passed to a
			// non-mutable parameter is still an escape).
		}

		sym, ok := c.mutableLocalOf(a.Value)
		if !ok {
			// A `mutable` collection parameter forwarded to an ordinary
			// parameter is a read-only borrow too (R-00-MUTABLE-21).
			if b, isBinding := c.mutableBindingOf(a.Value); isBinding && !a.Mutable && !paramMutable &&
				b.Type != nil && mutableOwnerKind(b.Type.Kind) {
				c.mutCheckBorrow(call, a.Value, b)
			}
			continue
		}
		if paramMutable {
			mutArgAt[i] = sym
		} else {
			// A function of any unit: its retention is its unit's
			// record (R-00-MUTABLE-22, finding #901).
			c.mutCheckBorrow(call, a.Value, sym)
		}
	}
	// R-00-MUTABLE-23: a binding lent for the call appears in no other
	// argument position, as itself or as a reference-holding part of it,
	// whatever unit the callee lies in (finding #2094: it was checked only
	// for a callee of this unit)
	{
		for i, a := range call.Args {
			if !a.Mutable {
				continue
			}
			sym := mutArgAt[i]
			if sym == nil {
				continue
			}
			for j, o := range call.Args {
				if j == i || (o.Mutable && mutArgAt[j] == sym) {
					continue // two loans: MUTABLE-11 below
				}
				if c.mutPartOf(o.Value, sym) {
					c.errorf(call.Span, "E_MUTABLE_ESCAPE",
						"%q is lent with `mutable` to %s and also appears in another argument; "+
							"the callee would read the updated value through the borrow instead "+
							"of the value at the call (§0.3.1 R-00-MUTABLE-23)",
						sym.Name, calleeName(call.Func))
					return
				}
			}
		}
	}
	// MUTABLE-11: the same mutable variable in two mutable-parameter slots.
	seen := map[*Symbol]bool{}
	for _, sym := range mutArgAt {
		if seen[sym] {
			c.errorf(call.Span, "E_MUTABLE_ESCAPE",
				"the same `mutable` variable %q is passed as two mutable "+
					"arguments to %s (§0.3.1 R-00-MUTABLE-11); this would "+
					"alias it inside the callee",
				sym.Name, calleeName(call.Func))
			break
		}
		seen[sym] = true
	}
}

// mutCheckBorrow enforces R-00-MUTABLE-21 (finding #429): passing a
// `mutable` binding to an ordinary parameter is a read-only borrow, legal
// unless the callee retains the argument (parameterRetains). This
// replaces the retired blanket clause of R-00-MUTABLE-7 (ruling R21).
func (c *checker) mutCheckBorrow(call *parse.CallExpr, value parse.Expr, sym *Symbol) {
	if value != nil && value == c.mutRebindFrom && call.CtorTemplate {
		return // the rebinding's own template (selfTemplateFrom)
	}
	if value != nil && c.mutRebindArgs[value] && call.Args != nil && c.rebindCallArg(call, value) {
		return // the rebinding's own old value (selfRebindArgs)
	}
	if !c.callRetainsArg(call, value) {
		return
	}
	c.errorf(call.Span, "E_MUTABLE_ESCAPE",
		"`mutable` variable %q is passed to a parameter of %s that retains its argument "+
			"(returns or stores it, or a part of it); a mutable binding may only be "+
			"borrowed read-only (§0.3.1 R-00-MUTABLE-21)",
		sym.Name, calleeName(call.Func))
}

// callRetainsArg looks up the retained formal parameter actually bound to value.
func (c *checker) callRetainsArg(call *parse.CallExpr, value parse.Expr) bool {
	if c.isFunctionValueCall(call) {
		// A call through a function parameter of the function being
		// checked takes the passed function's record at each call site
		// of that function (R-00-MUTABLE-22, finding #2286): the borrow
		// is one of its BorrowDependencies, checked there
		// (checkBorrowCallSites). Through any other function value every
		// parameter retains.
		return !c.deferredCallbackBorrow(call, value)
	}
	fd := c.retentionCallee(call)
	if fd == nil {
		return false
	}
	for i := range fd.Params {
		if c.argForParam(call, fd, i) == value {
			return c.callParameterRetention(nil, call, fd, i).possible()
		}
	}
	return false
}

// calleeParams returns the callee's per-position parameter mutability and
// whether the callee is a user-package function (its Decl is a key in this
// package's Symbols — imported stdlib / universe callees are not). When the
// callee cannot be resolved to a FunctionDecl, returns (nil, false) so no
// borrow rule fires (conservative — the sanctioned collection ops land here).
//
// The mask is the one of the overload the type checker picked
// (cr.Overload), not of the name's first declaration: two overloads may
// differ in which parameter is `mutable`. A method-style call `v.f(args)`
// of a user function uses cr.MethodOverload (#499); its receiver is
// parameter 1, so the mask covers call.Args = parameters 2...
func (c *checker) calleeParams(call *parse.CallExpr) (mut []bool, userFn bool) {
	// A call through a function value — a function-typed parameter,
	// local, constant or field, or a value an index or call yields. A
	// function type declares no `mutable` parameter (§11.7.1), so every
	// position is plain: a `mutable` argument is a mismatch, a bare one is
	// a read-only borrow (R-00-MUTABLE-21). Its symbol must not be read as
	// a function declaration: a parameter's Decl is the enclosing
	// function, whose own `mutable` mask would be matched against the
	// call's arguments (finding #2268).
	if c.isFunctionValueCall(call) {
		return make([]bool, len(call.Args)), true
	}
	// Bare-identifier callees — the user functions a borrow violation
	// targets (`size_of(...)`, `transfer(...)`) — and method-style calls of
	// user functions are resolved here. Other qualified / member calls
	// (typically stdlib) return exempt.
	var sym *Symbol
	skip := 0
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Overload[call]
		if sym == nil {
			sym = c.cr.Refs[fn]
		}
	default:
		sym = c.cr.MethodOverload[call]
		skip = 1
	}
	if sym == nil {
		return nil, false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || len(fd.Params) < skip {
		return nil, false
	}
	mut = make([]bool, len(fd.Params)-skip)
	for i := range mut {
		mut[i] = fd.Params[i+skip].Mutable
	}
	_, userFn = c.cr.Symbols[fd]
	return mut, userFn
}

func calleeName(fn parse.Expr) string {
	switch f := fn.(type) {
	case *parse.IdentExpr:
		return f.Name.Name
	case *parse.MemberExpr:
		return f.Member.Name
	}
	return "the callee"
}

// mutPartOf reports whether e lends the entire binding again or borrows a
// reference-holding projection from it (R-00-MUTABLE-23).
func (c *checker) mutPartOf(e parse.Expr, sym *Symbol) bool {
	if c.rootSymbol(e) != sym {
		return false
	}
	if _, whole := e.(*parse.IdentExpr); whole {
		return true
	}
	return mutablePartHoldsReference(c.cr.TypeOf[e], map[*TypeInfo]bool{})
}

// Groups are copied as values, but their copied fields can contain
// references to storage held by the active loan.
func mutablePartHoldsReference(ti *TypeInfo, seen map[*TypeInfo]bool) bool {
	if ti == nil || seen[ti] {
		return false
	}
	if mutableOwnerKind(ti.Kind) || ti.Kind == TkTypeParam {
		return true
	}
	seen[ti] = true
	switch ti.Kind {
	case TkGroup:
		for _, field := range ti.Fields {
			if mutablePartHoldsReference(field.Type, seen) {
				return true
			}
		}
	case TkRef:
		return mutablePartHoldsReference(ti.Elem, seen)
	case TkUnion:
		for _, variant := range ti.Cases {
			if mutablePartHoldsReference(variant.Type, seen) {
				return true
			}
			for _, field := range variant.Fields {
				if mutablePartHoldsReference(field.Type, seen) {
					return true
				}
			}
		}
	}
	return false
}

// selfTemplateFrom is the `from` argument of st when st rebinds a binding
// to a template construction from itself, `x = C(from x, …)` (§7.4.2), nil
// otherwise. Rebinding a binding to a value built from itself adds no
// holder: the old value is replaced, so the template constructor keeping
// a part of it is not an escape of the binding (finding #2267, #2280 item
// 4); the binding is updated in place (R-00-MUTABLE-18, finding #2256).
func (c *checker) selfTemplateFrom(st *parse.NameBindStmt) parse.Expr {
	call, ok := st.RHS.(*parse.CallExpr)
	if !ok || !call.CtorTemplate || len(call.Args) == 0 {
		return nil
	}
	lhs, ok := st.LHS.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	from, ok := call.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	ls, fs := c.cr.Refs[lhs], c.cr.Refs[from]
	if ls == nil || ls != fs {
		return nil
	}
	return from
}
