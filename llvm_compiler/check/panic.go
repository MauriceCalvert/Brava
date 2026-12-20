package check

import "bravac/parse"

// computePanic runs a call-graph fixed-point panic inference. For each
// function, PanicOf records the set of panic *types* the function (or
// anything it transitively calls) can raise. A function that is not
// known to panic is recorded with a nil entry.
//
// The algorithm:
//  1. Collect every FunctionDecl in the file along with its direct
//     panic types (the static type of every syntactic `panic <expr>`
//     statement in its body, try bodies excluded) and the set of
//     functions it directly calls.
//  2. Initialise each function's panic set from its direct types.
//  3. Propagate: repeat until no set changes. A function's panic set
//     gains every panic type of every function it calls.
//
// Panics inside a `try` block are considered caught and do not
// contribute to the enclosing function's panic set (the call /
// panic-type collectors skip try bodies).
//
// The result is conservative with respect to unknown call targets:
// a call to an unresolved name contributes nothing. A string-form
// panic (`panic "msg"`) contributes the BadType sentinel — it has no
// named variant, so a `try` over it requires `when others` (§15.3
// R-15-TRY-4), but the function is still flagged as panicking for the
// purity / floor-sink consumers that only test len(PanicOf) > 0.
//
// Cross-function inference (finding #271): because the per-function
// set is transitive, panicTypesInBlock can union a callee's panic
// types into a `try` block's inferred union by looking the callee up
// in PanicOf — honouring R-15-TRY-3 ("the type of `e` is inferred
// from the call graph") for the call-graph half, not just inline
// `panic` statements. computePanic therefore runs before the rule
// pass (see CheckWithOptions) so the union is populated when
// ruleCaseStmt checks try-block exhaustiveness.
func computePanic(c *checker, f *parse.File, cr *CheckResult) {
	// Gather all functions and their direct facts.
	type fact struct {
		fd     *parse.FunctionDecl
		direct []*TypeInfo
		calls  []*parse.CallExpr
		// releases: the user `release` methods the function's `with`
		// statements call at their end (R-15-WITH-13).
		releases []*parse.FunctionDecl
	}
	var funcs []fact
	byName := make(map[string]*fact)
	for _, fd := range fileFunctions(f) {
		funcs = append(funcs, fact{
			fd:       fd,
			direct:   c.directPanicTypes(fd.Body),
			calls:    c.collectCallSites(fd.Body),
			releases: append(c.withReleasesInBlock(fd.Body), c.blockIterAdvanceDecls(fd.Body)...),
		})
	}
	c.panicFns = c.panicFns[:0]
	for i := range funcs {
		c.panicFns = append(c.panicFns, funcs[i].fd)
	}
	for i := range funcs {
		// First declaration of a name wins as the target of a call the
		// resolver left unbound; this mirrors the prior inference, which
		// keyed every call by name.
		if _, seen := byName[funcs[i].fd.Name.Name]; !seen {
			byName[funcs[i].fd.Name.Name] = &funcs[i]
		}
	}

	// Per-function accumulating panic-type set, seeded from direct facts:
	// the function's own set, without its parametric edges (effects.go).
	sets := make(map[*parse.FunctionDecl]*panicSet, len(funcs))
	deps := make(map[*parse.FunctionDecl]map[int]bool, len(funcs))
	for i := range funcs {
		fd := funcs[i].fd
		ps := newPanicSet()
		for _, ti := range funcs[i].direct {
			ps.add(cr, ti)
		}
		// A bodyless `is separate` slot states its payloads in its
		// `panics` clause (R-11-SEPARATE-3, R-15-TRY-8).
		for _, ti := range c.slotPayloadTypes(fd) {
			ps.add(cr, ti)
		}
		deps[fd] = map[int]bool{}
		// R-15-TRY-8, R-11-FNTYPE-3: a call through a function-typed
		// parameter of fd is parametric (deps); a call through any other
		// function value contributes the panic set its type declares,
		// `panics any` as the open member (this replaced finding #503's
		// every-function stand-in).
		for _, it := range c.blockAdvancedIterTypes(fd.Body) {
			// advancing an iterable whose type states `panics …`
			// (R-06-ITER-EFFECT-1)
			ps.merge(declaredPanicSet(cr, it))
		}
		for _, call := range funcs[i].calls {
			if op := c.taskOp(call); op == "join" || op == "join_all" {
				// `join` re-raises the joined task's panic (R-13-JOIN-1).
				ps.add(cr, BadType)
			}
			if j := c.ownParamCalled(fd, call); j >= 0 {
				deps[fd][j] = true
			} else if vt := c.valueCallType(call); vt != nil {
				ps.merge(declaredPanicSet(cr, vt))
			}
		}
		sets[fd] = ps
	}
	c.panicOwn, c.panicDeps = sets, deps

	// Fixed-point propagation. The set merge is monotone, so the loop
	// converges; the bound only guards pathological inputs (the call
	// graph is small in practice).
	for iter := 0; iter < 64; iter++ {
		changed := false
		for i := range funcs {
			fd := funcs[i].fd
			caller := sets[fd]
			for _, call := range funcs[i].calls {
				g := c.siteCallee(call)
				if g == nil && !c.isFunctionValueCall(call) {
					if id, ok := call.Func.(*parse.IdentExpr); ok {
						if other, ok := byName[id.Name.Name]; ok {
							g = other.fd
						}
					}
				}
				if g == nil || sets[g] == nil {
					continue
				}
				if caller.merge(sets[g]) {
					changed = true
				}
				for j := range deps[g] {
					arg := c.argForParam(call, g, j)
					if k := c.argOwnParamOrNeg(fd, arg); k >= 0 {
						if !deps[fd][k] {
							deps[fd][k], changed = true, true
						}
						continue
					}
					if caller.merge(c.argPanicSet(arg, g, j)) {
						changed = true
					}
				}
			}
			for _, rel := range funcs[i].releases {
				if caller.merge(c.valuePanicSet(rel)) {
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}

	// The resource-class half of the try union (finding #487) is kept
	// apart from PanicOf, whose non-emptiness the purity / floor-sink /
	// interface consumers read as "raises a payload".
	c.computeResourcePanics(f)

	// Write results into CheckResult: each function as a value, its
	// parametric edges bounded by its parameter types.
	for fd := range sets {
		cr.PanicOf[fd] = c.valuePanicSet(fd).types
	}
}

// declaredPanicSet returns the payload set a function type declares
// (R-11-FNTYPE-1): its listed payload types, and for `panics any` the
// BadType sentinel, which makes a try union open (only `when others`
// covers it, R-15-TRY-8). Resource groups are the resource half's.
func declaredPanicSet(cr *CheckResult, ti *TypeInfo) *panicSet {
	ps := newPanicSet()
	if ti == nil {
		return ps
	}
	for _, t := range ti.FnPanicTypes {
		ps.add(cr, t)
	}
	if ti.FnPanicsAny {
		ps.add(cr, BadType)
	}
	return ps
}

// valuePanicSet returns fd's panic set as a value: its own set plus, for
// each parameter it calls, the set that parameter's type declares.
func (c *checker) valuePanicSet(fd *parse.FunctionDecl) *panicSet {
	ps := newPanicSet()
	ps.merge(c.panicOwn[fd])
	for j := range c.panicDeps[fd] {
		pt := c.paramFuncType(fd, j)
		if pt == nil {
			pt = &TypeInfo{Kind: TkFunc, FnPanicsAny: true}
		}
		ps.merge(declaredPanicSet(c.cr, pt))
	}
	return ps
}

// argPanicSet returns the panic set an argument bound to the called
// parameter j of g contributes at a call site (R-00-PURITY-5 item 1): a
// named function's set as a value, any other value's declared set, and
// for a missing argument the set the parameter's type declares.
func (c *checker) argPanicSet(arg parse.Expr, g *parse.FunctionDecl, j int) *panicSet {
	if arg != nil {
		if sym := c.namedFunction(arg); sym != nil {
			h, ok := sym.Decl.(*parse.FunctionDecl)
			if !ok {
				return nil
			}
			if c.panicOwn[h] != nil {
				return c.valuePanicSet(h)
			}
			ps := newPanicSet()
			for _, ti := range c.cr.PanicOf[h] {
				ps.add(c.cr, ti)
			}
			return ps
		}
		if ti := c.cr.TypeOf[arg]; ti != nil && ti.Kind == TkFunc {
			return declaredPanicSet(c.cr, ti)
		}
		return nil
	}
	if pt := c.paramFuncType(g, j); pt != nil {
		return declaredPanicSet(c.cr, pt)
	}
	return nil
}

// argOwnParamOrNeg is argOwnParam tolerating a nil argument.
func (c *checker) argOwnParamOrNeg(fd *parse.FunctionDecl, arg parse.Expr) int {
	if arg == nil || fd == nil {
		return -1
	}
	return c.argOwnParam(fd, arg)
}

// sitePanicTypes returns the panic types a call to g contributes at this
// call site in the function being checked (R-15-TRY-8): g's own set, and
// for each parameter g calls, the set of the argument passed there — a
// parameter of the enclosing function by its declared type.
func (c *checker) sitePanicTypes(call *parse.CallExpr, g *parse.FunctionDecl) []*TypeInfo {
	own, ok := c.panicOwn[g]
	if !ok {
		return c.cr.PanicOf[g]
	}
	ps := newPanicSet()
	ps.merge(own)
	for j := range c.panicDeps[g] {
		arg := c.argForParam(call, g, j)
		if k := c.argOwnParamOrNeg(c.currentFn, arg); k >= 0 {
			pt := c.paramFuncType(c.currentFn, k)
			if pt == nil {
				pt = &TypeInfo{Kind: TkFunc, FnPanicsAny: true}
			}
			ps.merge(declaredPanicSet(c.cr, pt))
			continue
		}
		ps.merge(c.argPanicSet(arg, g, j))
	}
	return ps.types
}

// panicSet is an insertion-ordered, dedup-by-display-name collection of
// panic types. `keys` runs parallel to `types`; storing the dedup key
// alongside the type lets merge() union two sets without re-consulting
// the CheckResult. Ordering is stable so the inferred union (and any
// diagnostic derived from it) is deterministic across runs.
type panicSet struct {
	seen  map[string]bool
	keys  []string
	types []*TypeInfo
}

func newPanicSet() *panicSet {
	return &panicSet{seen: map[string]bool{}}
}

// add inserts ti under its display-name key unless an equivalently-keyed
// type is already present. The BadType sentinel (string-form / unknown
// panic) is keyed under a reserved label so it is recorded at most once
// and never collides with a real named type.
func (p *panicSet) add(cr *CheckResult, ti *TypeInfo) {
	if ti == nil {
		return
	}
	key := "<bad>"
	if ti.Kind != TkBad {
		key = DisplayName(cr, ti)
		if key == "" || key == "<bad>" {
			return
		}
	}
	p.put(key, ti)
}

// put records (key, ti) if key is new.
func (p *panicSet) put(key string, ti *TypeInfo) {
	if p.seen[key] {
		return
	}
	p.seen[key] = true
	p.keys = append(p.keys, key)
	p.types = append(p.types, ti)
}

// merge folds every entry of src into p, reporting whether p grew.
func (p *panicSet) merge(src *panicSet) bool {
	if src == nil {
		return false
	}
	grew := false
	for i, key := range src.keys {
		if !p.seen[key] {
			p.put(key, src.types[i])
			grew = true
		}
	}
	return grew
}

// directPanicTypes returns the static types of every direct `panic`
// statement reachable from a function body, try bodies excluded (those
// panics are caught locally). A string-form panic contributes the
// BadType sentinel. This is the per-function "direct" half of the
// fixed-point; the transitive half is folded in by computePanic.
func (c *checker) directPanicTypes(b *parse.Block) []*TypeInfo {
	if b == nil {
		return nil
	}
	var out []*TypeInfo
	var binders []string
	var walk func(stmt parse.Stmt)
	walkBlock := func(b *parse.Block) {
		if b == nil {
			return
		}
		for _, s := range b.Stmts {
			walk(s)
		}
	}
	walk = func(stmt parse.Stmt) {
		if reraiseOfAny(stmt, binders) {
			// re-raises what the try body raised: counted at the try
			return
		}
		switch st := stmt.(type) {
		case *parse.PanicStmt:
			if ti := c.panicValueType(st.Value); ti != nil {
				out = append(out, ti)
			} else {
				out = append(out, BadType)
			}
		case *parse.IfStmt:
			walkBlock(st.Then)
			for _, ei := range st.Elsifs {
				walkBlock(ei.Body)
			}
			walkBlock(st.Else)
		case *parse.WhileStmt:
			walkBlock(st.Body)
		case *parse.LoopStmt:
			walkBlock(st.Body)
		case *parse.ForStmt:
			walkBlock(st.Body)
		case *parse.CaseStmt:
			for _, w := range st.Whens {
				walkBlock(w.Body)
			}
		case *parse.TryStmt:
			// Body's panics are caught by this inner try frame; only the
			// handler can re-raise into our caller, all of them when it
			// re-raises its binder (R-15-TRY-10).
			if ReraisesBinder(st) {
				walkBlock(st.Body)
			}
			binders = append(binders, st.PanicVar.Name)
			walkBlock(st.Handler)
			binders = binders[:len(binders)-1]
		case *parse.WithStmt:
			walkBlock(st.Body)
			walkBlock(st.FailBody())
			walkBlock(st.Handler)
		}
	}
	walkBlock(b)
	return out
}

// ProviderPanicNames returns the panic types a provider function may
// raise, by display name (R-12-IMPL-7): the inferred set recorded in
// cr.PanicOf when the function was part of the inference, plus every
// direct `panic` its body reaches outside a `try` (a provider gateway's
// bodies are not walked by computePanic). A string-form panic is
// reported as "String" — it names no catchable panic type.
func ProviderPanicNames(cr *CheckResult, fd *parse.FunctionDecl) []string {
	seen := map[string]bool{}
	var out []string
	add := func(n string) {
		if n != "" && !seen[n] {
			seen[n] = true
			out = append(out, n)
		}
	}
	if cr != nil {
		for _, ti := range cr.PanicOf[fd] {
			if ti == nil || ti.Kind == TkBad {
				add("String")
				continue
			}
			add(DisplayName(cr, ti))
		}
	}
	if fd == nil || fd.Body == nil {
		return out
	}
	var binders []string
	var walk func(stmt parse.Stmt)
	walkBlock := func(b *parse.Block) {
		if b == nil {
			return
		}
		for _, s := range b.Stmts {
			walk(s)
		}
	}
	walk = func(stmt parse.Stmt) {
		if reraiseOfAny(stmt, binders) {
			// re-raises what the try body raised: walked at the try
			return
		}
		switch st := stmt.(type) {
		case *parse.PanicStmt:
			switch v := st.Value.(type) {
			case *parse.CallExpr:
				switch f := v.Func.(type) {
				case *parse.IdentExpr:
					add(f.Name.Name)
				case *parse.MemberExpr:
					add(f.Member.Name)
				default:
					add("String")
				}
			case *parse.IdentExpr:
				add(v.Name.Name)
			default:
				add("String")
			}
		case *parse.IfStmt:
			walkBlock(st.Then)
			for _, ei := range st.Elsifs {
				walkBlock(ei.Body)
			}
			walkBlock(st.Else)
		case *parse.WhileStmt:
			walkBlock(st.Body)
		case *parse.LoopStmt:
			walkBlock(st.Body)
		case *parse.ForStmt:
			walkBlock(st.Body)
		case *parse.CaseStmt:
			for _, w := range st.Whens {
				walkBlock(w.Body)
			}
		case *parse.TryStmt:
			if ReraisesBinder(st) {
				walkBlock(st.Body)
			}
			binders = append(binders, st.PanicVar.Name)
			walkBlock(st.Handler)
			binders = binders[:len(binders)-1]
		case *parse.WithStmt:
			walkBlock(st.Body)
			walkBlock(st.FailBody())
			walkBlock(st.Handler)
		}
	}
	walkBlock(fd.Body)
	return out
}

// collectCallSites returns the calls inside a block, try bodies excluded
// (their panics are caught locally).
func (c *checker) collectCallSites(b *parse.Block) []*parse.CallExpr {
	var out []*parse.CallExpr
	w := astWalker{
		skipTryBody: true,
		exprPred: func(e parse.Expr) bool {
			if call, ok := e.(*parse.CallExpr); ok {
				out = append(out, call)
			}
			return false // keep walking
		},
	}
	w.walkBlock(b)
	return out
}

// isFunctionValueCall reports a call through a function value — a
// parameter, variable, constant or field of function type, or a callee
// that is itself computed (`fs[i]()`, `make()()`) — rather than through a
// declared function, a method, a type or a package member (finding #503).
func (c *checker) isFunctionValueCall(call *parse.CallExpr) bool {
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		sym := c.cr.Refs[f]
		if sym == nil {
			return false
		}
		if _, variant := sym.Decl.(*parse.TypeDecl); variant && sym.Kind == SymConstant {
			// a bare union variant constructor `Spot(size = 3)`: its
			// symbol is the variant's constant, declared by the union's
			// type declaration — a construction, not a call through a
			// function value (which would count as impure)
			return false
		}
		switch sym.Kind {
		case SymVariable, SymConstant, SymParameter, SymField:
			return true
		}
		return false
	case *parse.IndexExpr, *parse.CallExpr:
		ti := c.cr.TypeOf[call.Func]
		return ti != nil && ti.Kind == TkFunc
	case *parse.MemberExpr:
		// `h.run(x)` where run is a function-typed field of h's group
		// or class (a method call `x.f(a)` names no field).
		return c.funcFieldType(f) != nil
	}
	return false
}

// funcFieldType returns the function type of the field a member
// expression reads, or nil when it reads none.
func (c *checker) funcFieldType(m *parse.MemberExpr) *TypeInfo {
	if c.isPackageObject(m.Object) {
		return nil
	}
	ot := c.cr.TypeOf[m.Object]
	if ot != nil && ot.Kind == TkRef {
		ot = ot.Elem
	}
	if ot == nil || (ot.Kind != TkGroup && ot.Kind != TkClass) {
		return nil
	}
	for _, f := range ot.Fields {
		if f.Name == m.Member.Name && f.Type != nil && f.Type.Kind == TkFunc {
			return f.Type
		}
	}
	return nil
}

// slotPayloadTypes returns the user payload types an `is separate` slot's
// `panics` clause lists (resource-class groups are the resource half's,
// panic_resource.go).
func (c *checker) slotPayloadTypes(fd *parse.FunctionDecl) []*TypeInfo {
	if fd == nil || !fd.IsSeparate || fd.Panics == nil || c.scope == nil {
		return nil
	}
	var out []*TypeInfo
	for _, name := range SlotPanicTypes(fd) {
		if isResourceGroup(name) {
			continue
		}
		if sym := c.scope.Lookup(name); sym != nil && sym.Kind == SymType && sym.Type != nil {
			out = append(out, sym.Type)
		}
	}
	return out
}
