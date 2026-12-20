package check

import (
	"slices"

	"bravac/parse"
)

// The §0.3.1 loan rules beyond the linear walk of rule_mutable_discipline
// (finding #429):
//
//   - R-00-MUTABLE-19 (E_MUTABLE_ESCAPE): a `mutable` parameter may be
//     rebound but not moved out (`result = p`, `return p`) — its final
//     value goes back to the caller.
//   - R-00-MUTABLE-21 (E_MUTABLE_ESCAPE): passing a `mutable` binding to an
//     ordinary parameter is a read-only borrow; it is rejected only when
//     the callee retains the argument (parameterRetains).
//   - R-00-MUTABLE-20 (E_MUTABLE_READ_AFTER_PANIC): a binding lent inside a
//     `try` body, or a `with` body that has a panic handler, is dead in the
//     handler and after the construct until it is reassigned.
//   - R-11-YIELD-7 (E_TYPE): a yield function declares no `mutable`
//     parameter. (Capture of a `mutable` local by a nested function is
//     R-11-NEST-7.)
//   - R-11-YIELD-9 (E_TYPE): a query-chain predicate or element expression
//     may not capture a `mutable` local.
func (c *checker) ruleMutableLoans(fd *parse.FunctionDecl) {
	if fd == nil || c.isStdlib || c.inRuntimeUnit() {
		return
	}
	if fd.Yields {
		for _, p := range fd.Params {
			if p.Mutable {
				c.errorf(p.Name.Span, "E_TYPE",
					"yield function %s may not take the mutable parameter %s: a loan cannot span its yields (R-11-YIELD-7)",
					fd.Name.Name, p.Name.Name)
			}
		}
	}
	if fd.Body == nil {
		return
	}
	c.mutableParamMoves(fd)
	c.queryPredicateCaptures(fd)
	w := &panicLoanWalk{c: c, fd: fd}
	dead := w.block(fd.Body, map[*Symbol]bool{})
	w.checkParamsLive(fd.Span, dead)
}

// ---- R-00-MUTABLE-19 ------------------------------------------------------

func (c *checker) mutableParamMoves(fd *parse.FunctionDecl) {
	isMutParam := func(e parse.Expr) (*Symbol, bool) {
		id, ok := e.(*parse.IdentExpr)
		if !ok {
			return nil, false
		}
		sym := c.cr.Refs[id]
		if sym == nil || sym.Kind != SymParameter || !sym.Mutable {
			return nil, false
		}
		// A value-type `mutable` parameter is copied by `result = p` /
		// `return p`, never moved (R-00-MUTABLE-13).
		if sym.Type == nil || !mutableOwnerKind(sym.Type.Kind) {
			return nil, false
		}
		return sym, true
	}
	report := func(at parse.Node, sym *Symbol) {
		c.errorf(parse.NodeSpan(at), "E_MUTABLE_ESCAPE",
			"the mutable parameter %s may be rebound but not moved out: its final value goes back to the caller (R-00-MUTABLE-19)",
			sym.Name)
	}
	parse.Walk(fd.Body, func(n parse.Node) {
		switch st := n.(type) {
		case *parse.NestedFuncStmt:
			return
		case *parse.ReturnStmt:
			for _, v := range st.Values {
				if sym, ok := isMutParam(v); ok {
					report(st, sym)
				}
			}
		case *parse.TypedVarDecl:
			if sym, ok := isMutParam(st.Init); ok {
				report(st, sym)
			}
		case *parse.MutableVarDecl:
			if sym, ok := isMutParam(st.Init); ok {
				report(st, sym)
			}
		case *parse.NameBindStmt:
			if sym, ok := isMutParam(st.RHS); ok {
				if l := c.rootSymbol(st.LHS); l != sym {
					report(st, sym)
				}
			}
		}
	})
}

// ---- R-00-MUTABLE-21: does a parameter retain its argument? ---------------

// parameterRetains reports whether fd may retain the argument of its i-th
// parameter past the call: return it or a part of it holding a
// collection or class (an element, field, slice, selection, iterator or
// lazy query over it), store such a part in a group, class or
// collection, assign it to a field or element, panic with it, or pass it
// to a parameter that retains. A local bound from such a part is an
// alias. Conservative: a callee in a recursion cycle is assumed to
// retain.
func (c *checker) parameterRetains(fd *parse.FunctionDecl, i int) bool {
	return c.parameterRetention(fd, i).possible()
}

type retentionFact struct {
	always       bool
	dependencies []RetentionDependency
}

func (f retentionFact) possible() bool {
	return f.always || len(f.dependencies) != 0
}

func (f *retentionFact) add(g retentionFact) {
	if f.always {
		return
	}
	if g.always {
		f.always = true
		f.dependencies = nil
		return
	}
	for _, dep := range g.dependencies {
		if !slices.Contains(f.dependencies, dep) {
			f.dependencies = append(f.dependencies, dep)
		}
	}
}

func (c *checker) parameterRetention(fd *parse.FunctionDecl, i int) retentionFact {
	if fd == nil || i < 0 || i >= len(fd.Params) || fd.IsExternal {
		return retentionFact{}
	}
	if fd.IntrinsicName != "" {
		// Intrinsics without a retention contract cannot guarantee a
		// reference is unretained.
		return retentionFact{always: true}
	}
	if fd.IsSeparate {
		// The provider can retain a reference, and is bound later.
		sym := c.slotSyms[fd]
		if sym == nil {
			sym = c.cr.Symbols[fd]
		}
		if sym != nil && sym.Type != nil && i < len(sym.Type.Params) {
			pt := sym.Type.Params[i]
			return retentionFact{always: pt != nil && holdsReference(pt.Kind)}
		}
		return retentionFact{always: true}
	}
	if eff := c.cr.Effects; eff != nil {
		if rec, ok := eff.Retains[fd]; ok {
			if i >= len(rec) || !rec[i] {
				return retentionFact{}
			}
			var fact retentionFact
			for _, dep := range eff.RetentionDependencies[fd] {
				if dep.Parameter == i {
					dep.Parameter = 0
					fact.dependencies = append(fact.dependencies, dep)
				}
			}
			fact.always = len(fact.dependencies) == 0
			return fact
		}
	}
	if fd.Body == nil {
		return retentionFact{}
	}
	key := retainKey{fd, i}
	if c.retainMemo == nil {
		c.retainMemo = map[retainKey]retentionFact{}
	}
	if fact, ok := c.retainMemo[key]; ok {
		return fact
	}
	// A call in a recursion cycle conservatively retains.
	c.retainMemo[key] = retentionFact{always: true}
	var fact retentionFact
	if param := c.paramSymbol(fd, i); param != nil {
		fact = c.bodyRetention(fd, map[*Symbol]bool{param: true})
	}
	c.retainMemo[key] = fact
	return fact
}

// callParameterRetention substitutes the supplied callback for each
// dependency of a known callee. A caller's own parameter remains symbolic.
func (c *checker) callParameterRetention(caller *parse.FunctionDecl, call *parse.CallExpr, callee *parse.FunctionDecl, i int) retentionFact {
	fact := c.parameterRetention(callee, i)
	if fact.always || len(fact.dependencies) == 0 {
		return fact
	}
	var result retentionFact
	for _, dep := range fact.dependencies {
		arg := c.argForParam(call, callee, dep.Callback)
		if sym := c.namedFunction(arg); sym != nil {
			target, _ := sym.Decl.(*parse.FunctionDecl)
			if target == nil || c.parameterRetains(target, dep.Argument) {
				return retentionFact{always: true}
			}
			continue
		}
		if caller != nil {
			if id, ok := arg.(*parse.IdentExpr); ok {
				if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymParameter && sym.Decl == caller {
					if callback := paramIndex(caller, id.Name.Name); callback >= 0 {
						result.add(retentionFact{dependencies: []RetentionDependency{{Callback: callback, Argument: dep.Argument}}})
						continue
					}
				}
			}
		}
		return retentionFact{always: true}
	}
	return result
}

// recordRetention writes, for every function of the unit with a body,
// which parameters it retains into the shared effect table: the record a
// consumer of another unit reads and the unit's interface states
// (`retains`, R-00-MUTABLE-22, R-12-MULTIFILE-9). Callback dependencies
// specialize the conservative mask when the caller supplies a known function.
func (c *checker) recordRetention() {
	if c.cr.Effects == nil {
		c.cr.Effects = NewEffectTable()
	}
	if c.cr.Effects.Retains == nil {
		c.cr.Effects.Retains = map[*parse.FunctionDecl][]bool{}
	}
	fds := fileFunctions(c.file)
	recs := make(map[*parse.FunctionDecl][]bool, len(fds))
	deps := make(map[*parse.FunctionDecl][]RetentionDependency)
	for _, fd := range fds {
		if fd.Interface || (fd.Body == nil && !fd.IsExternal && !fd.IsSeparate && fd.IntrinsicName == "") {
			continue
		}
		if _, done := c.cr.Effects.Retains[fd]; done {
			continue
		}
		rec := make([]bool, len(fd.Params))
		for i := range fd.Params {
			fact := c.parameterRetention(fd, i)
			rec[i] = fact.possible()
			for _, dep := range fact.dependencies {
				dep.Parameter = i
				deps[fd] = append(deps[fd], dep)
			}
		}
		recs[fd] = rec
	}
	if len(deps) != 0 && c.cr.Effects.RetentionDependencies == nil {
		c.cr.Effects.RetentionDependencies = make(map[*parse.FunctionDecl][]RetentionDependency)
	}
	borrows := c.unitBorrowDependencies()
	for fd, rec := range recs {
		c.cr.Effects.Retains[fd] = rec
		if ds := deps[fd]; len(ds) != 0 {
			c.cr.Effects.RetentionDependencies[fd] = ds
		}
		if ds := borrows[fd]; len(ds) != 0 {
			if c.cr.Effects.BorrowDependencies == nil {
				c.cr.Effects.BorrowDependencies = make(map[*parse.FunctionDecl][]RetentionDependency)
			}
			c.cr.Effects.BorrowDependencies[fd] = ds
		}
	}
}

// retentionCallee resolves the Brava function a call binds, for the
// borrow check of R-00-MUTABLE-21: a plain call (`keep(t)`) or a
// package-qualified one (`Keep.keep(t)`), of this unit or another one —
// read from its source or from its interface (finding #901). nil for a
// runtime-served operation and a call through a function value.
func (c *checker) retentionCallee(call *parse.CallExpr) *parse.FunctionDecl {
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.cr.MethodOverload[call]
	}
	if sym == nil {
		switch fn := call.Func.(type) {
		case *parse.IdentExpr:
			sym = c.cr.Refs[fn]
		case *parse.MemberExpr:
			if id, ok := fn.Object.(*parse.IdentExpr); ok {
				if pkg := c.cr.Refs[id]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
					if cands := pkg.Members.Symbols[fn.Member.Name]; len(cands) == 1 {
						sym = cands[0]
					}
				}
			}
		}
	}
	if sym == nil || sym.Kind != SymFunction {
		return nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.IsExternal {
		return nil
	}
	if fd.IsSeparate {
		if c.slotSyms == nil {
			c.slotSyms = map[*parse.FunctionDecl]*Symbol{}
		}
		c.slotSyms[fd] = sym
		return fd
	}
	if fd.Body == nil && !fd.Interface && fd.IntrinsicName == "" {
		return nil
	}
	return fd
}

type retainKey struct {
	fd *parse.FunctionDecl
	i  int
}

// paramSymbol finds the Symbol of fd's i-th parameter through a
// reference to it in the body.
func (c *checker) paramSymbol(fd *parse.FunctionDecl, i int) *Symbol {
	name := fd.Params[i].Name.Name
	var found *Symbol
	parse.Walk(fd.Body, func(n parse.Node) {
		if found != nil {
			return
		}
		if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == name {
			if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymParameter {
				found = sym
			}
		}
	})
	return found
}

func (c *checker) bodyRetention(fd *parse.FunctionDecl, aliases map[*Symbol]bool) retentionFact {
	// Aliases first, to a fixed point: a local bound from a part.
	for changed := true; changed; {
		changed = false
		parse.Walk(fd.Body, func(n parse.Node) {
			var lhs *Symbol
			var rhs parse.Expr
			switch st := n.(type) {
			case *parse.TypedVarDecl:
				rhs = st.Init
				lhs = c.declSymbol(fd, st.Name.Name)
			case *parse.MutableVarDecl:
				rhs = st.Init
				lhs = c.declSymbol(fd, st.Name.Name)
			case *parse.NameBindStmt:
				if id, ok := st.LHS.(*parse.IdentExpr); ok {
					lhs, rhs = c.cr.Refs[id], st.RHS
				}
			}
			if lhs != nil && rhs != nil && !aliases[lhs] && c.retainedPart(rhs, aliases) {
				aliases[lhs] = true
				changed = true
			}
		})
	}
	var fact retentionFact
	parse.Walk(fd.Body, func(n parse.Node) {
		if fact.always {
			return
		}
		switch x := n.(type) {
		case *parse.ReturnStmt:
			for _, v := range x.Values {
				if call, ok := v.(*parse.CallExpr); ok && c.templateCopy(fd, call) {
					if c.templateCopyRetains(fd, call, aliases) {
						fact.add(retentionFact{always: true})
					}
					continue
				}
				if c.retainedPart(v, aliases) {
					fact.add(retentionFact{always: true})
				}
			}
		case *parse.PanicStmt:
			if c.retainedPart(x.Value, aliases) {
				fact.add(retentionFact{always: true})
			}
		case *parse.NameBindStmt:
			switch x.LHS.(type) {
			case *parse.MemberExpr, *parse.IndexExpr:
				if c.retainedPart(x.RHS, aliases) {
					fact.add(retentionFact{always: true})
				}
			}
		case *parse.CallExpr:
			if c.isConstructorCallee(x.Func) {
				if c.templateCopy(fd, x) {
					if c.templateCopyRetains(fd, x, aliases) {
						fact.add(retentionFact{always: true})
					}
					return
				}
				for _, a := range x.Args {
					if c.retainedPart(a.Value, aliases) {
						fact.add(retentionFact{always: true})
					}
				}
				return
			}
			// A value handed to another holder: a channel or callback
			// message (`send`, `try_send`, `respond`, free or member form)
			// or a task's argument pack (`Task.start` / `Task.detach`,
			// whose arguments after the scope and the function are the
			// task's). Only the `x.send(...)` member form was seen.
			if first, keeps := handsOver(x); keeps {
				for j, a := range x.Args {
					if j >= first && c.retainedPart(a.Value, aliases) {
						fact.add(retentionFact{always: true})
					}
				}
				return
			}
			if c.isFunctionValueCall(x) {
				callback := c.ownParamCalled(fd, x)
				for j, arg := range x.Args {
					if arg.Mutable || !c.retainedPart(arg.Value, aliases) {
						continue
					}
					if callback < 0 {
						fact.add(retentionFact{always: true})
						return
					}
					fact.add(retentionFact{dependencies: []RetentionDependency{{Callback: callback, Argument: j}}})
				}
				return
			}
			callee := c.retentionCallee(x)
			if callee == nil {
				return
			}
			for j, param := range callee.Params {
				arg := c.argForParam(x, callee, j)
				if !param.Mutable && c.retainedPart(arg, aliases) {
					fact.add(c.callParameterRetention(fd, x, callee, j))
				}
			}
		}
	})
	return fact
}

// templateCopy reports whether call is the construction the parser
// appends to a template constructor's body, `return Name(old, f = f, …)`
// (parse_ctor.go): its first argument is the template parameter.
func (c *checker) templateCopy(fd *parse.FunctionDecl, call *parse.CallExpr) bool {
	if fd.Ctor == nil || !fd.Ctor.Template || !call.Synthetic || len(call.Args) == 0 || len(fd.Params) == 0 {
		return false
	}
	id, ok := call.Args[0].Value.(*parse.IdentExpr)
	return ok && call.Args[0].Name.Name == "" && id.Name.Name == fd.Params[0].Name.Name
}

// templateCopyRetains reports whether the template constructor's final
// construction retains an alias: through a field it assigns, or through
// the template, which keeps only the fields the body does not assign
// (R-07-TEMPLATE-1) and so retains only when one of those holds a
// collection or class (R-00-MUTABLE-21).
func (c *checker) templateCopyRetains(fd *parse.FunctionDecl, call *parse.CallExpr, aliases map[*Symbol]bool) bool {
	for j, a := range call.Args {
		if !c.retainedPart(a.Value, aliases) {
			continue
		}
		if j > 0 || c.templateKeepsReference(fd, call) {
			return true
		}
	}
	return false
}

// templateKeepsReference reports whether a field the template constructor
// fd leaves unassigned, and so copies from its template, holds a
// collection or class. A class whose fields are not known counts as one.
func (c *checker) templateKeepsReference(fd *parse.FunctionDecl, call *parse.CallExpr) bool {
	ti := c.cr.TypeOf[call]
	if ti == nil || ti.Kind != TkClass || len(ti.Fields) == 0 {
		return true
	}
	assigned := map[string]bool{}
	for _, f := range fd.Ctor.Fields {
		assigned[f] = true
	}
	for _, f := range ti.Fields {
		if !assigned[f.Name] && partHoldsReference(f.Type, map[*TypeInfo]bool{}) {
			return true
		}
	}
	return false
}

// declSymbol is the Symbol of a local declared by name in fd, found
// through its first reference in the body. One walk per function serves
// every name (a walk per declaration was quadratic in the body).
func (c *checker) declSymbol(fd *parse.FunctionDecl, name string) *Symbol {
	if c.declSymMemo == nil {
		c.declSymMemo = map[*parse.FunctionDecl]map[string]*Symbol{}
	}
	syms, ok := c.declSymMemo[fd]
	if !ok {
		syms = map[string]*Symbol{}
		parse.Walk(fd.Body, func(n parse.Node) {
			if id, ok := n.(*parse.IdentExpr); ok {
				if _, seen := syms[id.Name.Name]; seen {
					return
				}
				if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymVariable {
					syms[id.Name.Name] = sym
				}
			}
		})
		c.declSymMemo[fd] = syms
	}
	return syms[name]
}

// retainedPart reports whether e is an alias, or a part of one that holds
// a collection or class, or a slice / selection / iterator / lazy query
// over one.
func (c *checker) retainedPart(e parse.Expr, aliases map[*Symbol]bool) bool {
	switch x := e.(type) {
	case nil:
		return false
	case *parse.IdentExpr:
		return aliases[c.cr.Refs[x]]
	case *parse.MemberExpr, *parse.IndexExpr:
		root := c.rootSymbol(x)
		if root == nil || !aliases[root] {
			return false
		}
		if ix, ok := x.(*parse.IndexExpr); ok && ix.Via != "" {
			return true
		}
		return partHoldsReference(c.cr.TypeOf[x], map[*TypeInfo]bool{})
	case *parse.CallExpr:
		if isPipelineExpr(x) {
			if m, ok := x.Func.(*parse.MemberExpr); ok {
				return c.retainedPart(m.Object, aliases)
			}
			if len(x.Args) > 0 {
				return c.retainedPart(x.Args[0].Value, aliases)
			}
		}
		if id, ok := x.Func.(*parse.IdentExpr); ok && id.Name.Name == "iterator" && len(x.Args) == 1 {
			return c.retainedPart(x.Args[0].Value, aliases)
		}
		// A collection built from an alias holds it: a runtime-served
		// update that returns the grown collection (`append(xs, p)`,
		// `insert`, `put`, ...) or a collection literal (`List(p)`).
		// Binding or returning the result keeps the argument; these
		// were invisible, the callee having no body.
		if rt := c.cr.TypeOf[x]; rt != nil && holdsReference(rt.Kind) && c.userCallee(x) == nil &&
			(growsInPlace[calleeName(x.Func)] || c.collectionLiteral(x)) {
			for _, a := range x.Args {
				if c.retainedPart(a.Value, aliases) {
					return true
				}
			}
		}
	}
	return false
}

// handsOver reports whether the call hands its arguments to another
// holder, and from which argument on: a channel or callback message
// (`send`, `try_send`, `respond`, in either form, from the first argument
// after the channel when the channel is an argument) or a task's
// argument pack (`start` / `detach`, after the scope and the function).
func handsOver(x *parse.CallExpr) (int, bool) {
	member, isMember := x.Func.(*parse.MemberExpr)
	switch calleeName(x.Func) {
	case "send", "try_send", "respond":
		if isMember {
			return 0, true
		}
		return 1, true
	case "start", "detach":
		if !isMember {
			return 2, true
		}
		if id, ok := member.Object.(*parse.IdentExpr); ok && isTaskQual(id.Name.Name) {
			return 2, true
		}
	}
	return 0, false
}

// collectionLiteral reports whether x constructs a List, Set or Map from
// its arguments (`List(a, b)`, `Map(k = v)`): the callee is a type.
func (c *checker) collectionLiteral(x *parse.CallExpr) bool {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymType {
		switch id.Name.Name {
		case "List", "Set", "Map":
			return true
		}
		return false
	}
	return true
}

// mutableOwnerKind reports a type whose `mutable` binding owns shared
// storage — a collection or class — and so obeys the in-place, move and
// borrow rules of §0.3.1 (R-00-MUTABLE-4/-6/-18/-19/-21). Every other
// type is a value type: a `mutable` binding of it is only lendable, and
// is copied wherever it goes (R-00-MUTABLE-13). A group is a value type
// even when a member holds a collection.
func mutableOwnerKind(k TypeKind) bool {
	switch k {
	case TkSequence, TkSet, TkCollection, TkClass, TkChannel:
		return true
	}
	return false
}

// partHoldsReference reports whether a part of a value, of type ti, holds
// a collection or class (R-00-MUTABLE-21): a collection, class or channel
// itself, or a group, union or `@T` with one inside. A group of scalars
// (an extent, a point) is a value computed from the binding, not a part
// of it that can alias it, so returning one does not retain the binding.
// A type not yet known (a type parameter) counts as holding one.
func partHoldsReference(ti *TypeInfo, seen map[*TypeInfo]bool) bool {
	if ti == nil {
		return false
	}
	if seen[ti] {
		return false
	}
	seen[ti] = true
	switch ti.Kind {
	case TkSequence, TkSet, TkCollection, TkClass, TkChannel, TkTypeParam:
		return true
	case TkGroup:
		for _, f := range ti.Fields {
			if partHoldsReference(f.Type, seen) {
				return true
			}
		}
		return false
	case TkUnion:
		for _, uc := range ti.Cases {
			if uc.Member && partHoldsReference(uc.Type, seen) {
				return true
			}
			for _, f := range uc.Fields {
				if partHoldsReference(f.Type, seen) {
					return true
				}
			}
		}
		return false
	case TkRef:
		return partHoldsReference(ti.Elem, seen)
	}
	return false
}

func holdsReference(k TypeKind) bool {
	switch k {
	case TkSequence, TkSet, TkCollection, TkClass, TkGroup, TkChannel:
		return true
	}
	return false
}

// ---- R-11-YIELD-9 ---------------------------------------------------------

var queryPredicateOps = map[string]bool{
	"where": true, "select": true, "order_by": true, "order_by_descending": true,
	"then_by": true, "take_while": true, "skip_while": true, "flat_map": true,
	"any": true, "all": true, "first_or": true, "single": true, "sum": true,
	"average": true, "reduce": true, "group_by": true, "min_by": true,
	"max_by": true, "distinct": true,
}

func (c *checker) queryPredicateCaptures(fd *parse.FunctionDecl) {
	parse.Walk(fd.Body, func(n parse.Node) {
		call, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		if c.callsOwnFunction(call) {
			// a function of the unit's own that happens to share a query
			// operation's name (`where`): an ordinary call, whose
			// arguments are read-only borrows (finding #2443)
			return
		}
		var args []parse.Argument
		switch f := call.Func.(type) {
		case *parse.MemberExpr:
			if !queryPredicateOps[f.Member.Name] {
				return
			}
			args = call.Args
		case *parse.IdentExpr:
			if !queryPredicateOps[f.Name.Name] || len(call.Args) < 2 {
				return
			}
			args = call.Args[1:]
		default:
			return
		}
		for _, a := range args {
			parse.Walk(a.Value, func(m parse.Node) {
				id, ok := m.(*parse.IdentExpr)
				if !ok {
					return
				}
				if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymVariable && sym.Mutable {
					c.errorf(parse.NodeSpan(id), "E_TYPE",
						"a query predicate may not capture the mutable local %s (R-11-YIELD-9); copy what it needs into a plain local first",
						sym.Name)
				}
			})
		}
	})
}

// callsOwnFunction reports a call that resolves to a function declared in
// the unit being checked.
func (c *checker) callsOwnFunction(call *parse.CallExpr) bool {
	sym := c.cr.Overload[call]
	if sym == nil {
		sym = c.cr.MethodOverload[call]
	}
	if sym == nil {
		if id, ok := call.Func.(*parse.IdentExpr); ok {
			sym = c.cr.Refs[id]
		}
	}
	if sym == nil || sym.Kind != SymFunction {
		return false
	}
	decl, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || decl == nil {
		return false
	}
	if c.ownFuncs == nil {
		c.ownFuncs = map[*parse.FunctionDecl]bool{}
		parse.Walk(c.file, func(n parse.Node) {
			if f, ok := n.(*parse.FunctionDecl); ok {
				c.ownFuncs[f] = true
			}
		})
	}
	return c.ownFuncs[decl]
}

// ---- R-00-MUTABLE-20 ------------------------------------------------------

// panicLoanWalk is a statement-ordered walk carrying the set of bindings
// made dead by a recovered panic during a loan.
type panicLoanWalk struct {
	c  *checker
	fd *parse.FunctionDecl
}

func loanCopy(m map[*Symbol]bool) map[*Symbol]bool {
	out := make(map[*Symbol]bool, len(m))
	for k, v := range m {
		if v {
			out[k] = true
		}
	}
	return out
}

func loanUnion(dst, src map[*Symbol]bool) {
	for k, v := range src {
		if v {
			dst[k] = true
		}
	}
}

func (w *panicLoanWalk) block(b *parse.Block, dead map[*Symbol]bool) map[*Symbol]bool {
	if b == nil {
		return dead
	}
	for _, s := range b.Stmts {
		dead = w.stmt(s, dead)
	}
	return dead
}

// reads reports a read of any dead binding inside e.
func (w *panicLoanWalk) reads(e parse.Node, dead map[*Symbol]bool) {
	if e == nil || len(dead) == 0 {
		return
	}
	parse.Walk(e, func(n parse.Node) {
		id, ok := n.(*parse.IdentExpr)
		if !ok {
			return
		}
		if sym := w.c.cr.Refs[id]; sym != nil && dead[sym] {
			// The enclosing expression's span: an identifier inside an
			// f-string carries a span relative to its snippet.
			w.c.errorf(parse.NodeSpan(e), "E_MUTABLE_READ_AFTER_PANIC",
				"%s was lent to a call that may have panicked part-way; it may not be read until it is reassigned (R-00-MUTABLE-20)",
				sym.Name)
			delete(dead, sym) // report once
		}
	})
}

// lentIn collects the mutable bindings lent (`mutable` arguments) in b.
func (w *panicLoanWalk) lentIn(b *parse.Block) map[*Symbol]bool {
	lent := map[*Symbol]bool{}
	parse.Walk(b, func(n parse.Node) {
		call, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		for _, a := range call.Args {
			if !a.Mutable {
				continue
			}
			if sym, ok := w.c.mutableBindingOf(a.Value); ok {
				lent[sym] = true
			}
		}
	})
	w.reboundIn(b, lent) // a rebinding that takes its own value (finding #2285)
	return lent
}

func (w *panicLoanWalk) stmt(s parse.Stmt, dead map[*Symbol]bool) map[*Symbol]bool {
	switch st := s.(type) {
	case *parse.NameBindStmt:
		w.reads(st.RHS, dead)
		if id, ok := st.LHS.(*parse.IdentExpr); ok {
			if sym := w.c.cr.Refs[id]; sym != nil && dead[sym] {
				dead = loanCopy(dead)
				delete(dead, sym) // reassigned: live again
			}
			return dead
		}
		w.reads(st.LHS, dead)
	case *parse.CompoundAssignStmt:
		w.reads(st.LHS, dead)
		w.reads(st.RHS, dead)
	case *parse.TypedVarDecl:
		w.reads(st.Init, dead)
	case *parse.MutableVarDecl:
		w.reads(st.Init, dead)
	case *parse.DestructureStmt:
		w.reads(st.RHS, dead)
	case *parse.ExprStmt:
		w.reads(st.Expr, dead)
	case *parse.ReturnStmt:
		for _, v := range st.Values {
			w.reads(v, dead)
		}
		w.checkParamsLive(st.Span, dead)
	case *parse.YieldStmt:
		w.reads(st.Value, dead)
	case *parse.PanicStmt:
		w.reads(st.Value, dead)
	case *parse.AssertStmt:
		w.reads(st.Cond, dead)
		w.reads(st.Message, dead)
	case *parse.ExitWhenStmt:
		w.reads(st.Cond, dead)
	case *parse.NextWhenStmt:
		w.reads(st.Cond, dead)
	case *parse.IfStmt:
		w.reads(st.Cond, dead)
		out := w.block(st.Then, loanCopy(dead))
		for _, e := range st.Elsifs {
			w.reads(e.Cond, dead)
			loanUnion(out, w.block(e.Body, loanCopy(dead)))
		}
		if st.Else != nil {
			loanUnion(out, w.block(st.Else, loanCopy(dead)))
		} else {
			loanUnion(out, dead)
		}
		return out
	case *parse.CaseStmt:
		w.reads(st.Subject, dead)
		out := loanCopy(dead)
		for _, wh := range st.Whens {
			loanUnion(out, w.block(wh.Body, loanCopy(dead)))
		}
		return out
	case *parse.WhileStmt:
		w.reads(st.Cond, dead)
		out := w.block(st.Body, loanCopy(dead))
		loanUnion(out, dead)
		return out
	case *parse.ForStmt:
		w.reads(st.Iter, dead)
		out := w.block(st.Body, loanCopy(dead))
		loanUnion(out, dead)
		return out
	case *parse.LoopStmt:
		out := w.block(st.Body, loanCopy(dead))
		loanUnion(out, dead)
		return out
	case *parse.TryStmt:
		lent := w.lentIn(st.Body)
		body := w.block(st.Body, loanCopy(dead))
		hdead := loanCopy(dead)
		loanUnion(hdead, body)
		loanUnion(hdead, lent)
		var hout map[*Symbol]bool
		if st.HandlerCase != nil {
			hout = w.stmt(st.HandlerCase, hdead)
		} else {
			hout = w.block(st.Handler, hdead)
		}
		// After the construct the binding stays dead on the handler path
		// until reassigned (R-00-MUTABLE-20).
		out := loanCopy(body)
		loanUnion(out, hout)
		return out
	case *parse.WithStmt:
		for _, b := range st.Bindings {
			w.reads(b.Init, dead)
		}
		if st.Fail != nil {
			// the failure arm (R-15-WITH-33) is a path of its own
			fout := w.block(st.Fail.Body, loanCopy(dead))
			out := w.withPaths(st, loanCopy(dead))
			loanUnion(out, fout)
			return out
		}
		return w.withPaths(st, dead)
	}
	return dead
}

// withPaths is the body of a `with` and its `when panic` handler.
func (w *panicLoanWalk) withPaths(st *parse.WithStmt, dead map[*Symbol]bool) map[*Symbol]bool {
	if st.Handler == nil {
		return w.block(st.Body, dead)
	}
	lent := w.lentIn(st.Body)
	body := w.block(st.Body, loanCopy(dead))
	hdead := loanCopy(dead)
	loanUnion(hdead, body)
	loanUnion(hdead, lent)
	hout := w.block(st.Handler, hdead)
	out := loanCopy(body)
	loanUnion(out, hout)
	return out
}

// checkParamsLive reports a dead `mutable` parameter at a return: its
// value goes back to the caller, so it must have been reassigned.
func (w *panicLoanWalk) checkParamsLive(at parse.Span, dead map[*Symbol]bool) {
	for sym := range dead {
		if sym.Kind == SymParameter && sym.Mutable {
			w.c.errorf(at, "E_MUTABLE_READ_AFTER_PANIC",
				"the mutable parameter %s may be half-updated by a recovered panic and must be reassigned on every path before the function returns (R-00-MUTABLE-20)",
				sym.Name)
			delete(dead, sym)
		}
	}
}
