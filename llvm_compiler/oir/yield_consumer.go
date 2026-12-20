package oir

import (
	"maps"
	"slices"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

type yieldLoopSource struct {
	producer *parse.FunctionDecl
	elements []*check.TypeInfo
	params   map[string]int
	created  *InlineCall
}

type yieldSelection struct {
	origin            parse.Expr
	producer, factory *parse.FunctionDecl
	receiver          parse.Expr
	elements          []*check.TypeInfo
	next              *yieldSelection
	passThrough       bool
}

type yieldScope uint8

const (
	yieldPlainScope yieldScope = iota
	yieldResourceScope
	yieldTryScope
	yieldInnerLoopScope
)

// Collection terminal operations advance qualified Iterables without materializing them.
func (b *fbuild) measureIterable(call *parse.CallExpr, sym *check.Symbol, results []Kind) (int, bool) {
	if len(results) != 1 {
		return 0, false
	}
	src, operation := b.yieldMeasure(call, sym)
	if src == nil {
		return b.measureIterableArgument(call)
	}
	return b.emitIterableMeasure(call, src, operation, nil)
}

func (b *fbuild) emitIterableMeasure(call *parse.CallExpr, src parse.Expr, operation string, prepared *yieldLoopSource) (int, bool) {
	loop := &parse.ForStmt{Span: call.Span, Iter: src, Var: parse.Ident{Name: "_"}, Body: &parse.Block{Span: call.Span}}
	var elem *check.TypeInfo
	var consume func(func([]parse.Ident, []Kind, []int))
	var afterSelector func()
	view, selection := src.(*parse.IndexExpr)
	at := selection && view.Via == "at"
	if at {
		elem = b.atViewElement(view)
		if elem == nil || !measuresYieldElement(operation, elem) {
			return 0, false
		}
		consume = func(body func([]parse.Ident, []Kind, []int)) {
			b.iterateAtView(loop, view, elem, afterSelector, body)
		}
	} else {
		source, deferred := b.yieldSources[call]
		if prepared != nil {
			source, deferred = *prepared, true
		}
		if !deferred {
			selection := b.selectYieldSource(src, yieldPlainScope)
			if selection.producer != nil && len(selection.elements) == 1 && measuresYieldElement(operation, selection.elements[0]) {
				source = b.prepareYieldSelection(selection)
			}
		}
		if source.producer == nil {
			it := b.typeOf(src)
			if operation != "first" && operation != "last" || !check.IsIterableContract(b.cr, it) ||
				len(it.Params) != 1 || !measuresYieldElement(operation, it.Params[0]) {
				return 0, false
			}
			elem = it.Params[0]
			consume = func(body func([]parse.Ident, []Kind, []int)) {
				b.iterate(loop, body)
			}
		} else {
			elem = source.elements[0]
			consume = func(body func([]parse.Ident, []Kind, []int)) {
				b.consumePreparedYieldLoop(loop, source, deferred, body)
			}
		}
	}
	stop := func() {
		lc := b.loops[len(b.loops)-1]
		b.condJumpLeaving(nil, lc.exit, lc.depth, lc.withs-lc.suspendedWiths)
	}
	boolean := check.BuiltinTypes()["Boolean"]
	if operation == "contains" {
		needleArg := call.Args[0].Value
		needle := b.f.NewVar("", b.kind(elem, "yield-value"))
		prepareNeedle := func() { b.bindYieldValue(needle, b.expr(needleArg), needleArg, elem) }
		if at {
			afterSelector = prepareNeedle
		} else {
			prepareNeedle()
		}
		found, yes := b.f.NewVar("", Raw), b.f.NewVar("", Raw)
		b.add(&Instr{Op: IConst, T: []int{found}, Src: call, HasWord: true, WordType: boolean})
		b.add(&Instr{Op: IConst, T: []int{yes}, Src: call, Word: 1, HasWord: true, WordType: boolean})
		consume(func(_ []parse.Ident, _ []Kind, yielded []int) {
			matched := b.op1(CPrim, "yield-match", call, false, Raw, Arg{yielded[0], Val}, Arg{needle, Val})
			hit, miss := b.block("yield.contains.hit"), b.block("yield.contains.miss")
			b.cbr(matched, hit, miss, call)
			b.at(hit)
			b.bind(found, yes, call)
			stop()
			b.at(miss)
		})
		return found, true
	}
	if operation == "first" || operation == "last" {
		result := b.f.NewVar("", Raw)
		flag := b.f.NewVar("", Raw)
		found := b.f.NewVar("", Raw)
		b.add(&Instr{Op: IConst, T: []int{result}, Src: call, Word: elem.Low, HasWord: true, WordType: elem})
		b.add(&Instr{Op: IConst, T: []int{flag}, Src: call, HasWord: true, WordType: boolean})
		b.add(&Instr{Op: IConst, T: []int{found}, Src: call, Word: 1, HasWord: true, WordType: boolean})
		consume(func(_ []parse.Ident, _ []Kind, yielded []int) {
			b.bind(result, yielded[0], call)
			b.bind(flag, found, call)
			if operation == "first" {
				stop()
			}
		})
		b.op(CCheck, "yield-"+operation, call, true, nil, Arg{flag, Val})
		return result, true
	}
	count := b.f.NewVar("", Raw)
	b.add(&Instr{Op: IConst, T: []int{count}, Src: call, HasWord: true, WordType: &check.TypeInfo{Kind: check.TkIntegral}})
	consume(func(_ []parse.Ident, _ []Kind, _ []int) {
		next := b.op1(CPrim, "yield-count", call, true, Raw, Arg{count, Val})
		b.bind(count, next, call)
	})
	return count, true
}

// A direct function that only returns an endpoint of its Iterable
// argument can use the caller's producer state. Capture the argument in
// the caller and enter the consumer frame before advancing it.
func (b *fbuild) measureIterableArgument(call *parse.CallExpr) (int, bool) {
	fd, terminal, src, operation, elem := b.directYieldEndpoint(call)
	if fd == nil {
		return 0, false
	}
	producer, deferred := b.yieldSources[call]
	if !deferred {
		selection := b.selectYieldSource(call.Args[0].Value, yieldPlainScope)
		if selection.producer == nil || selection.receiver != nil || len(selection.elements) != 1 ||
			!check.SameStaticType(elem, selection.elements[0]) {
			return 0, false
		}
		producer = b.prepareYieldSelection(selection)
	}
	caller := b.inline
	b.inline = &InlineCall{Decl: fd, At: call, Parent: caller}
	result, ok := b.emitIterableMeasure(terminal, src, operation, &producer)
	b.inline = caller
	return result, ok
}

func (b *fbuild) directYieldEndpoint(call *parse.CallExpr) (*parse.FunctionDecl, *parse.CallExpr, parse.Expr, string, *check.TypeInfo) {
	if len(call.Args) != 1 {
		return nil, nil, nil, "", nil
	}
	fd, returned, typ := b.directYieldWrapper(call)
	if fd == nil {
		return nil, nil, nil, "", nil
	}
	it := typ.Params[0]
	if !check.IsIterableContract(b.cr, it) || len(it.Params) != 1 || !check.SameStaticType(it.Params[0], typ.Returns[0]) {
		return nil, nil, nil, "", nil
	}
	terminal, ok := returned.(*parse.CallExpr)
	if !ok {
		return nil, nil, nil, "", nil
	}
	src, operation := b.yieldMeasure(terminal, b.calleeSym(terminal))
	id, ok := src.(*parse.IdentExpr)
	if !ok || id.Name.Name != fd.Params[0].Name.Name || operation != "first" && operation != "last" ||
		!measuresYieldElement(operation, it.Params[0]) {
		return nil, nil, nil, "", nil
	}
	return fd, terminal, src, operation, it.Params[0]
}

func (b *fbuild) yieldMeasure(call *parse.CallExpr, sym *check.Symbol) (parse.Expr, string) {
	switch callee := call.Func.(type) {
	case *parse.IdentExpr:
		if callee.Name.Name == "count" && len(call.Args) == 1 && call.Args[0].Name.Name == "" &&
			(sym == nil || sym.Kind == check.SymFunction && sym.Decl == nil) {
			return call.Args[0].Value, "count"
		}
	case *parse.MemberExpr:
		name := callee.Member.Name
		if name == "contains" && len(call.Args) == 1 && call.Args[0].Name.Name == "" &&
			!call.Args[0].Mutable && !call.Args[0].From && b.cr.ForeignMethods[call] == nil {
			qualified := sym == nil || sym.Decl == nil || check.InCorePackage(sym, "Collections", "Query")
			for _, overload := range []*check.Symbol{b.cr.MethodOverload[call], b.cr.CoreMethodOverload[call], b.cr.Overload[call]} {
				qualified = qualified && (overload == nil || overload.Decl == nil || check.InCorePackage(overload, "Collections", "Query"))
			}
			if qualified {
				return callee.Object, name
			}
		}
		if (name == "count" || name == "first" || name == "last") && len(call.Args) == 0 &&
			(sym == nil || sym.Decl == nil) && b.cr.MethodOverload[call] == nil &&
			b.cr.CoreMethodOverload[call] == nil && b.cr.Overload[call] == nil && b.cr.ForeignMethods[call] == nil {
			return callee.Object, name
		}
	}
	return nil, ""
}

func measuresYieldElement(operation string, elem *check.TypeInfo) bool {
	switch operation {
	case "count":
		return true
	case "first", "last", "contains":
		return yieldLoopScalar(elem) && !check.IsWord(elem) && !check.IsWide(elem)
	}
	return false
}

func (b *fbuild) recordYieldArguments(call *InlineCall, params map[string]int) {
	vars := make([]int, 0, len(call.Decl.Params))
	for _, p := range call.Decl.Params {
		vars = append(vars, params[p.Name.Name])
	}
	b.f.InlineArgs = append(b.f.InlineArgs, InlineArgs{Call: call, Vars: vars})
}

// A local Iterable used solely by qualified consumers needs no
// materialised sequence. Its binding evaluates the arguments and
// precondition, and each use starts its own producer.
func (b *fbuild) deferYieldBinding(decl *parse.TypedVarDecl) bool {
	if _, alias := b.yieldSources[decl]; alias {
		return true
	}
	sym := b.bl.declSym(decl, decl.Name.Name)
	if sym == nil || sym.Mutable || b.cr.ReassignedLocals[decl] || !check.IsIterableContract(b.cr, sym.Type) {
		return false
	}
	call, ok := decl.Init.(*parse.CallExpr)
	if !ok {
		return false
	}
	selection := b.selectYieldSource(call, yieldPlainScope)
	if selection.producer == nil || selection.receiver != nil || len(selection.elements) != 1 {
		return false
	}
	elem := selection.elements[0]
	bindings := map[*check.Symbol]bool{sym: true}
	names := map[string]bool{sym.Name: true}
	usesBinding := func(e parse.Expr) bool {
		id, ok := e.(*parse.IdentExpr)
		return ok && bindings[b.cr.Refs[id]]
	}
	var consumers []parse.Node
	uses := 0
	walk(b.fd.Body, func(n parse.Node) bool {
		switch x := n.(type) {
		case *parse.IdentExpr:
			if bindings[b.cr.Refs[x]] {
				uses++
			}
		case *parse.TypedVarDecl:
			if usesBinding(x.Init) {
				alias := b.bl.declSym(x, x.Name.Name)
				if alias != nil && !alias.Mutable && !b.cr.ReassignedLocals[x] && check.IsIterableContract(b.cr, alias.Type) &&
					len(alias.Type.Params) == 1 && check.SameStaticType(alias.Type.Params[0], elem) {
					bindings[alias], names[alias.Name] = true, true
					consumers = append(consumers, x)
				}
			}
		case *parse.ForStmt:
			if usesBinding(x.Iter) && len(x.Vars()) == 1 && x.Step == nil {
				consumers = append(consumers, x)
			}
		case *parse.IndexExpr:
			if x.Via == "at" && usesBinding(x.Index) && b.atViewElement(x) != nil {
				consumers = append(consumers, x)
			}
		case *parse.CallExpr:
			expr, operation := b.yieldMeasure(x, b.calleeSym(x))
			if usesBinding(expr) && measuresYieldElement(operation, elem) {
				consumers = append(consumers, x)
			} else if len(x.Args) == 1 && usesBinding(x.Args[0].Value) {
				if fd, _, _, _, param := b.directYieldEndpoint(x); fd != nil && check.SameStaticType(param, elem) {
					consumers = append(consumers, x)
				}
			}
		case *parse.NestedFuncStmt:
			for _, name := range b.bl.captures[x.Decl] {
				if names[name] {
					uses++
				}
			}
			return false
		}
		return true
	})
	if uses != len(consumers) {
		return false
	}
	source := b.prepareYieldSelection(selection)
	if b.yieldSources == nil {
		b.yieldSources = map[parse.Node]yieldLoopSource{}
	}
	for _, consumer := range consumers {
		b.yieldSources[consumer] = source
	}
	return true
}

// consumeYieldLoop lowers a directly consumed generator into the loop's CFG.
// Each yield transfers control to the loop body, whose next edge resumes the
// producer at that yield. An exit or return never takes that edge.
func (b *fbuild) consumeYieldLoop(st *parse.ForStmt, body func([]parse.Ident, []Kind, []int)) bool {
	if st.Step != nil {
		return false
	}
	source, deferred := b.yieldSources[st]
	if !deferred {
		scope := yieldPlainScope
		if b.yieldConsumer != nil {
			// The enclosing producer can yield from its loop body. Keep
			// the inner producer's panic handler out of that unwind path.
			scope = yieldResourceScope
		}
		selection := b.selectYieldSource(st.Iter, scope)
		if selection.producer == nil || len(st.Vars()) != len(selection.elements) {
			return false
		}
		source = b.prepareYieldSelection(selection)
		if b.bl.CheckRefinedReads && selection.factory == nil && selection.receiver == nil {
			if b.f.FusedYieldLoops == nil {
				b.f.FusedYieldLoops = map[*parse.ForStmt]*parse.FunctionDecl{}
			}
			b.f.FusedYieldLoops[st] = selection.producer
		}
	}
	b.consumePreparedYieldLoop(st, source, deferred, body)
	return true
}

func (b *fbuild) selectYieldSource(src parse.Expr, scope yieldScope) yieldSelection {
	return b.qualifiedYieldSource(src, scope, map[*parse.FunctionDecl]bool{})
}

func (b *fbuild) qualifiedYieldSource(src parse.Expr, scope yieldScope, active map[*parse.FunctionDecl]bool) yieldSelection {
	producer, receiver, elems := b.qualifiedLoopProducer(src, active, scope)
	if producer != nil {
		return yieldSelection{origin: src, producer: producer, receiver: receiver, elements: elems}
	}
	call, ok := src.(*parse.CallExpr)
	if !ok {
		return yieldSelection{}
	}
	factory, next, typ := b.directYieldWrapper(call)
	if factory == nil || active[factory] || !check.IsIterableContract(b.cr, typ.Returns[0]) {
		return yieldSelection{}
	}
	passThrough := false
	if id, identifier := next.(*parse.IdentExpr); identifier && len(factory.Params) == 1 &&
		id.Name.Name == factory.Params[0].Name.Name && check.IsIterableContract(b.cr, typ.Params[0]) {
		// A single returned Iterable parameter forwards the same capture.
		next, passThrough = call.Args[0].Value, true
	} else {
		for _, param := range typ.Params {
			if !yieldLoopValue(param) {
				return yieldSelection{}
			}
		}
	}
	if !passThrough {
		active[factory] = true
		defer delete(active, factory)
	}
	selection := b.qualifiedYieldSource(next, scope, active)
	result := typ.Returns[0]
	if selection.producer == nil || selection.receiver != nil || len(selection.elements) != 1 || len(result.Params) != 1 ||
		!check.SameStaticType(result.Params[0], selection.elements[0]) {
		return yieldSelection{}
	}
	if passThrough && (len(typ.Params[0].Params) != 1 || !check.SameStaticType(typ.Params[0].Params[0], selection.elements[0])) {
		return yieldSelection{}
	}
	return yieldSelection{origin: src, producer: selection.producer, factory: factory, elements: selection.elements, next: &selection, passThrough: passThrough}
}

func (b *fbuild) directYieldWrapper(call *parse.CallExpr) (*parse.FunctionDecl, parse.Expr, *check.TypeInfo) {
	if _, direct := call.Func.(*parse.IdentExpr); !direct || len(call.TypeArgs) != 0 || len(call.ArgSource) != 0 {
		return nil, nil, nil
	}
	fd := b.calleeDecl(call)
	if fd == nil || fd == b.fd || fd.Yields || fd.Body == nil || len(fd.Body.Stmts) != 1 ||
		len(fd.Locals) != 0 || b.bl.nestedOf[fd] != nil || len(fd.Params) != len(call.Args) {
		return nil, nil, nil
	}
	sym := b.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Params) != len(call.Args) || len(sym.Type.Returns) != 1 {
		return nil, nil, nil
	}
	for i, param := range fd.Params {
		arg := call.Args[i]
		if param.Mutable || param.From || arg.Mutable || arg.From || arg.Name.Name != "" {
			return nil, nil, nil
		}
	}
	for _, clause := range append(slices.Clone(fd.Requires), fd.Ensures...) {
		if _, none := clause.(*parse.NoneLit); !none {
			return nil, nil, nil
		}
	}
	returned, ok := fd.Body.Stmts[0].(*parse.ReturnStmt)
	if !ok || len(returned.Values) != 1 {
		return nil, nil, nil
	}
	return fd, returned.Values[0], sym.Type
}

func (b *fbuild) prepareYieldSelection(selection yieldSelection) yieldLoopSource {
	source := b.prepareYieldCaptures(selection)
	if selection.factory != nil {
		source.created = &InlineCall{Decl: selection.producer, At: selection.origin, Parent: b.inline}
		b.recordYieldArguments(source.created, source.params)
	}
	return source
}

func (b *fbuild) prepareYieldCaptures(selection yieldSelection) yieldLoopSource {
	if selection.factory == nil {
		return b.prepareYieldSource(selection.origin, selection.producer, selection.receiver, selection.elements)
	}
	if selection.passThrough {
		return b.prepareYieldCaptures(*selection.next)
	}
	// Each factory is active during capture. Its frame is gone when the
	// resulting producer eventually starts.
	factory := b.prepareYieldSource(selection.origin, selection.factory, nil, nil)
	vars, borrows, inline, copy := b.vars, b.borParams, b.inline, b.scopeCopy
	b.vars, b.borParams, b.inline, b.scopeCopy = factory.params, nil, factory.created, nil
	source := b.prepareYieldCaptures(*selection.next)
	b.vars, b.borParams, b.inline, b.scopeCopy = vars, borrows, inline, copy
	return source
}

func (b *fbuild) consumePreparedYieldLoop(st *parse.ForStmt, source yieldLoopSource, deferred bool, body func([]parse.Ident, []Kind, []int)) {
	names := st.Vars()
	producerVars := maps.Clone(source.params)
	checkInvariants := func() {
		for _, inv := range st.Invariants {
			c := b.expr(inv)
			b.op(CCheck, "invariant", inv, true, nil, Arg{c, Val})
		}
	}
	callerVars, callerBorrows := b.vars, b.borParams
	checkInvariants()
	callerScopes, callerLoops, callerYield, callerInline := b.scopes, b.loops, b.yieldConsumer, b.inline
	callerCopy := b.scopeCopy
	callerWiths, callerTries := len(b.withs), len(b.tries)
	restoreCaller := func() {
		b.vars, b.scopes, b.loops, b.borParams, b.yieldConsumer, b.inline =
			callerVars, callerScopes, callerLoops, callerBorrows, callerYield, callerInline
		b.scopeCopy = callerCopy
	}
	exit := b.block("for.yield.exit")
	kinds := make([]Kind, len(source.elements))
	for i, elem := range source.elements {
		kinds[i] = b.kind(elem, "yield-value")
	}
	newItems := func() []int {
		items := make([]int, len(kinds))
		for i, kind := range kinds {
			items[i] = b.f.NewVar("", kind)
		}
		return items
	}
	bindItems := func(items, values []int, at parse.Node) {
		for i, item := range items {
			b.bindYieldValue(item, values[i], at, source.elements[i])
		}
	}
	emitBody := func(items []int, next int) {
		b.pushScope()
		b.loops = append(b.loops, loopCtx{
			label: st.Label.Name, cont: next, exit: exit,
			depth: len(b.scopes), withs: len(b.withs), suspendedWiths: len(b.withs) - callerWiths,
		})
		body(names, kinds, items)
		b.loops = b.loops[:len(b.loops)-1]
		b.popScope()
		if !b.isDone() {
			b.gotoB(next)
		}
		b.at(next)
		b.op(CPrim, "preempt", st, true, nil)
		checkInvariants()
	}
	indexType := &check.TypeInfo{Kind: check.TkIntegral}
	var consume, resumeIndex int
	var items, resumes []int
	b.vars, b.scopes, b.loops, b.borParams = producerVars, nil, nil, nil
	b.scopeCopy = nil
	b.inline = source.created
	if deferred {
		b.inline = &InlineCall{Decl: source.producer, At: st.Iter, Parent: callerInline}
		b.recordYieldArguments(b.inline, source.params)
	}
	b.yieldConsumer = func(yield parse.Node, values []int) {
		if len(b.withs) > callerWiths {
			// A scoped yield shares the producer's unwind context with
			// this consumer step. Cancelling uses the ordinary cleanup edges.
			items := newItems()
			bindItems(items, values, yield)
			next := b.block("for.yield.next")
			vars, scopes, loops, borrows, consumer, inline := b.vars, b.scopes, b.loops, b.borParams, b.yieldConsumer, b.inline
			copy, tries, withs := b.scopeCopy, b.tries, b.withs
			restoreCaller()
			separateUnwind := b.useConsumerUnwind(callerWiths, callerTries)
			b.scopeCopy = &ScopeCopy{Span: st.Body.Span, Parent: callerCopy}
			emitBody(items, next)
			b.vars, b.scopes, b.loops, b.borParams, b.yieldConsumer, b.inline = vars, scopes, loops, borrows, consumer, inline
			b.scopeCopy, b.tries, b.withs = copy, tries, withs
			if separateUnwind {
				resume := b.block("for.yield.resume")
				b.gotoB(resume)
				b.at(resume)
			}
			return
		}
		if len(resumes) == 0 {
			consume = b.block("for.yield.body")
			items, resumeIndex = newItems(), b.f.NewVar("", Raw)
		}
		bindItems(items, values, yield)
		idx := b.f.NewVar("", Raw)
		b.add(&Instr{Op: IConst, T: []int{idx}, Src: yield,
			Word: int64(len(resumes)), HasWord: true, WordType: indexType})
		b.bind(resumeIndex, idx, yield)
		resume := b.block("for.yield.resume")
		resumes = append(resumes, resume)
		b.gotoB(consume)
		b.at(resume)
	}
	b.stmts(source.producer.Body)
	if !b.isDone() {
		b.gotoB(exit)
	}
	restoreCaller()
	if len(resumes) > 0 {
		next := b.block("for.yield.next")
		b.at(consume)
		emitBody(items, next)
		b.setTerm(Term{Tag: TSwitch, X: resumeIndex, To: resumes, Src: st})
	}
	b.at(exit)
}

// useConsumerUnwind detaches producer handlers from consumer panic edges.
// When a handler encloses a suspended resource, the consumer needs a
// separate cleanup path that rethrows directly toward the caller.
func (b *fbuild) useConsumerUnwind(callerWiths, callerTries int) bool {
	unwindDepth := b.withs[len(b.withs)-1].tries + 1
	if unwindDepth == callerTries+len(b.withs)-callerWiths {
		b.tries = b.tries[:unwindDepth:unwindDepth]
		return false
	}
	entry := b.block("for.yield.consumer")
	b.gotoB(entry)
	inline, copy := b.inline, b.scopeCopy
	b.tries = slices.Clone(b.tries[:callerTries])
	b.withs = slices.Clone(b.withs)
	for i := callerWiths; i < len(b.withs); i++ {
		w := &b.withs[i]
		w.tries = len(b.tries)
		ctx := tryCtx{pv: b.f.NewVar("panic.cancel", b.f.PanicKind), handler: b.block("for.yield.cancel")}
		b.inline, b.scopeCopy = w.inline, w.scopeCopy
		b.at(ctx.handler)
		w.cancel(ctx.pv)
		b.tries = append(b.tries, ctx)
	}
	b.inline, b.scopeCopy = inline, copy
	b.at(entry)
	return true
}

func (b *fbuild) prepareYieldSource(src parse.Expr, producer *parse.FunctionDecl, receiver parse.Expr, elems []*check.TypeInfo) yieldLoopSource {
	params := make(map[string]int, len(producer.Params))
	if receiver != nil {
		v := b.expr(receiver)
		snapshot := b.f.NewVar("", b.f.Vars[v].Kind)
		b.bind(snapshot, v, receiver)
		params[producer.Params[0].Name.Name] = snapshot
	} else {
		call := src.(*parse.CallExpr)
		args := make([]int, len(call.Args))
		for i, arg := range call.Args {
			args[i] = b.expr(arg.Value)
		}
		for i, param := range producer.Params {
			ti := b.cr.Symbols[producer].Type.Params[i]
			slot := b.f.NewVar("", b.kind(ti, "yield-parameter"))
			b.bindYieldValue(slot, args[i], call.Args[i].Value, ti)
			params[param.Name.Name] = slot
		}
	}
	callerVars, callerBorrows, callerInline := b.vars, b.borParams, b.inline
	callerCopy := b.scopeCopy
	b.vars, b.borParams = params, nil
	b.inline = &InlineCall{Decl: producer, At: src, Parent: callerInline}
	b.scopeCopy = nil
	b.recordYieldArguments(b.inline, params)
	for _, req := range producer.Requires {
		if _, none := req.(*parse.NoneLit); none {
			continue
		}
		c := b.expr(req)
		b.op(CCheck, "yield-require:"+producer.Name.Name, req, true, nil, Arg{c, Val})
	}
	created := b.inline
	b.vars, b.borParams = callerVars, callerBorrows
	b.inline, b.scopeCopy = callerInline, callerCopy
	return yieldLoopSource{producer: producer, elements: elems, params: params, created: created}
}

func (b *fbuild) bindYieldValue(dst, src int, at parse.Node, ti *check.TypeInfo) {
	pv, pb := b.raiseTarget()
	b.add(&Instr{
		Op: IOp, Class: CPrim, What: "yield-binding", Src: at,
		T: []int{dst}, Args: []Arg{{src, Val}}, BindType: ti,
		Raise: true, PV: pv, PB: pb,
	})
}

func (b *fbuild) qualifiedLoopProducer(src parse.Expr, active map[*parse.FunctionDecl]bool, scope yieldScope) (*parse.FunctionDecl, parse.Expr, []*check.TypeInfo) {
	var sym *check.Symbol
	var receiver parse.Expr
	if call, ok := src.(*parse.CallExpr); ok && len(call.TypeArgs) == 0 && len(call.ArgSource) == 0 {
		if _, direct := call.Func.(*parse.IdentExpr); direct {
			if fd := b.calleeDecl(call); fd != nil && fd.Yields {
				sym = b.cr.Symbols[fd]
			}
		}
	}
	if sym == nil {
		ti := b.typeOf(src)
		if ti == nil || ti.Kind != check.TkClass || len(ti.Params) != 0 ||
			b.classIterElem(ti) != nil || check.HoldsChannelEnd(b.cr, ti) ||
			b.bl.U.Linear(b.kind(ti, "yield-receiver")) {
			return nil, nil, nil
		}
		sym, receiver = check.IterableClassIterator(b.cr, ti), src
	}
	if sym == nil || sym.Kind != check.SymFunction || sym.Type == nil || len(sym.Type.Returns) == 0 ||
		receiver != nil && len(sym.Type.Returns) != 1 {
		return nil, nil, nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd == b.fd || active[fd] || !fd.Yields || fd.Body == nil || b.cr.Scopes[fd.Body] == nil ||
		b.bl.nestedOf[fd] != nil || len(fd.Locals) != 0 {
		return nil, nil, nil
	}
	if receiver == nil {
		call := src.(*parse.CallExpr)
		if len(call.Args) != len(fd.Params) || len(sym.Type.Params) != len(fd.Params) {
			return nil, nil, nil
		}
		for i, p := range fd.Params {
			arg := call.Args[i]
			if p.Mutable || p.From || arg.Name.Name != "" || arg.Mutable || arg.From || !yieldLoopValue(sym.Type.Params[i]) {
				return nil, nil, nil
			}
		}
	}
	if receiver != nil && (len(fd.Params) != 1 || fd.Params[0].Mutable || fd.Params[0].From) {
		return nil, nil, nil
	}
	for _, clause := range fd.Requires {
		if !b.yieldLoopRequire(clause) {
			return nil, nil, nil
		}
	}
	for _, clause := range fd.Ensures {
		if _, none := clause.(*parse.NoneLit); !none {
			return nil, nil, nil
		}
	}
	elems := sym.Type.Returns
	for _, elem := range elems {
		if !yieldLoopValue(elem) {
			return nil, nil, nil
		}
	}
	active[fd] = true
	qualified := b.yieldLoopBlock(fd.Body, active, scope)
	delete(active, fd)
	if !qualified {
		return nil, nil, nil
	}
	return fd, receiver, elems
}

func (b *fbuild) delegateYieldSource(st *parse.YieldFromStmt) bool {
	selection := b.selectYieldSource(st.Iter, yieldPlainScope)
	if selection.producer == nil || len(selection.elements) != 1 {
		return false
	}
	source := b.prepareYieldSelection(selection)
	vars, scopes, loops, borrows := b.vars, b.scopes, b.loops, b.borParams
	consumer, inline, copy := b.yieldConsumer, b.inline, b.scopeCopy
	b.vars, b.scopes, b.loops, b.borParams = source.params, nil, nil, nil
	b.inline, b.scopeCopy = source.created, nil
	b.yieldConsumer = func(at parse.Node, values []int) {
		elem := source.elements[0]
		item := b.f.NewVar("", b.kind(elem, "yield-value"))
		b.bindYieldValue(item, values[0], at, elem)
		inner := b.inline
		b.inline = inline
		consumer(st, []int{item})
		b.inline = inner
	}
	b.stmts(source.producer.Body)
	b.vars, b.scopes, b.loops, b.borParams = vars, scopes, loops, borrows
	b.yieldConsumer, b.inline, b.scopeCopy = consumer, inline, copy
	return true
}

func (b *fbuild) yieldLoopRequire(clause parse.Expr) bool {
	switch x := clause.(type) {
	case *parse.NoneLit, *parse.BoolLit, *parse.IntLiteral:
		return true
	case *parse.IdentExpr:
		return yieldLoopScalar(b.typeOf(x))
	case *parse.CallExpr:
		source, operation := b.yieldMeasure(x, b.calleeSym(x))
		name, direct := source.(*parse.IdentExpr)
		if operation != "count" || !direct {
			return false
		}
		typeInfo := check.AsList(b.typeOf(name))
		return typeInfo != nil && (typeInfo.Kind == check.TkSequence || typeInfo.Kind == check.TkSet) && yieldLoopValue(typeInfo)
	case *parse.UnaryExpr:
		return x.Op == scan.KW_NOT && b.yieldLoopRequire(x.X)
	case *parse.BinaryExpr:
		switch x.Op {
		case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.LTEQ, scan.GT, scan.GTEQ, scan.KW_AND, scan.KW_OR, scan.KW_XOR:
			return b.yieldLoopRequire(x.Left) && b.yieldLoopRequire(x.Right)
		}
	}
	return false
}

func yieldLoopValue(ti *check.TypeInfo) bool {
	if yieldLoopScalar(ti) {
		return true
	}
	ti = check.AsList(ti)
	if ti == nil || check.IsBounded(ti) {
		return false
	}
	return check.IsText(ti) ||
		(ti.Kind == check.TkSequence || ti.Kind == check.TkSet) && yieldLoopScalar(elemOf(ti))
}

func yieldLoopScalar(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case check.TkBoolean, check.TkByte:
		return true
	case check.TkRange:
		return ti.Named && ti.BoundsExact
	}
	return false
}

// Scalar bindings and qualified counted values use the combined CFG's
// liveness and release edges.
func (b *fbuild) yieldLoopBlock(block *parse.Block, active map[*parse.FunctionDecl]bool, scope yieldScope) bool {
	if block == nil {
		return true
	}
	for _, s := range block.Stmts {
		switch st := s.(type) {
		case *parse.YieldStmt:
		case *parse.YieldFromStmt:
			if !b.qualifiesYieldFrom(st.Iter, active, scope) {
				return false
			}
		case *parse.TypedVarDecl:
			if !yieldLoopValue(b.declType(st, st.Typ)) {
				return false
			}
		case *parse.MutableVarDecl:
			if !yieldLoopValue(b.declType(st, st.Typ)) {
				return false
			}
		case *parse.NameBindStmt:
			if !b.yieldLoopAssignment(st.LHS) {
				return false
			}
		case *parse.CompoundAssignStmt:
			if !b.yieldLoopAssignment(st.LHS) {
				return false
			}
		case *parse.IfStmt:
			if !b.yieldLoopBlock(st.Then, active, scope) || !b.yieldLoopBlock(st.Else, active, scope) {
				return false
			}
			for _, arm := range st.Elsifs {
				if !b.yieldLoopBlock(arm.Body, active, scope) {
					return false
				}
			}
		case *parse.WhileStmt:
			if !b.yieldLoopBlock(st.Body, active, scope) {
				return false
			}
		case *parse.CaseStmt:
			if !b.qualifiesYieldCase(st, active, scope) {
				return false
			}
		case *parse.ForStmt:
			if len(st.Vars()) != 1 || st.Step != nil || !b.qualifiesYieldLoop(st.Iter, active, scope) ||
				!b.yieldLoopBlock(st.Body, active, scope) {
				return false
			}
		case *parse.WithStmt:
			if yieldLoopRegion(st) {
				continue
			}
			if scope == yieldInnerLoopScope || st.Handler != nil || st.Fail != nil ||
				!b.yieldLoopBlock(st.Body, active, yieldResourceScope) {
				return false
			}
			for _, binding := range st.Bindings {
				if binding.Pack != nil || check.HoldsChannelEnd(b.cr, b.typeOf(binding.Init)) {
					return false
				}
			}
		case *parse.TryStmt:
			if yieldLoopRegion(st) {
				continue
			}
			// A scoped suspension has separate producer and consumer unwind
			// paths when a try surrounds the resource.
			if scope == yieldInnerLoopScope ||
				!b.qualifiesYieldHandler(st, active) ||
				!b.yieldLoopBlock(st.Body, active, yieldTryScope) {
				return false
			}
		case *parse.AssertStmt, *parse.PanicStmt, *parse.ExitWhenStmt, *parse.NextWhenStmt, *parse.ExprStmt:
		default:
			return false
		}
	}
	return true
}

func (b *fbuild) qualifiesYieldHandler(st *parse.TryStmt, active map[*parse.FunctionDecl]bool) bool {
	if st.HandlerCase != nil {
		return b.qualifiesYieldCase(st.HandlerCase, active, yieldTryScope)
	}
	return st.Handler == nil || yieldLoopRegion(st.Handler) || b.yieldLoopBlock(st.Handler, active, yieldTryScope)
}

func (b *fbuild) qualifiesYieldCase(st *parse.CaseStmt, active map[*parse.FunctionDecl]bool, scope yieldScope) bool {
	for _, arm := range st.Whens {
		if !yieldLoopRegion(arm.Body) && !b.yieldLoopBlock(arm.Body, active, scope) {
			return false
		}
	}
	return true
}

func (b *fbuild) qualifiesYieldLoop(src parse.Expr, active map[*parse.FunctionDecl]bool, scope yieldScope) bool {
	if (scope == yieldPlainScope || scope == yieldResourceScope) && b.yieldLoopDelegation(src) {
		return true
	}
	return b.qualifiesYieldFrom(src, active, yieldInnerLoopScope)
}

func (b *fbuild) qualifiesYieldFrom(src parse.Expr, active map[*parse.FunctionDecl]bool, scope yieldScope) bool {
	if call, ok := src.(*parse.CallExpr); ok {
		if decl := b.calleeDecl(call); decl != nil && decl.Yields {
			producer, _, elems := b.qualifiedLoopProducer(src, active, scope)
			return producer != nil && len(elems) == 1
		}
	}
	if b.yieldLoopDelegation(src) {
		return true
	}
	selection := b.qualifiedYieldSource(src, scope, active)
	return selection.producer != nil && len(selection.elements) == 1
}

// Resource and panic scopes that close before a yield use their normal
// cleanup and handler edges in the producer.
func yieldLoopRegion(st parse.Node) bool {
	qualified := true
	walk(st, func(n parse.Node) bool {
		switch n.(type) {
		case *parse.YieldStmt, *parse.YieldFromStmt, *parse.ReturnStmt, *parse.NestedFuncStmt:
			qualified = false
		}
		return qualified
	})
	return qualified
}

func (b *fbuild) yieldLoopDelegation(src parse.Expr) bool {
	if elem := check.RangeValueElem(b.cr, src); elem != nil {
		return yieldLoopScalar(elem)
	}
	ti := check.AsList(b.typeOf(src))
	if ti == nil || check.IsBounded(ti) {
		return false
	}
	switch ti.Kind {
	case check.TkSequence, check.TkSet:
		return yieldLoopValue(elemOf(ti))
	}
	return false
}

func (b *fbuild) yieldLoopAssignment(lhs parse.Expr) bool {
	_, local := lhs.(*parse.IdentExpr)
	return local && yieldLoopValue(b.typeOf(lhs))
}
