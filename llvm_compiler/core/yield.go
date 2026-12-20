package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// Yield functions in the run mode (findings #1395, #1396; spec R-11-YIELD-1, R-11-YIELD-12).
//
// A yield function is a coroutine: each `next` runs its body to the next `yield` and no
// further. The core has no coroutine, but a yield function is pure (an impure one is
// rejected), so its k-th element is a function of its arguments and k alone: the body run
// from its start up to the k-th `yield`. The translation of `gen(params) yield E` is the
// core function `gen(params, y'k) return @E`:
//
//	y'n: Integral = 0
//	...                                  # the body, a `yield e` being
//	y'n = y'n + 1                        #   count the yields reached,
//	if y'n == y'k return some(e)         #   and deliver the k-th
//	...
//	return NONE                          # the body ended: no k-th element
//
// A resumption after the k-th element is the run to the (k+1)-th, so the laziness of
// R-11-YIELD-12 is kept exactly: an infinite generator, an element the consumer never
// requests and the order of panics are those of the coroutine; only the time is
// quadratic. A `for` over a call of a yield function runs `gen(args, k)` for k = 1, 2, ...
// until NONE; a call whose result is bound as a List (R-11-YIELD_EAGER-4, the target type
// directs the collect) is `gen'all(args)`, the same loop appending each element. A
// multi-value yield (R-11-YIELD-2) delivers a record `Yield'gen(f1, ...)`.
//
// Outside these two positions (and `yield from`, a loop in the body) a yield call is not
// translated: a yield call whose iterable argument is itself a yield call would run the
// inner generator ahead of the outer one, so it is rejected (its defined outcome is the
// E_CORE_UNSUPPORTED diagnostic), as is an impure yield function, whose effects the
// re-execution would repeat (§11.8.5).

// yieldIndexTy is the private ordinal used to replay a producer. Unlike a
// materialized collection's length, it has no fixed upper bound.
var yieldIndexTy = tyIntegral

const (
	yieldCount  = "yield__n"
	yieldTarget = "yield__k"
)

// yieldCtx is the yield function being translated.
type yieldCtx struct {
	types      []*check.TypeInfo // the yielded value types
	rec        string            // the element record of a multi-value yield, else ""
	first      *parse.YieldStmt  // an unconditional first statement, when present
	firstValue T
}

// yieldCall is what a call of a yield function translates to before its consumer is known.
type yieldCall struct {
	core     string
	args     []T
	fd       *parse.FunctionDecl
	elem     T    // the core element type (a record for a multi-value yield)
	fieldTys []T  // the field types of a multi-value element, else nil
	snapshot bool // the consumer binds every argument before advancing the cursor
}

// paramName is the name of a core parameter term.
func paramName(p T) string { return p.(map[string]T)["name"].(string) }

// yieldElem is the core element type of the yield function being translated.
func (t *translator) yieldElem(y *yieldCtx, at parse.Node) T {
	if len(y.types) == 1 {
		return t.ty(y.types[0], at)
	}
	names := make([]string, len(y.types))
	tys := make([]T, len(y.types))
	for i, ty := range y.types {
		names[i] = fmt.Sprintf("f%d", i+1)
		tys[i] = t.ty(ty, at)
	}
	return tyRecord(y.rec, names, tys)
}

// startYield prepares the translation of the yield function fd of type fty; ok is false
// when it is not translated (a diagnostic was reported).
func (t *translator) startYield(fd *parse.FunctionDecl, fty *check.TypeInfo) bool {
	if fty.FnImpure {
		t.unsupported(fd, "an impure yield function %s (a re-execution would repeat its effects, §11.8.5)", fd.Name.Name)
		return false
	}
	if len(fty.Returns) == 0 {
		t.unsupported(fd, "yield function %s with no yielded type", fd.Name.Name)
		return false
	}
	for _, r := range fty.Returns {
		if r != nil && r.Kind == check.TkRef {
			// The outer option represents exhaustion. The scalar element has its own option.
			if payload := typeArg(r, r.Elem, 0); payload != nil && isScalarRefPayload(payload) {
				continue
			}
			t.unsupported(fd, "yield function %s of optional non-scalar elements", fd.Name.Name)
			return false
		}
	}
	y := &yieldCtx{types: fty.Returns, first: firstYield(fd)}
	if len(fty.Returns) > 1 {
		y.rec = "Yield'" + fd.Name.Name
	}
	t.yield = y
	return true
}

// yieldStmt translates `yield a, b`: count it and deliver it when it is the one asked for.
func (t *translator) yieldStmt(x *parse.YieldStmt) []T {
	y := t.yield
	vals := append([]parse.Expr{x.Value}, x.More...)
	if len(vals) != len(y.types) {
		t.unsupported(x, "a `yield` of %d values in a function yielding %d", len(vals), len(y.types))
		return nil
	}
	es := make([]T, len(vals))
	for i, v := range vals {
		es[i] = t.promoteOptionalScalar(y.types[i], v)
		if es[i] == nil {
			es[i] = t.exprAs(v, y.types[i])
		}
	}
	var elem T = es[0]
	if len(es) > 1 {
		names := make([]string, len(es))
		for i := range es {
			names[i] = fmt.Sprintf("f%d", i+1)
		}
		elem = eRecord(y.rec, names, es)
	}
	if x == y.first {
		y.firstValue = elem
	}
	return t.deliver(elem)
}

// deliver counts one yield and returns `some(elem)` when it is the one asked for.
func (t *translator) deliver(elem T) []T {
	one := eVal(valInt(big.NewInt(1)))
	return []T{
		sAssign(yieldCount, ePrim("add", eVar(yieldCount), one)),
		sCond(ePrim("eq", eVar(yieldCount), eVar(yieldTarget)), []T{sRet(promoted(elem))}, nil),
	}
}

// yieldFrom translates `yield from xs`: each element of xs delivered in turn.
func (t *translator) yieldFrom(x *parse.YieldFromStmt) []T {
	y := t.yield
	if len(y.types) != 1 {
		t.unsupported(x, "`yield from` in a multi-value yield function")
		return nil
	}
	it := t.typeOf(x.Iter)
	if c, ok := x.Iter.(*parse.CallExpr); ok && t.isYieldCall(c) {
		var yc yieldCall
		if !t.probeYield(c, &yc) {
			return nil
		}
		return t.yieldLoop(x, &yc, nil, func(v string) []T { return t.deliver(eVar(v)) })
	}
	if it == nil || (it.Kind != check.TkSequence && it.Kind != check.TkSet) {
		t.unsupported(x, "`yield from` of anything but a List, a Set, a String or a yield call")
		return nil
	}
	t.fresh++
	src := fmt.Sprintf("yf__%d", t.fresh)
	et := t.ty(typeArg(it, it.Elem, 0), x)
	v := fmt.Sprintf("yfe__%d", t.fresh)
	body := t.eachOf(src, et, v, t.deliver(eVar(v)))
	return append([]T{sDecl(src, t.ty(it, x), t.expr(x.Iter))}, body...)
}

// isYieldCall: c calls a yield function.
func (t *translator) isYieldCall(c *parse.CallExpr) bool {
	if t.proof {
		return false
	}
	cc := t.asFunctionCall(c)
	sym, _ := t.calleeSym(cc)
	if sym == nil || sym.Kind != check.SymFunction {
		return false
	}
	fd := declFn(sym)
	return fd != nil && fd.Yields
}

// probeYield translates the call c of a yield function into its parts.
func (t *translator) probeYield(c *parse.CallExpr, out *yieldCall) bool {
	t.yieldProbe = out
	t.yieldHit = false
	t.expr(c)
	t.yieldProbe = nil
	if !t.yieldHit {
		return false
	}
	return true
}

// yieldLoop: for each element of the yield call yc (k = 1, 2, ... until NONE), bind it to
// the variable binder and run the statements body(binder) returns, `exit` ending the loop.
// An argument that reads an impure value is not translated (it would be evaluated again
// at each element).
func (t *translator) yieldLoop(at parse.Node, yc *yieldCall, elemTy T, body func(v string) []T) []T {
	if elemTy == nil {
		elemTy = yc.elem
	}
	return t.yieldCursorLoop(elemTy, 0, yc.next, body)
}

func (yc yieldCall) next(k T) T {
	return eCall(yc.core, append(append([]T(nil), yc.args...), k))
}

func (t *translator) yieldCursorLoop(elemTy T, skip int64, next func(T) T, body func(string) []T) []T {
	t.fresh++
	n := t.fresh
	k, item, v := fmt.Sprintf("yk__%d", n), fmt.Sprintf("yitem__%d", n), fmt.Sprintf("yv__%d", n)
	one := eVal(valInt(big.NewInt(1)))
	loop := sWhile(eVal(valBool(true)), nil, []T{
		sAssign(k, ePrim("add", eVar(k), one)),
		sDecl(item, tyOpt(elemTy), next(eVar(k))),
		sCase(eVar(item), []T{patNone, patSome(v)}, [][]T{{sExit}, body(v)}),
	})
	return []T{sDecl(k, yieldIndexTy, eVal(valInt(big.NewInt(skip)))), loop}
}

func yieldTerminalCall(c *parse.CallExpr) (string, *parse.CallExpr) {
	switch f := c.Func.(type) {
	case *parse.MemberExpr:
		if len(c.Args) == 0 && (f.Member.Name == "first" || f.Member.Name == "last" || f.Member.Name == "count") {
			receiver, _ := f.Object.(*parse.CallExpr)
			return f.Member.Name, receiver
		}
	case *parse.IdentExpr:
		if f.Name.Name == "count" && len(c.Args) == 1 {
			receiver, _ := c.Args[0].Value.(*parse.CallExpr)
			return f.Name.Name, receiver
		}
	}
	return "", nil
}

// yieldTerminal uses the cursor directly for the unresolved first and last
// methods and the compiler's one-argument count terminal on a direct yield call.
func (t *translator) yieldTerminal(c *parse.CallExpr) (T, bool) {
	if t.proof || len(c.TypeArgs) != 0 || t.cr.ForeignMethods[c] != nil {
		return nil, false
	}
	terminal, receiver := yieldTerminalCall(c)
	if receiver == nil || !t.isYieldCall(receiver) || t.holdsReleasable(t.typeOf(c)) {
		return nil, false
	}
	if terminal != "count" && (t.cr.MethodOverload[c] != nil || t.cr.CoreMethodOverload[c] != nil || t.cr.Overload[c] != nil) ||
		terminal == "count" && !t.queryOrderBuiltin(c) {
		return nil, false
	}
	source := t.asFunctionCall(receiver)
	sym, _ := t.calleeSym(source)
	fd := declFn(sym)
	if sym.Type == nil || len(sym.Type.Params) != len(fd.Params) || t.genericRun(fd) || len(fd.Returns) != 1 {
		return nil, false
	}
	params := make([]T, len(fd.Params))
	args := make([]T, len(params))
	for i, p := range fd.Params {
		if p.Mutable || t.holdsReleasable(sym.Type.Params[i]) {
			return nil, false
		}
		name := fmt.Sprintf("yterminal__arg__%d", i+1)
		params[i] = param(name, t.ty(sym.Type.Params[i], c), false)
		args[i] = eVar(name)
	}
	var yc yieldCall
	if !t.probeYield(receiver, &yc) {
		return bad, true
	}
	if len(yc.args) != len(params) || yc.elem == nil {
		t.unsupported(c, "%s on a yield call with captured arguments or an unknown element type", terminal)
		return bad, true
	}
	if terminal == "first" && firstYield(fd) != nil {
		return eCall(t.requireYieldFirst(yc.core), yc.args), true
	}
	name := yc.core + "'" + terminal
	if !t.genDone[name] {
		t.genDone[name] = true
		loop := yc
		loop.args = args
		if terminal == "count" {
			if upper, ok := t.yieldCountBound(fd); ok {
				t.gen = append(t.gen, boundedYieldCount(name, params, loop, upper))
				return eCall(name, yc.args), true
			}
			result := "ycount__result"
			value := eVar(result)
			body := []T{sDecl(result, tyRange("", big.NewInt(0), big.NewInt(1<<63-1)), eVal(valInt(big.NewInt(0))))}
			body = append(body, t.yieldLoop(c, &loop, yc.elem, func(string) []T {
				return []T{sAssign(result, ePrim("add", value, eVal(valInt(big.NewInt(1)))))}
			})...)
			t.gen = append(t.gen, fn(name, params, tyIntegral, nil, nil, append(body, sRet(value))))
			return eCall(name, yc.args), true
		}
		if terminal == "first" {
			item := eVar("yfirst__item")
			body := []T{
				sDecl("yfirst__item", tyOpt(yc.elem), loop.next(eVal(valInt(big.NewInt(1))))),
				sCase(item, []T{patNone, patSome("yfirst__value")}, [][]T{
					{sRaise("assertError")}, {sRet(eVar("yfirst__value"))},
				}),
			}
			t.gen = append(t.gen, fn(name, params, yc.elem, nil, nil, body))
			return eCall(name, yc.args), true
		}
		if firstYield(fd) != nil {
			t.gen = append(t.gen, t.nonemptyYieldLast(name, params, loop))
			return eCall(name, yc.args), true
		}
		result := "ylast__result"
		body := []T{sDecl(result, tyOpt(yc.elem), eVal(valNone))}
		body = append(body, t.yieldLoop(c, &loop, yc.elem, func(item string) []T {
			return []T{sAssign(result, promoted(eVar(item)))}
		})...)
		body = append(body, sCase(eVar(result), []T{patNone, patSome("ylast__value")}, [][]T{
			{sRaise("assertError")}, {sRet(eVar("ylast__value"))},
		}))
		t.gen = append(t.gen, fn(name, params, yc.elem, nil, nil, body))
	}
	return eCall(name, yc.args), true
}

// proofYieldTerminal keeps the producer call's argument and require
// obligations while checking what the direct terminal needs from it.
func (t *translator) proofYieldTerminal(c *parse.CallExpr) (T, bool) {
	terminal, receiver := yieldTerminalCall(c)
	if receiver == nil || len(c.TypeArgs) != 0 || t.cr.ForeignMethods[c] != nil || !t.queryOrderBuiltin(c) {
		return nil, false
	}
	sym, _ := t.calleeSym(receiver)
	if sym == nil || sym.Kind != check.SymFunction {
		return nil, false
	}
	fd := declFn(sym)
	upper, finite := t.yieldCountBound(fd)
	if terminal == "count" {
		if !finite {
			return nil, false
		}
		result := tyRange("", big.NewInt(0), big.NewInt(upper))
		return eOpaque(result, []T{t.expr(receiver)}, "count of a bounded direct yield", "", true), true
	}
	if t.cr.MethodOverload[c] != nil || t.cr.CoreMethodOverload[c] != nil || t.cr.Overload[c] != nil {
		return nil, false
	}
	nonempty := firstYield(fd) != nil
	if !nonempty && !finite {
		return nil, false
	}
	elem := t.typeOf(c)
	if elem == nil && sym.Type != nil && len(sym.Type.Returns) == 1 {
		elem = sym.Type.Returns[0]
	}
	result := t.tyOrNil(elem, c)
	if result == nil {
		return nil, false
	}
	obligation := ""
	if !nonempty {
		obligation = "AssertError: require a nonempty producer for " + terminal
	}
	return eOpaque(result, []T{t.expr(receiver)}, terminal+" of a direct yield", obligation, true), true
}

func firstYield(fd *parse.FunctionDecl) *parse.YieldStmt {
	if fd == nil || !fd.Yields || len(fd.Returns) != 1 || fd.Body == nil || len(fd.Body.Stmts) == 0 || len(fd.Locals) != 0 {
		return nil
	}
	first, _ := fd.Body.Stmts[0].(*parse.YieldStmt)
	return first
}

// rememberYieldFirst stores the already translated first value in its
// own checked producer scope. Only direct first and last requests emit it.
func (t *translator) rememberYieldFirst(core string, params []T, elem T, req []T, value T) {
	name := core + "'firstYield"
	first := fn(name, params, elem, req, nil, []T{sRet(value)})
	if t.genDone[name] {
		t.gen = append(t.gen, first)
		return
	}
	if t.yieldFirst == nil {
		t.yieldFirst = map[string]T{}
	}
	t.yieldFirst[name] = first
}

func (t *translator) requireYieldFirst(producer string) string {
	first := producer + "'firstYield"
	if !t.genDone[first] {
		t.genDone[first] = true
		if term := t.yieldFirst[first]; term != nil {
			t.gen = append(t.gen, term)
		}
	}

	return first
}

func (t *translator) nonemptyYieldLast(name string, params []T, producer yieldCall) T {
	first := t.requireYieldFirst(producer.core)
	result := "ylast__result"
	body := []T{sDecl(result, producer.elem, eCall(first, producer.args))}
	body = append(body, t.yieldCursorLoop(producer.elem, 1, producer.next, func(item string) []T {
		return []T{sAssign(result, eVar(item))}
	})...)
	return fn(name, params, producer.elem, nil, nil, append(body, sRet(eVar(result))))
}

func (t *translator) yieldCountBound(fd *parse.FunctionDecl) (int64, bool) {
	if fd == nil || !fd.Yields || len(fd.Returns) != 1 || fd.Body == nil ||
		t.fnName[fd] == "" || !t.cr.PurityOf[fd] || isGeneric(t.cr, fd) {
		return 0, false
	}
	for _, p := range fd.Params {
		if p.Mutable {
			return 0, false
		}
	}
	return finiteYieldCount(fd.Body)
}

// finiteYieldCount sums sequential yields and uses the largest branch.
// Loops and delegation need a bound of their own.
func finiteYieldCount(body *parse.Block) (int64, bool) {
	var count int64
	if body == nil {
		return count, true
	}
	for _, s := range body.Stmts {
		switch x := s.(type) {
		case *parse.YieldStmt:
			count++
		case *parse.IfStmt:
			upper, ok := finiteYieldCount(x.Then)
			if !ok {
				return 0, false
			}
			for _, branch := range x.Elsifs {
				n, ok := finiteYieldCount(branch.Body)
				if !ok {
					return 0, false
				}
				upper = max(upper, n)
			}
			n, ok := finiteYieldCount(x.Else)
			if !ok {
				return 0, false
			}
			count += max(upper, n)
		default:
			return 0, false
		}
	}
	return count, true
}

func boundedYieldCount(name string, params []T, producer yieldCall, upper int64) T {
	result := "ycount__result"
	value := eVar(result)
	one := eVal(valInt(big.NewInt(1)))
	limit := eVal(valInt(big.NewInt(upper)))
	resultTy := tyRange("", big.NewInt(0), big.NewInt(upper))
	item := "ycount__item"
	body := []T{
		sDecl(result, resultTy, eVal(valInt(big.NewInt(0)))),
		sWhile(ePrim("lt", value, limit), nil, []T{
			sDecl(item, tyOpt(producer.elem), producer.next(ePrim("add", value, one))),
			sCase(eVar(item), []T{patNone, patSome("ycount__value")}, [][]T{
				{sRet(value)},
				{sAssign(result, ePrim("add", value, one))},
			}),
		}),
		// Request exhaustion even when all possible yields were reached.
		sDecl("ycount__end", tyOpt(producer.elem), producer.next(ePrim("add", limit, one))),
		sRet(value),
	}
	return fn(name, params, resultTy, nil, nil, body)
}

// yieldFor translates `for x in gen(args)` over a call of a yield function.
func (t *translator) yieldFor(x *parse.ForStmt) ([]T, bool) {
	c, ok := x.Iter.(*parse.CallExpr)
	if !ok || !t.isYieldCall(c) {
		return nil, false
	}
	if x.Label.Name != "" || x.Step != nil {
		t.unsupported(x, "a labelled `for`, or a `step`, over a yield call")
		return nil, true
	}
	var yc yieldCall
	if !t.probeYield(c, &yc) {
		return nil, true
	}
	vars := x.Vars()
	if len(vars) != yc.arity() {
		t.unsupported(x, "a `for` with %d variables over a yield of %d values", len(vars), yc.arity())
		return nil, true
	}
	var inner []T
	out := t.yieldLoop(x, &yc, nil, func(v string) []T {
		inner = t.loopBody(x.Body, false)
		if yc.arity() == 1 {
			return append([]T{sDecl(local(vars[0].Name), yc.elem, eVar(v))}, inner...)
		}
		var pre []T
		for i, vr := range vars {
			pre = append(pre, sDecl(local(vr.Name), yc.fieldTys[i], eField(eVar(v), fmt.Sprintf("f%d", i+1))))
		}
		return append(pre, inner...)
	})
	return out, true
}

// forIterableClass consumes the class's yield method one element at a time.
// The receiver is evaluated once, before the first request to the iterator.
func (t *translator) forIterableClass(x *parse.ForStmt, it *check.TypeInfo) ([]T, bool) {
	if t.proof || it == nil || it.Kind != check.TkClass || x.Var2.Name != "" {
		return nil, false
	}
	iterator, elem := t.iterableDecl(it)
	if elem == nil {
		return nil, false
	}
	core, ok := t.callee(iterator)
	if !ok {
		return nil, false
	}
	t.fresh++
	receiver := fmt.Sprintf("iterable__%d", t.fresh)
	init := sDecl(receiver, t.ty(it, x.Iter), t.expr(x.Iter))
	if binder := t.symFor(x, x.Var.Name); binder != nil {
		// Some class iterator loops have no element type recorded for binder reads.
		if t.litCtx == nil {
			t.litCtx = map[parse.Expr]*check.TypeInfo{}
		}
		parse.Walk(x.Body, func(n parse.Node) {
			if id, ok := n.(*parse.IdentExpr); ok && t.cr.Refs[id] == binder {
				t.litCtx[id] = elem
			}
		})
	}
	yc := yieldCall{core: core, args: []T{eVar(receiver)}, elem: t.ty(elem, x)}
	body := t.yieldLoop(x, &yc, nil, func(v string) []T {
		return append([]T{sDecl(local(x.Var.Name), yc.elem, eVar(v))}, t.loopBody(x.Body, false)...)
	})
	return append([]T{init}, body...), true
}

func (yc *yieldCall) arity() int {
	if yc.fieldTys == nil {
		return 1
	}
	return len(yc.fieldTys)
}

// yieldAllFn builds `core'all(params)`: the list of every element of the yield function
// whose core function is core with the parameters params (the function's own, without the
// index), and the element type et.
func (t *translator) yieldAllFn(core string, params []T, et T) T {
	one := eVal(valInt(big.NewInt(1)))
	args := make([]T, len(params))
	for i, p := range params {
		args[i] = eVar(paramName(p))
	}
	args = append(args, eVar("yall__j"))
	body := []T{
		sDecl("yall__r", tyList(et), eVal(valList(nil))),
		sDecl("yall__j", yieldIndexTy, eVal(valInt(big.NewInt(0)))),
		sWhile(eVal(valBool(true)), nil, []T{
			sAssign("yall__j", ePrim("add", eVar("yall__j"), one)),
			sDecl("yall__e", tyOpt(et), eCall(core, args)),
			sCase(eVar("yall__e"), []T{patNone, patSome("yall__v")}, [][]T{{sExit},
				{sAssign("yall__r", ePrim("append", eVar("yall__r"), eVar("yall__v")))}}),
		}),
		sRet(eVar("yall__r")),
	}
	return fn(core+"'all", params, tyList(et), nil, nil, body)
}

// yieldCallTerm is the translation of a call of a yield function: in a position that
// consumes it (`for`, `yield from`) the parts, elsewhere the list of its elements.
func (t *translator) yieldCallTerm(core string, es []T, fd *parse.FunctionDecl, c *parse.CallExpr, probe *yieldCall) T {
	if probe != nil {
		if !probe.snapshot {
			for _, e := range es {
				if hasKey(e, "gateway") {
					t.unsupported(c, "a yield call with an argument that reaches a gateway (it would be evaluated at each element)")
					return bad
				}
			}
		}
		probe.core, probe.args, probe.fd = core, es, fd
		t.yieldHit = true
		t.fillYieldTypes(probe, fd, c)
		return eVal(valNone)
	}
	if t.yieldArgIsYield(c) {
		t.unsupported(c, "a yield call fed to another yield function (the inner generator would run ahead of the outer one, R-11-YIELD-12)")
		return bad
	}
	if len(fd.Returns) > 1 {
		t.unsupported(c, "a multi-value yield call outside a `for` (R-11-YIELD-2)")
		return bad
	}
	return eCall(core+"'all", es)
}

// yieldArgIsYield: an argument of the call c is itself a call of a yield function.
func (t *translator) yieldArgIsYield(c *parse.CallExpr) bool {
	for _, a := range c.Args {
		if ac, ok := a.Value.(*parse.CallExpr); ok && t.isYieldCall(ac) {
			return true
		}
	}
	return false
}

// fillYieldTypes records the element type(s) of the yield call c of fd in probe.
func (t *translator) fillYieldTypes(probe *yieldCall, fd *parse.FunctionDecl, c *parse.CallExpr) {
	cr := t.crOf(fd)
	var fty *check.TypeInfo
	if s := cr.Symbols[fd]; s != nil {
		fty = s.Type
	}
	if fty == nil {
		return
	}
	subst := t.subst
	if t.genericRun(fd) {
		vs := make([]parse.Expr, len(c.Args))
		for i, a := range c.Args {
			vs[i] = a.Value
		}
		if s, _, ok := t.callTypeArgs(fd, c, vs); ok {
			subst = s
		}
	}
	tys := make([]T, len(fty.Returns))
	for i, r := range fty.Returns {
		if subst != nil {
			r = check.SubstituteInstance(t.cr, r, subst)
		}
		tys[i] = t.ty(r, c)
	}
	if len(tys) == 1 {
		probe.elem = tys[0]
		return
	}
	names := make([]string, len(tys))
	for i := range tys {
		names[i] = fmt.Sprintf("f%d", i+1)
	}
	probe.elem = tyRecord("Yield'"+fd.Name.Name, names, tys)
	probe.fieldTys = tys
}

// hasKey: the term x has a node named key.
func hasKey(x T, key string) bool {
	switch v := x.(type) {
	case map[string]T:
		for k, c := range v {
			if k == key || hasKey(c, key) {
				return true
			}
		}
	case []T:
		for _, c := range v {
			if hasKey(c, key) {
				return true
			}
		}
	}
	return false
}
