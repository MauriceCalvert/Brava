package core

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// A non-owning Iterable holds either a checked yield cursor or an
// already materialized List. Each consuming loop starts afresh.
func (t *translator) yieldIterableElem(ti *check.TypeInfo) *check.TypeInfo {
	if t.proof || !check.IsIterableContract(t.cr, ti) || ti.FnImpure {
		return nil
	}
	elem := ti.Params[0]
	if elem == nil || hasTypeParam(elem, map[*check.TypeInfo]bool{}) || t.holdsReleasable(elem) {
		return nil
	}
	return elem
}

func (t *translator) yieldIterableName(elem *check.TypeInfo) string {
	return "YieldIterable(" + t.argName(elem) + ")"
}

func (t *translator) yieldIterableTy(ti, elem *check.TypeInfo, at parse.Node) T {
	cursor := ctor("fn", map[string]T{
		"params": list([]T{yieldIndexTy}), "result": tyOpt(t.ty(elem, at)),
		"impure": false, "panics": t.fnPanics(ti),
	})
	return tyUnion(t.yieldIterableName(elem), []string{"Cursor", "Values"},
		[]T{cursor, tyList(t.ty(elem, at))})
}

func (t *translator) bindYieldIterable(e parse.Expr, elem *check.TypeInfo) T {
	if value, ok := t.snapshotListQuery(e, elem); ok {
		return value
	}
	if t.yieldIterableElem(t.typeOf(e)) != nil {
		return t.expr(e)
	}
	src := check.AsList(t.typeOf(e))
	call, isCall := e.(*parse.CallExpr)
	if isCall && (src == nil || src.Kind == check.TkSequence && typeArg(src, src.Elem, 0) == nil) {
		if sym, _ := t.calleeSym(call); sym != nil && sym.Kind == check.SymType {
			if name, _ := check.BuiltinTypeName(sym.Type); name == "List" {
				// The checked Iterable element supplies the context of the List literal.
				saved, savedCall := t.hintColl, t.hintCollCall
				t.hintColl = &check.TypeInfo{Kind: check.TkSequence, Elem: elem, Params: []*check.TypeInfo{elem}}
				t.hintCollCall = call
				value := t.expr(call)
				t.hintColl, t.hintCollCall = saved, savedCall
				return eInject("Values", value)
			}
		}
	}
	if src != nil && src.Kind == check.TkSequence && !check.IsBounded(src) {
		materialized := true
		if isCall {
			sym, _ := t.calleeSym(call)
			materialized = false
			if sym != nil {
				fd := declFn(sym)
				materialized = sym.Kind == check.SymType || fd != nil && !fd.Yields
			}
		}
		if materialized {
			have, _ := Encode(t.ty(src, e))
			want, _ := Encode(tyList(t.ty(elem, e)))
			if string(have) == string(want) {
				return eInject("Values", t.expr(e))
			}
		}
	}
	if !isCall || !t.isYieldCall(call) {
		t.unsupported(e, "a value of the contract type Iterable(T) without a supported cursor or concrete List")
		return bad
	}
	var producer yieldCall
	if !t.probeYield(call, &producer) {
		return bad
	}
	if len(producer.args) != 0 || producer.elem == nil || producer.fieldTys != nil {
		t.unsupported(e, "a yield Iterable with arguments, captures or several element values")
		return bad
	}
	name := producer.core + "'cursor"
	env := "Env'" + name
	if !t.genDone[name] {
		t.genDone[name] = true
		params := []T{param("env", tyRecord(env, nil, nil), false), param("rank", yieldIndexTy, false)}
		body := []T{sRet(eCall(producer.core, []T{eVar("rank")}))}
		t.gen = append(t.gen, fn(name, params, tyOpt(producer.elem), nil, nil, body))
	}
	value := eVal(ctor("closure", map[string]T{"fn": name,
		"env": ctor("record", map[string]T{"name": env, "fields": list(nil)})}))
	return eInject("Cursor", value)
}

func (t *translator) forYieldIterable(x *parse.ForStmt, source, elem *check.TypeInfo) []T {
	if x.Var2.Name != "" {
		t.unsupported(x, "several variables over a single-result yield Iterable")
		return nil
	}
	t.fresh++
	name := fmt.Sprintf("ysource__%d", t.fresh)
	et := t.ty(elem, x)
	bind := func(v string) []T {
		return append([]T{sDecl(local(x.Var.Name), et, eVar(v))}, t.loopBody(x.Body, false)...)
	}
	return []T{
		sDecl(name, t.yieldIterableTy(source, elem, x), t.expr(x.Iter)),
		t.eachYieldIterable(source, name, et, bind),
	}
}

// eachYieldIterable starts a new traversal and consumes each item before
// advancing the source, including when the consumer may raise.
func (t *translator) eachYieldIterable(source *check.TypeInfo, name string, et T, bind func(string) []T) T {
	cursor, values, item := name+"_next", name+"_values", name+"_item"
	cursorLoop := t.yieldCursorLoop(et, 0, t.iterableNext(source, cursor), bind)
	listLoop := t.eachOf(values, et, item, bind(item))
	return sCase(eVar(name), []T{patTag("Cursor", cursor), patTag("Values", values)}, [][]T{cursorLoop, listLoop})
}

func (t *translator) gatherIterable(x *parse.IndexExpr, collection, source *check.TypeInfo) (T, bool) {
	elem := t.yieldIterableElem(source)
	var call *parse.CallExpr
	var directParams, directArgs []T
	var directOrder []int
	if elem == nil {
		candidate, ok := x.Index.(*parse.CallExpr)
		if !ok || !t.isYieldCall(candidate) {
			return nil, false
		}
		source := t.asFunctionCall(candidate)
		sym, _ := t.calleeSym(source)
		if sym == nil || sym.Type == nil {
			return nil, false
		}
		fd := declFn(sym)
		if fd == nil || t.genericRun(fd) ||
			len(sym.Type.Returns) != 1 || len(sym.Type.Params) != len(fd.Params) ||
			len(source.Args) != len(fd.Params) {
			return nil, false
		}
		directOrder = t.sourcePerm(source)
		directArgs = make([]T, len(directOrder))
		for _, i := range directOrder {
			paramDecl := fd.Params[i]
			typ := sym.Type.Params[i]
			if paramDecl.Mutable || t.holdsReleasable(typ) {
				return nil, false
			}
			name := fmt.Sprintf("arg__%d", i+1)
			directParams = append(directParams, param(name, t.ty(typ, x.Index), false))
			directArgs[i] = eVar(name)
		}
		elem, call = sym.Type.Returns[0], candidate
	}
	if elem == nil || check.IsBounded(collection) {
		return nil, false
	}
	if _, entry := t.mapIterable(source); entry != nil {
		return nil, false
	}
	item, op := typeArg(collection, collection.Elem, 0), "index"
	if collection.Kind == check.TkCollection {
		key := typeArg(collection, collection.Key, 0)
		if !check.SameStaticType(key, elem) {
			return nil, false
		}
		item, op = typeArg(collection, collection.Value, 1), "mapAt"
	} else if !isIntLike(elem) {
		return nil, false
	}
	if t.holdsReleasable(item) {
		return nil, false
	}
	ct, et := t.ty(collection, x), t.ty(elem, x.Index)
	result := tyList(t.ty(item, x))
	params := []T{param("values", ct, false)}
	var sourceKey T
	producer := yieldCall{snapshot: true}
	if call == nil {
		positions := t.yieldIterableTy(source, elem, x.Index)
		sourceKey = positions
		params = append(params, param("positions", positions, false))
	} else {
		if !t.probeYield(call, &producer) {
			return bad, true
		}
		if len(producer.args) != len(directParams) || producer.elem == nil || producer.fieldTys != nil {
			t.unsupported(call, "a direct selection from a yield without a scalar cursor and matching arguments")
			return bad, true
		}
		params = append(params, directParams...)
		sourceKey = producer.core
		if len(directOrder) != 0 {
			sourceKey = []T{producer.core, directOrder}
		}
	}
	sig, _ := Encode([]T{ct, sourceKey})
	name := fmt.Sprintf("gather'iterable'%x", hashOf(string(sig)))
	if !t.genDone[name] {
		t.genDone[name] = true
		bind := func(key string) []T {
			value := ePrim(op, eVar("values"), eVar(key))
			return []T{sAssign("out", ePrim("append", eVar("out"), value))}
		}
		body := []T{sDecl("out", result, eVal(valList(nil)))}
		if call == nil {
			body = append(body, t.eachYieldIterable(source, "positions", et, bind))
		} else {
			loop := producer
			loop.args = directArgs
			body = append(body, t.yieldLoop(x.Index, &loop, et, bind)...)
		}
		t.gen = append(t.gen, fn(name, params, result, nil, nil, append(body, sRet(eVar("out")))))
	}
	args := []T{t.expr(x.Array)}
	if call == nil {
		args = append(args, t.expr(x.Index))
	} else {
		for _, i := range directOrder {
			args = append(args, producer.args[i])
		}
	}
	return eCall(name, args), true
}

// iterableNext asks an installed cursor for one element without
// changing the representation or evaluating the source expression again.
func (t *translator) iterableNext(source *check.TypeInfo, cursor string) func(T) T {
	return func(rank T) T {
		return ctor("callValue", map[string]T{
			"fn": eVar(cursor), "args": list([]T{rank}),
			"impure": false, "panics": t.fnPanics(source),
		})
	}
}

func (t *translator) collectYieldIterable(value parse.Expr, result *check.TypeInfo) (T, bool) {
	source := t.typeOf(value)
	elem := t.yieldIterableElem(source)
	if elem == nil || result == nil || result.Kind != check.TkSequence || check.IsBounded(result) {
		return nil, false
	}
	if _, entry := t.mapIterable(source); entry != nil {
		return nil, false
	}
	et := t.ty(elem, value)
	lt := tyList(et)
	from, _ := Encode(lt)
	to, _ := Encode(t.ty(result, value))
	if string(from) != string(to) {
		return nil, false
	}
	paramTy := t.yieldIterableTy(source, elem, value)
	sig, _ := Encode(paramTy)
	name := fmt.Sprintf("collect'iterable'%x", hashOf(string(sig)))
	if !t.genDone[name] {
		t.genDone[name] = true
		collect := []T{sDecl("out", lt, eVal(valList(nil)))}
		collect = append(collect, t.yieldCursorLoop(et, 0, t.iterableNext(source, "cursor"), func(item string) []T {
			return []T{sAssign("out", ePrim("append", eVar("out"), eVar(item)))}
		})...)
		collect = append(collect, sRet(eVar("out")))
		body := []T{sCase(eVar("source"), []T{patTag("Cursor", "cursor"), patTag("Values", "values")},
			[][]T{collect, {sRet(eVar("values"))}})}
		t.gen = append(t.gen, fn(name, []T{param("source", paramTy, false)}, lt, nil, nil, body))
	}
	return eCall(name, []T{t.expr(value)}), true
}
