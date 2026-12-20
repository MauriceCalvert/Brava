package core

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// forUserIterator translates `for x in it` over a value of a class that
// implements Iterator(T) (R-10-LOOP-4: a hidden `mutable` iterator, `while`, a
// loaned `next`):
//
//	it__N: C = <iterator>
//	item__N: @T = NONE
//	while true
//	    call next'userK(mutable it__N, mutable item__N)
//	    case item__N
//	    when NONE => exit
//	    when x => body
//
// so the `require` of the class's `next` is proven at each trip, like any call
// site (R-11-REQUIRE-7). next'userK is an external core function with the
// contract of the user's `next` (which is proven on its own, as a function of
// this unit) and the result as a second `mutable` parameter: the core's loans
// are statements, so the user's `item: @T = next(mutable it)` is not expressible.
// What the call leaves is what `next`'s ensure says of the iterator (an
// ensure that reads 'result is not modelled, which only weakens it).
func (t *translator) forUserIterator(x *parse.ForStmt, it *check.TypeInfo) ([]T, bool) {
	if !t.proof || t.px == nil || x.Var2.Name != "" || x.Label.Name != "" || x.Step != nil {
		return nil, false
	}
	fd := t.userNextDecl(it)
	if fd == nil {
		return nil, false
	}
	call, elem, ok := t.userNextLoan(fd)
	if !ok {
		return nil, false
	}
	t.fresh++
	n := t.fresh
	itName, item := fmt.Sprintf("uit__%d", n), fmt.Sprintf("uitem__%d", n)
	et := t.ty(elem, x)
	src := t.expr(x.Iter)
	body := t.loopBody(x.Body, false)
	binder := local(x.Var.Name)
	arm := body
	if check.IsText(elem) {
		// a text element is marked as text (`cpList`), as in `for` over a collection:
		// the analysis knows its elements CodePoints (finding #1520)
		binder = fmt.Sprintf("uelem__%d", n)
		arm = append([]T{sDecl(local(x.Var.Name), et, ePrim("cpList", eVar(binder)))}, body...)
	} else if isScalarRangeTy(et) {
		binder = fmt.Sprintf("uelem__%d", n)
		arm = append([]T{sDecl(local(x.Var.Name), et, eVar(binder))}, body...)
	}
	loop := sWhile(eVal(valBool(true)), t.exprs(x.Invariants), []T{
		sLoanCall(call, []T{argLoan(itName), argLoan(item)}),
		sCase(eVar(item), []T{patNone, patSome(binder)}, [][]T{{sExit}, arm})})
	return []T{sDecl(itName, t.ty(it, x), src), sDecl(item, tyOpt(et), eVal(valNone)), loop}, true
}

// userNextDecl is the `next` of the iterator class it: a function whose first
// parameter is a `mutable` it and whose result is an optional element,
// declared in this unit or, for a class of another package, in that unit
// (its contract is then read in that unit's scope, userNextLoan).
func (t *translator) userNextDecl(it *check.TypeInfo) *parse.FunctionDecl {
	for fd := range t.fnName {
		if t.isNextOf(fd, t.cr, it) {
			return fd
		}
	}
	for fd, cr := range t.px.others {
		if cr != nil && t.isNextOf(fd, cr, it) {
			return fd
		}
	}
	return nil
}

// isNextOf reports whether fd, checked in cr, is the `next` of iterator class
// it (this unit's type).
func (t *translator) isNextOf(fd *parse.FunctionDecl, cr *check.CheckResult, it *check.TypeInfo) bool {
	if fd.Name.Name != "next" || len(fd.Params) == 0 || !fd.Params[0].Mutable {
		return false
	}
	sym := cr.Symbols[fd]
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) != len(fd.Params) ||
		len(sym.Type.Returns) != 1 || sym.Type.Returns[0].Kind != check.TkRef {
		return false
	}
	p := sym.Type.Params[0]
	return p == it || (p.Kind == it.Kind && check.DisplayName(cr, p) == check.DisplayName(t.cr, it))
}

// userNextLoan registers (once) the external core function that stands for
// a call of fd as a statement: fd's parameters, then `item`, a `mutable`
// parameter of fd's result type; fd's require, and the ensure that does not
// read 'result. It returns the core name and the element type.
func (t *translator) userNextLoan(fd *parse.FunctionDecl) (string, *check.TypeInfo, bool) {
	cr := t.cr
	if c := t.px.crOf(fd); c != nil {
		// another unit's `next`: its signature and contract in its own scope
		cr = c
	}
	sym := cr.Symbols[fd]
	elem := sym.Type.Returns[0].Elem
	if elem == nil {
		return "", nil, false
	}
	if name, ok := t.userNexts[fd]; ok {
		return name, elem, true
	}
	savedCR, savedFixed, savedEnsure := t.cr, t.fixedParams, t.inEnsure
	defer func() { t.cr, t.fixedParams, t.inEnsure = savedCR, savedFixed, savedEnsure }()
	t.cr = cr
	params, result, multi, ok := t.signature(fd)
	if !ok || multi || result == nil {
		return "", nil, false
	}
	var req, ens []T
	for _, r := range fd.Requires {
		if _, isNone := r.(*parse.NoneLit); !isNone {
			req = append(req, t.expr(r))
		}
	}
	req = append(req, boundedParamFacts(fd, sym.Type)...)
	t.inEnsure = true
	for _, e := range fd.Ensures {
		if _, isNone := e.(*parse.NoneLit); isNone || readsResult(e) {
			continue
		}
		ens = append(ens, t.expr(e))
	}
	t.inEnsure = false
	if t.userNexts == nil {
		t.userNexts = map[*parse.FunctionDecl]string{}
	}
	name := fmt.Sprintf("next'user%d", len(t.userNexts)+1)
	t.userNexts[fd] = name
	f := fn(name, append(params, param("item", result, true)), nil, req, ens, nil).(map[string]T)
	f["external"] = true
	t.px.fns = append(t.px.fns, f)
	return name, elem, true
}

// readsResult reports whether the expression e mentions `'result`.
func readsResult(e parse.Expr) bool {
	found := false
	parse.Walk(e, func(n parse.Node) {
		if a, ok := n.(*parse.AttrExpr); ok && a.Attr.Name == "result" {
			found = true
		}
	})
	return found
}
