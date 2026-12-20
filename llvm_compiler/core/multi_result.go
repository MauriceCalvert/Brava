package core

import (
	"fmt"
	"reflect"

	"bravac/check"
	"bravac/parse"
)

// resultIndex (finding #815, R-11-ENSURE-1): `f'result(i)` of an ensure of a
// function with several results, which the proof translation models as one
// record result: the field `ri` of `result`. It returns that term, the type of
// the i-th result and ok; ok is false outside such an ensure.
func (t *translator) resultIndex(c *parse.CallExpr) (T, *check.TypeInfo, bool) {
	if !t.inEnsure || t.multi == nil || len(c.Args) != 1 || c.Args[0].Name.Name != "" {
		return nil, nil, false
	}
	at, ok := c.Func.(*parse.AttrExpr)
	if !ok || at.Attr.Name != "result" {
		return nil, nil, false
	}
	id, ok := at.X.(*parse.IdentExpr)
	cur := t.curFn
	if cur == nil {
		cur = t.resFn // run mode: the function being translated
	}
	if !ok || cur == nil || id.Name.Name != cur.Name.Name {
		return nil, nil, false
	}
	lit, ok := c.Args[0].Value.(*parse.IntLiteral)
	if !ok {
		return nil, nil, false
	}
	n, ok := parseInt(lit.Text)
	if !ok || n.Sign() < 1 || !n.IsInt64() || n.Int64() > int64(len(t.multi)) {
		return nil, nil, false
	}
	i := int(n.Int64())
	return eField(eVar("result"), fmt.Sprintf("r%d", i)), t.multi[i-1], true
}

// bindsAlways (finding #815): binding a value of the type from to a slot of
// the type to checks nothing the type from does not already guarantee: the two
// are one core type, or both integer ranges and from's inside to's.
func (t *translator) bindsAlways(from, to *check.TypeInfo, at parse.Node) bool {
	if from == nil || to == nil || from.Kind == check.TkBad || to.Kind == check.TkBad ||
		hasTypeParam(from, map[*check.TypeInfo]bool{}) || hasTypeParam(to, map[*check.TypeInfo]bool{}) {
		return false
	}
	if from == to || reflect.DeepEqual(t.ty(from, at), t.ty(to, at)) {
		return true
	}
	if fl, fh, ok := intBounds(from); ok {
		if tl, th, ok := intBounds(to); ok && fl.Cmp(tl) >= 0 && fh.Cmp(th) <= 0 {
			return true
		}
	}
	return false
}

// returnMultiCall: `return f(x)` of a call of a function with several results in a function
// with several results (R-11-RET-4): the callee's record is read field by field into this
// function's record, each result bound to the type it is returned as.
func (t *translator) returnMultiCall(x *parse.ReturnStmt) ([]T, bool) {
	c, ok := x.Values[0].(*parse.CallExpr)
	if !ok {
		return nil, false
	}
	sym, _ := t.calleeSym(t.asFunctionCall(c))
	fd := declFn(sym)
	if fd == nil || len(fd.Returns) != len(t.multi) || t.genericRun(fd) {
		return nil, false
	}
	fty := t.crOf(fd).Symbols[fd].Type
	if fty == nil || len(fty.Returns) != len(t.multi) {
		return nil, false
	}
	names := make([]string, len(t.multi))
	tys := make([]T, len(t.multi))
	es := make([]T, len(t.multi))
	t.fresh++
	tmp := fmt.Sprintf("multi__%d", t.fresh)
	for i, r := range fty.Returns {
		names[i] = fmt.Sprintf("r%d", i+1)
		tys[i] = t.ty(r, c)
		es[i] = eField(eVar(tmp), names[i])
	}
	rec := tyRecord("Ret'"+fd.Name.Name, names, tys)
	return []T{sDecl(tmp, rec, t.expr(c)), sRet(eRecord(t.multiName, names, es))}, true
}
