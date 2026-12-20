package core

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// Function values in the run mode (finding #1393, rationale 27 section 4,
// "Nested functions"): a value of a function type is a closure `closure f env`
// of a core function `f` whose first parameter is the environment record and
// whose other parameters and result are the function type's. A named function
// of the program has no captures, so its value is the closure of a generated
// wrapper `fv'g` over an empty environment record that calls `g`; a call
// through a value is `callValue`, naming the effects of the value's type
// (R-11-FNTYPE-3).

const procedureUnitName = "Unit'procedure"

func procedureValueType(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkFunc &&
		(len(ti.Returns) == 0 || len(ti.Returns) == 1 && ti.Returns[0] != nil && ti.Returns[0].Kind == check.TkUnit)
}

func procedureUnitType() T { return tyRecord(procedureUnitName, nil, nil) }

func (t *translator) fnValueResult(ti *check.TypeInfo, at parse.Node) (T, bool) {
	if procedureValueType(ti) {
		return procedureUnitType(), true
	}
	if len(ti.Returns) != 1 || ti.Returns[0] == nil {
		return nil, false
	}
	return t.ty(ti.Returns[0], at), true
}

// fnValueTy is the closure type. A procedure closure returns an internal
// empty record, allowing the regular single-result call to carry its effects.
func (t *translator) fnValueTy(ti *check.TypeInfo, at parse.Node) T {
	result, ok := t.fnValueResult(ti, at)
	if !ok {
		t.unsupported(at, "a function type with no single result (%s)", check.DisplayName(t.cr, ti))
		return bad
	}
	ps := make([]T, len(ti.Params))
	for i, p := range ti.Params {
		ps[i] = t.ty(p, at)
	}
	return ctor("fn", map[string]T{"params": list(ps), "result": result,
		"impure": ti.FnImpure, "panics": t.fnPanics(ti)})
}

// funcValue: e, a name of a function of the program used as a value of the
// function type target (nil: the function's own type), as the closure of its
// wrapper.
func (t *translator) funcValue(e parse.Expr, target *check.TypeInfo) (T, bool) {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymFunction {
		return nil, false
	}
	fd := declFn(sym)
	if fd == nil {
		return nil, false
	}
	fty := target
	if fty == nil || fty.Kind != check.TkFunc {
		fty = sym.Type
	}
	if fty == nil || fty.Kind != check.TkFunc {
		return nil, false
	}
	if t.genericRun(fd) {
		t.unsupported(e, "a generic function %s used as a value", fd.Name.Name)
		return bad, true
	}
	for _, p := range fd.Params {
		if p.Mutable {
			t.unsupported(e, "a function with a `mutable` parameter (%s) used as a value", fd.Name.Name)
			return bad, true
		}
	}
	if t.relFn[fd] != nil {
		t.unsupported(e, "a `release` function used as a value")
		return bad, true
	}
	if len(fd.Returns) > 1 {
		t.unsupported(e, "a function with several results (%s) used as a value", fd.Name.Name)
		return bad, true
	}
	if len(t.caps[fd]) > 0 {
		t.unsupported(e, "a nested function %s that reads a variable of its enclosing function used as a value (a closure's environment is a literal record, R-11-NEST-2)", fd.Name.Name)
		return bad, true
	}
	core, ok := t.callee(fd)
	if !ok {
		t.unsupported(e, "a function value of %s (not a function of this unit)", fd.Name.Name)
		return bad, true
	}
	fvTy := t.fnValueTy(fty, e)
	if fvTy == nil || isBad(fvTy) {
		return bad, true
	}
	name := "fv'" + core
	envTy := "Env'" + core
	key := name + "|" + typeLabelOf(t, fty)
	if n, ok := t.fvNames[key]; ok {
		name = n
	} else {
		if t.fvNames == nil {
			t.fvNames = map[string]string{}
		}
		if len(t.fvNames) > 0 {
			name = fmt.Sprintf("%s'%d", name, len(t.fvNames)+1)
		}
		t.fvNames[key] = name
		params := []T{param("env", tyRecord(envTy, nil, nil), false)}
		args := make([]T, len(fty.Params))
		for i, p := range fty.Params {
			pn := fmt.Sprintf("a%d", i+1)
			params = append(params, param(pn, t.ty(p, e), false))
			args[i] = eVar(pn)
		}
		result, _ := t.fnValueResult(fty, e)
		body := []T{sRet(eCall(core, args))}
		if procedureValueType(fty) {
			as := make([]T, len(args))
			for i, a := range args {
				as[i] = argValue(a)
			}
			body = []T{sLoanCall(core, as), sRet(eRecord(procedureUnitName, nil, nil))}
		}
		t.gen = append(t.gen, fn(name, params, result, nil, nil, body))
	}
	return eVal(ctor("closure", map[string]T{"fn": name,
		"env": ctor("record", map[string]T{"name": envTy, "fields": list(nil)})})), true
}

func isBad(x T) bool { s, ok := x.(string); return ok && s == "<unsupported>" }

func typeLabelOf(t *translator, ti *check.TypeInfo) string {
	return check.DisplayName(t.cr, ti)
}

// calledValueType reads the checked type of a variable or parameter callee.
func (t *translator) calledValueType(callee parse.Expr) *check.TypeInfo {
	id, ok := callee.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := t.cr.Refs[id]
	if sym == nil || (sym.Kind != check.SymVariable && sym.Kind != check.SymParameter) {
		return nil
	}
	fty := t.typeOf(id)
	if fty == nil {
		fty = sym.Type
	}
	if fty == nil || fty.Kind != check.TkFunc {
		return nil
	}
	return fty
}

// callValue: the call f(args) of a variable or parameter of a function type.
func (t *translator) callValue(c *parse.CallExpr) (T, bool) {
	if v, ok := t.dslCallValue(c); ok {
		return v, true
	}
	fty := t.calledValueType(c.Func)
	if fty == nil {
		return nil, false
	}
	if len(c.Args) != len(fty.Params) || !procedureValueType(fty) &&
		(len(fty.Returns) != 1 || fty.Returns[0] == nil) {
		t.unsupported(c, "a call through the function value %s with unsupported arity", c.Func.(*parse.IdentExpr).Name.Name)
		return bad, true
	}
	args := make([]T, len(c.Args))
	for i, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			t.unsupported(c, "a named or `mutable` argument in a call through a function value")
			return bad, true
		}
		args[i] = t.exprAs(a.Value, fty.Params[i])
	}
	return ctor("callValue", map[string]T{"fn": t.expr(c.Func), "args": list(args),
		"impure": fty.FnImpure, "panics": t.fnPanics(fty)}), true
}
