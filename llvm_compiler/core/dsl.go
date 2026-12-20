package core

// Run mode: the Query argument that reads the element (R-09-QUERY-2). In
// `items.where(is_pick(it))` or `people.order_by(age)` the argument is not a value but a
// function of the element `it`, whose fields are also readable as bare names. It is translated
// as the closure of a generated function over the element,
//
//	dsl'N(env, a1: E) return R is return <the argument with `it` = a1, a bare field = a1.field>
//
// whose environment is empty: a closure's environment is a literal record (R-11-NEST-2), so an
// argument that reads a variable of its own function has no core form and stays rejected, with
// the reason stated.

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// dslElement describes the element `it` while the argument is translated.
type dslElement struct {
	name       string
	ty         *check.TypeInfo
	proofValue T // an arbitrary typed element for a source proof
}

// dslSpec: a call of a function whose function-typed parameter gets a Query argument that reads
// variables of the calling function. A closure's environment is a literal record (R-11-NEST-2),
// so such an argument cannot be a value; the callee is instead translated as an instance
// specialised to it, without that parameter and with the variables as leading parameters (as a
// nested function's captures are, nested.go), and each call of the parameter in its body is a call
// of the generated function `fn(variables..., element)`.
type dslSpec struct {
	param int    // the parameter replaced
	fn    string // the generated function of the argument
	caps  []dslCap
	fd    *parse.FunctionDecl // the callee, set when its instance is translated
}

type dslCap struct {
	id    *parse.IdentExpr
	param string // the name of the variable's parameter, in the instance and in fn
	ti    *check.TypeInfo
	arg   T // the caller's read of the captured value
}

// dslCaptureSpec: the specialisation the call of fd with args needs, or nil.
func (t *translator) dslCaptureSpec(fd *parse.FunctionDecl, c *parse.CallExpr, args []parse.Argument) *dslSpec {
	if t.proof || !t.genericRun(fd) {
		return nil
	}
	cr := t.crOf(fd)
	if cr == nil || cr.Symbols[fd] == nil || cr.Symbols[fd].Type == nil || cr.Symbols[fd].Type.Kind != check.TkFunc {
		return nil
	}
	fty := cr.Symbols[fd].Type
	if spec := t.namedQueryPredicateSpec(fd, c, args, fty); spec != nil {
		return spec
	}
	if len(fty.Params) != len(args) {
		return nil
	}
	vs := make([]parse.Expr, len(args))
	for i, a := range args {
		vs[i] = a.Value
		// the binders of the chain the call continues name its element in the arguments
		parse.Walk(a.Value, func(n parse.Node) {
			if ce, ok := n.(*parse.CallExpr); ok {
				if _, b, ok := t.fromBinder(ce); ok {
					if t.dslAlias == nil {
						t.dslAlias = map[string]bool{}
					}
					t.dslAlias[b] = true
				}
			}
		})
	}
	var spec *dslSpec
	for i, a := range args {
		pt := fty.Params[i]
		if pt == nil || pt.Kind != check.TkFunc || len(pt.Params) != 1 || len(pt.Returns) != 1 || !t.readsElement(a.Value) {
			continue
		}
		var caps []dslCap
		seen := map[string]bool{}
		parse.Walk(a.Value, func(n parse.Node) {
			id, ok := n.(*parse.IdentExpr)
			if !ok {
				return
			}
			if sym := t.cr.Refs[id]; sym != nil && (sym.Kind == check.SymVariable || sym.Kind == check.SymParameter) && !seen[id.Name.Name] {
				seen[id.Name.Name] = true
				caps = append(caps, dslCap{id: id})
			}
		})
		if len(caps) == 0 {
			continue
		}
		if spec != nil {
			t.unsupported(c, "a call with several Query arguments that read variables of its function")
			return nil
		}
		subst, _, ok := t.callTypeArgs(fd, c, vs)
		if !ok {
			return nil
		}
		elem := check.SubstituteInstance(t.cr, pt.Params[0], subst)
		ret := check.SubstituteInstance(t.cr, pt.Returns[0], subst)
		for k := range caps {
			v, ok := t.expr(caps[k].id).(map[string]T)
			vr, ok2 := v["var"].(map[string]T)
			ti := t.typeOf(caps[k].id)
			if !ok || !ok2 || ti == nil {
				t.unsupported(a.Value, "a Query argument that reads the variable %s of its function in a form with no core variable", caps[k].id.Name.Name)
				return nil
			}
			caps[k].param, _ = vr["x"].(string)
			caps[k].ti = ti
			caps[k].arg = v
		}
		var val T
		func() {
			saved := t.dsl
			t.dsl = &dslElement{name: "a1", ty: elem}
			defer func() { t.dsl = saved }()
			val = t.exprAs(a.Value, ret)
		}()
		enc, _ := Encode(val)
		key := fmt.Sprintf("%s|%x", check.DisplayName(t.cr, pt), hashOf(string(enc)))
		name, done := t.dslNames[key]
		if !done {
			name = fmt.Sprintf("dslc'%d", len(t.dslNames)+1)
			if t.dslNames == nil {
				t.dslNames = map[string]string{}
			}
			t.dslNames[key] = name
			params := make([]T, 0, len(caps)+1)
			for _, cp := range caps {
				params = append(params, param(cp.param, t.ty(cp.ti, a.Value), false))
			}
			params = append(params, param("a1", t.ty(elem, a.Value), false))
			t.gen = append(t.gen, fn(name, params, t.ty(ret, a.Value), nil, nil, []T{sRet(val)}))
		}
		spec = &dslSpec{param: i, fn: name, caps: caps}
		for k := range spec.caps {
			spec.caps[k].param = fmt.Sprintf("dslcap'%d", k+1)
		}
		spec.fn = name
	}
	return spec
}

// namedQueryPredicateSpec specializes Query.first_or's directly invoked
// predicate. Its callback only runs while the caller's frame is suspended,
// so the read-only captures can be passed as ordinary leading parameters.
func (t *translator) namedQueryPredicateSpec(fd *parse.FunctionDecl, c *parse.CallExpr, args []parse.Argument, fty *check.TypeInfo) *dslSpec {
	if t.libPkg[fd] != "Query" || fd.Name.Name != "first_or" || len(args) != 2 || len(fty.Params) != 2 || !positionalArgs(c) {
		return nil
	}
	predicate := fty.Params[1]
	if predicate == nil || predicate.Kind != check.TkFunc || len(predicate.Params) != 1 || len(predicate.Returns) != 1 ||
		predicate.Returns[0] == nil || predicate.Returns[0].Kind != check.TkBoolean {
		return nil
	}
	id, ok := args[1].Value.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	callback := declFn(t.cr.Refs[id])
	captures := t.caps[callback]
	if len(captures) == 0 || t.genericRun(callback) || t.subst != nil {
		return nil
	}
	for _, capture := range captures {
		if t.holdsReleasable(capture.ti) || hasTypeParam(capture.ti, map[*check.TypeInfo]bool{}) {
			return nil
		}
	}
	// Only replace a parameter used as the callee of a direct unary
	// call. Forwarding or saving it would require a closure.
	refs := t.crOf(fd).Refs
	directCalls := make(map[*parse.IdentExpr]bool)
	used, escapes := false, false
	parse.Walk(fd.Body, func(n parse.Node) {
		switch e := n.(type) {
		case *parse.CallExpr:
			if fn, ok := e.Func.(*parse.IdentExpr); ok && len(e.Args) == 1 && positionalArgs(e) {
				directCalls[fn] = true
			}
		case *parse.IdentExpr:
			if sym := refs[e]; sym != nil && sym.Kind == check.SymParameter && sym.Name == fd.Params[1].Name.Name {
				used = true
				escapes = escapes || !directCalls[e]
			}
		}
	})
	if !used || escapes {
		return nil
	}
	core, ok := t.callee(callback)
	if !ok {
		return nil
	}
	callArgs := t.capArgs(callback)
	caps := make([]dslCap, len(captures))
	for i, capture := range captures {
		caps[i] = dslCap{param: fmt.Sprintf("dslcap'%d", i+1), ti: capture.ti, arg: callArgs[i]}
	}
	return &dslSpec{param: 1, fn: core, caps: caps}
}

// dslCapParams: the leading parameters of the specialised instance being translated.
func (t *translator) dslCapParams(fd *parse.FunctionDecl) []T {
	if t.dslInst == nil {
		return nil
	}
	var ps []T
	for _, cp := range t.dslInst.caps {
		ps = append(ps, param(cp.param, t.ty(cp.ti, fd), false))
	}
	return ps
}

// dslCapArgs: the values a call of the specialised instance passes for the variables.
func (t *translator) dslCapArgs(spec *dslSpec) []T {
	var as []T
	for _, cp := range spec.caps {
		as = append(as, cp.arg)
	}
	return as
}

// dslCallValue: `predicate(x)` in the body of a specialised instance, where predicate is the
// parameter the Query argument replaced.
func (t *translator) dslCallValue(c *parse.CallExpr) (T, bool) {
	spec := t.dslInst
	id, ok := c.Func.(*parse.IdentExpr)
	if spec == nil || !ok || spec.fd == nil || spec.param >= len(spec.fd.Params) || id.Name.Name != spec.fd.Params[spec.param].Name.Name || len(c.Args) != 1 {
		return nil, false
	}
	args := make([]T, 0, len(spec.caps)+1)
	for _, cp := range spec.caps {
		args = append(args, eVar(cp.param))
	}
	args = append(args, t.expr(c.Args[0].Value))
	return eCall(spec.fn, args), true
}

// dslArg: e, passed where a function of the type pt is expected and not a function itself, as
// the closure over the element. ok is false when e is no such argument.
func (t *translator) dslArg(e parse.Expr, pt *check.TypeInfo) (T, bool) {
	if t.proof || pt == nil || pt.Kind != check.TkFunc || len(pt.Params) != 1 || len(pt.Returns) != 1 {
		return nil, false
	}
	if et := t.typeOf(e); et != nil && et.Kind == check.TkFunc {
		return nil, false
	}
	if id, ok := e.(*parse.IdentExpr); ok && t.cr.Refs[id] != nil && t.cr.Refs[id].Kind == check.SymFunction {
		return nil, false
	}
	elem := pt.Params[0]
	if elem == nil || elem.Kind == check.TkBad || elem.Kind == check.TkTypeParam {
		return nil, false
	}
	// the argument reads the element: a bare `it`, or a name that no declaration resolves
	reads, captures := false, ""
	parse.Walk(e, func(n parse.Node) {
		if id, ok := n.(*parse.IdentExpr); ok {
			switch sym := t.cr.Refs[id]; {
			case sym == nil:
				reads = true
			case sym.Kind == check.SymVariable || sym.Kind == check.SymParameter:
				if captures == "" {
					captures = id.Name.Name
				}
			}
		}
	})
	_, boolLiteral := e.(*parse.BoolLit)
	if !reads && !(boolLiteral && pt.Returns[0] != nil && pt.Returns[0].Kind == check.TkBoolean) {
		return nil, false
	}
	if captures != "" {
		t.unsupported(e, "a Query argument that reads the variable %s of its function (a closure's environment is a literal record, R-11-NEST-2: the argument has no core form)", captures)
		return bad, true
	}
	name := fmt.Sprintf("dsl'%d", len(t.fvNames)+len(t.dslDone)+1)
	body := func() T {
		saved := t.dsl
		t.dsl = &dslElement{name: "a1", ty: elem}
		defer func() { t.dsl = saved }()
		return t.exprAs(e, pt.Returns[0])
	}
	val := body()
	if t.dslDone == nil {
		t.dslDone = map[string]bool{}
	}
	enc, _ := Encode([]T{t.fnValueTy(pt, e), val})
	key := string(enc)
	if n, ok := t.dslNames[key]; ok {
		name = n
	} else {
		if t.dslNames == nil {
			t.dslNames = map[string]string{}
		}
		t.dslNames[key] = name
		t.dslDone[name] = true
		envTy := "Env'" + name
		params := []T{param("env", tyRecord(envTy, nil, nil), false), param("a1", t.ty(elem, e), false)}
		t.gen = append(t.gen, fn(name, params, t.ty(pt.Returns[0], e), nil, nil, []T{sRet(val)}))
	}
	return eVal(ctor("closure", map[string]T{"fn": name,
		"env": ctor("record", map[string]T{"name": "Env'" + name, "fields": list(nil)})})), true
}

// proofListPredicate checks the obligations of a direct pure predicate on
// an element of a checked List. The receiver may yield any value of its
// element type, so the predicate's precondition must hold for that type.
func (t *translator) proofListPredicate(c *parse.CallExpr, arg parse.Expr) (T, bool) {
	if !t.proof || t.dsl != nil || len(c.Args) != 1 || c.Args[0].Value != arg ||
		!positionalArgs(c) || !t.standardQueryCall(c) {
		return nil, false
	}
	member, ok := c.Func.(*parse.MemberExpr)
	if !ok {
		return nil, false
	}
	switch member.Member.Name {
	case "where", "any", "all":
	default:
		return nil, false
	}
	if sym, _ := t.calleeSym(c); sym != nil && declFn(sym) != nil && !check.InCorePackage(sym, "Query") {
		return nil, false
	}
	list := t.typeOf(member.Object)
	if list == nil || list.Kind != check.TkSequence || check.IsBounded(list) {
		return nil, false
	}
	predicate, ok := arg.(*parse.CallExpr)
	if !ok || len(predicate.Args) != 1 || !positionalArgs(predicate) {
		return nil, false
	}
	id, ok := predicate.Args[0].Value.(*parse.IdentExpr)
	if !ok || id.Name.Name != "it" || t.cr.Refs[id] != nil {
		return nil, false
	}
	callee, ok := predicate.Func.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	symbol := t.cr.Refs[callee]
	if symbol == nil {
		return nil, false
	}
	fd := declFn(symbol)
	if fd == nil || !t.cr.PurityOf[fd] {
		return nil, false
	}
	elem := typeArg(list, list.Elem, 0)
	et := t.tyOrNil(elem, id)
	if et == nil {
		return nil, false
	}
	t.dsl = &dslElement{
		ty: elem, proofValue: eOpaque(et, nil, "an element of the predicate's List", "", true),
	}
	defer func() { t.dsl = nil }()
	return t.expr(predicate), true
}

// readsElement: e names the element of a Query argument: an identifier no declaration resolves.
func (t *translator) readsElement(e parse.Expr) bool {
	if t.proof {
		return false
	}
	if et := t.typeOf(e); et != nil && et.Kind == check.TkFunc {
		return false
	}
	reads := false
	parse.Walk(e, func(n parse.Node) {
		if id, ok := n.(*parse.IdentExpr); ok && t.cr.Refs[id] == nil {
			reads = true
		}
	})
	return reads
}

// dslFnTypes: the types of the Query arguments of a call, as function types: the argument at
// index i of a parameter fty.Params[i] of a function type, read as `function(elem) return R`
// where R is the type of the argument expression and elem the parameter's element type once the
// other arguments have fixed the type arguments (subst).
func (t *translator) dslFnTypes(fty *check.TypeInfo, args []parse.Expr, argTys []*check.TypeInfo, res *check.TypeInfo) {
	var dsl []int
	for i, a := range args {
		if p := fty.Params[i]; p != nil && p.Kind == check.TkFunc && len(p.Params) == 1 && len(p.Returns) == 1 && t.readsElement(a) {
			dsl = append(dsl, i)
		}
	}
	if len(dsl) == 0 {
		return
	}
	first := make([]*check.TypeInfo, len(argTys))
	copy(first, argTys)
	for _, i := range dsl {
		first[i] = nil
	}
	subst, _ := check.CallTypeArgsResult(fty.Params, fty.Returns, first, res)
	for _, i := range dsl {
		vt := t.cr.TypeOf[args[i]]
		if (vt == nil || vt.Kind == check.TkBad) && len(argTys) > 0 {
			vt = t.elemArgType(argTys[0], args[i])
		}
		if vt == nil || vt.Kind == check.TkBad || hasTypeParam(vt, map[*check.TypeInfo]bool{}) {
			continue
		}
		p := fty.Params[i]
		el := check.SubstituteInstance(t.cr, p.Params[0], subst)
		if t.callsProgramFunction(args[i]) {
			t.unsupported(args[i], "a Query argument that calls a function of the program or a gateway (the lowered yield function re-executes its arguments, §11.8.5: an impure one would repeat its effects)")
			continue
		}
		argTys[i] = &check.TypeInfo{Kind: check.TkFunc, Params: []*check.TypeInfo{el}, Returns: []*check.TypeInfo{vt}}
	}
}

// dslName: name is the element of the Query argument being translated: `it`, or a binder a
// `.from(name)` of the chain declared.
func (t *translator) dslName(name string) bool {
	return name == "it" || t.dslAlias[name]
}

// fromBinder: c is `source.from(b)` with b a name no declaration resolves (R-09-QUERY-3): the
// source itself, named b in the Query arguments after it.
func (t *translator) fromBinder(c *parse.CallExpr) (parse.Expr, string, bool) {
	if t.proof {
		return nil, "", false
	}
	var src parse.Expr
	var arg parse.Argument
	switch f := c.Func.(type) {
	case *parse.MemberExpr:
		if f.Member.Name != "from" || len(c.Args) != 1 {
			return nil, "", false
		}
		src, arg = f.Object, c.Args[0]
	case *parse.IdentExpr:
		// the method form as a call of the function, receiver first (asFunctionCall)
		if f.Name.Name != "from" || t.cr.Refs[f] != nil || len(c.Args) != 2 {
			return nil, "", false
		}
		src, arg = c.Args[0].Value, c.Args[1]
	default:
		return nil, "", false
	}
	if arg.Name.Name != "" || arg.Mutable {
		return nil, "", false
	}
	id, ok := arg.Value.(*parse.IdentExpr)
	if !ok || t.cr.Refs[id] != nil {
		return nil, "", false
	}
	return src, id.Name.Name, true
}

// dslTypeOf: the type of `it`, of a field name of the element, or of `it.field`, while an
// element argument is translated; nil elsewhere.
func (t *translator) dslTypeOf(e parse.Node) *check.TypeInfo {
	if c, ok := e.(*parse.CallExpr); ok {
		// `source.from(b)` has the type of its source
		if src, _, ok := t.fromBinder(c); ok {
			return t.typeOf(src)
		}
	}
	if t.dsl == nil {
		return nil
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		if t.cr.Refs[x] != nil {
			return nil
		}
		if t.dslName(x.Name.Name) {
			return t.dsl.ty
		}
		for _, f := range t.dsl.ty.Fields {
			if f.Name == x.Name.Name {
				return f.Type
			}
		}
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok && t.dslName(id.Name.Name) && t.cr.Refs[id] == nil {
			for _, f := range t.dsl.ty.Fields {
				if f.Name == x.Member.Name {
					return f.Type
				}
			}
		}
	}
	return nil
}

// dslIdent: a name no declaration resolves, read while an element argument is translated: `it`
// is the element, a field name of the element is that field of it.
func (t *translator) dslIdent(x *parse.IdentExpr) (T, bool) {
	if t.dsl == nil || t.cr.Refs[x] != nil {
		return nil, false
	}
	if t.dslName(x.Name.Name) {
		if t.dsl.proofValue != nil {
			return t.dsl.proofValue, true
		}
		return eVar(t.dsl.name), true
	}
	for _, f := range t.dsl.ty.Fields {
		if f.Name == x.Name.Name {
			return eField(eVar(t.dsl.name), f.Name), true
		}
	}
	return nil, false
}

// callsProgramFunction: e calls an impure function of the program or a gateway (the checker's
// purity, `PurityOf`): a Query argument that does is admitted only where the `Iterable` it builds is
// `impure` (R-06-ITER-EFFECT-1), and the lowered yield function would re-execute its effects.
func (t *translator) callsProgramFunction(e parse.Expr) bool {
	found := false
	parse.Walk(e, func(n parse.Node) {
		c, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		switch f := c.Func.(type) {
		case *parse.IdentExpr:
			if s := t.cr.Refs[f]; s != nil && s.Kind == check.SymFunction {
				if fd := declFn(s); fd != nil {
					if _, own := t.fnName[fd]; own && !t.cr.PurityOf[fd] {
						found = true
					}
				}
			}
		case *parse.MemberExpr:
			if o, ok := f.Object.(*parse.IdentExpr); ok {
				if s := t.cr.Refs[o]; s != nil && s.Kind == check.SymGateway {
					found = true
				}
			}
		}
	})
	return found
}
