package check

import "bravac/parse"

// GENERIC-CTOR-ARG: a call to a generic function types as its declared
// result, whose type parameters are not instantiated (`first(xs: List(T))
// return T` types `first(xs)` as T). A binding to a declared type is
// lenient on a TkTypeParam source, but a constructor argument is checked
// strictly (assignable), so `Pair(a = first(xs), b = 9)` was rejected
// with `field "a" expects Small, got T`. instantiatedCallResult infers the
// type arguments of such a call from its argument types and substitutes
// them into the result, so the argument site sees the concrete type.

// instantiatedCallResult returns t, the type of e, with the type
// parameters of a generic call's result replaced by the types its
// arguments bind them to. It returns t unchanged when e is not a call,
// t mentions no type parameter, or a parameter cannot be inferred.
func (c *checker) instantiatedCallResult(e parse.Expr, t *TypeInfo) *TypeInfo {
	if !mentionsTypeParam(t) {
		return t
	}
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return t
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		if id, ok := call.Func.(*parse.IdentExpr); ok {
			sym = c.cr.Refs[id]
		}
	}
	if sym == nil {
		// `Pkg.f(...)` of a package's one function of that name: its
		// result is typed like the bare call's (FX14: `Math.quotient(w,
		// 2)` of a Word64 was left untyped and read signed).
		if m, ok := call.Func.(*parse.MemberExpr); ok {
			if obj, ok := m.Object.(*parse.IdentExpr); ok {
				if ps := c.cr.Refs[obj]; ps != nil && (ps.Kind == SymPackage || ps.Kind == SymGateway) && ps.Members != nil {
					if syms := ps.Members.Symbols[m.Member.Name]; len(syms) == 1 && syms[0].Kind == SymFunction {
						sym = syms[0]
					}
				}
			}
		}
	}
	// The method form `v.f(args)` of a Core function is `f(v, args)`
	// (finding #1160): its receiver binds the first parameter.
	if ov := c.cr.CoreMethodOverload[call]; ov != nil && sym == nil {
		if mem, ok := call.Func.(*parse.MemberExpr); ok {
			sym = ov
			full := *call
			full.Args = append([]parse.Argument{{Value: mem.Object}}, call.Args...)
			call = &full
		}
	}
	if sym == nil {
		return t
	}
	// A standard-library collection function declares its parameters and
	// result with the library's `class List(T)` / `Set(T)` / `Map(K, V)`;
	// the call's arguments and result are the built-in collections. Both
	// sides are read through the built-in view, so `intersect(a, b)` of
	// two Set(Pt) is a Set(Pt) and a `for` over it has a typed element
	// (finding #932).
	subst := map[string]*TypeInfo{}
	for i, pt := range callParamTypes(call, sym) {
		unifyTypeParams(libraryCollectionViewDeep(pt, 0), c.callArgType(call, i, sym, pt), subst)
	}
	out := c.substituteInstance(libraryCollectionViewDeep(t, 0), subst)
	if mentionsTypeParam(out) {
		return t
	}
	return out
}

// libraryCollectionViewDeep is collectionViewKV applied to t and, through
// the element, key and value types of a collection, to the collections it
// holds (`Map(K, List(T))`). A type that holds no library collection
// class is returned unchanged.
func libraryCollectionViewDeep(t *TypeInfo, depth int) *TypeInfo {
	if t == nil || depth > 8 {
		return t
	}
	v := collectionViewKV(t)
	switch v.Kind {
	case TkSequence, TkSet:
		el := seqElementType(v)
		e := libraryCollectionViewDeep(el, depth+1)
		if e != el {
			cp := *v
			cp.Elem = e
			if len(v.Params) > 0 {
				cp.Params = append([]*TypeInfo{e}, v.Params[1:]...)
			}
			return &cp
		}
	case TkCollection:
		k, val := mapKeyValue(v)
		nk, nv := libraryCollectionViewDeep(k, depth+1), libraryCollectionViewDeep(val, depth+1)
		if nk != k || nv != val {
			cp := *v
			cp.Key, cp.Value = nk, nv
			if len(v.Params) >= 2 {
				cp.Params = append([]*TypeInfo{nk, nv}, v.Params[2:]...)
			}
			return &cp
		}
	case TkRef:
		e := libraryCollectionViewDeep(v.Elem, depth+1)
		if e != v.Elem {
			return OptionalOf(e)
		}
	}
	return v
}

// mentionsTypeParam reports whether t is a type parameter, an optional
// of one, or an instance of a generic group / class / union with one
// among its type arguments (`Box(T)`, finding #526) — the result shapes
// substituteInstance rewrites.
func mentionsTypeParam(t *TypeInfo) bool {
	return mentionsTypeParamDepth(t, 0)
}

func mentionsTypeParamDepth(t *TypeInfo, depth int) bool {
	if t == nil || depth > 8 {
		return false
	}
	switch t.Kind {
	case TkTypeParam:
		return true
	case TkRef:
		return mentionsTypeParamDepth(t.Elem, depth+1)
	case TkGroup, TkClass, TkUnion, TkContract:
		for _, p := range t.Params {
			if mentionsTypeParamDepth(p, depth+1) {
				return true
			}
		}
	case TkSequence, TkSet:
		// `Parser(List(T))` (separated_by, finding #527).
		return mentionsTypeParamDepth(seqElementType(t), depth+1)
	case TkCollection:
		k, v := mapKeyValue(t)
		return mentionsTypeParamDepth(k, depth+1) || mentionsTypeParamDepth(v, depth+1)
	}
	return false
}

// substituteInstance is substituteType extended to generic instances: an
// instance whose type arguments mention a substituted parameter is
// re-instantiated from its base with the substituted arguments.
func (c *checker) substituteInstance(t *TypeInfo, subst map[string]*TypeInfo) *TypeInfo {
	return c.substituteInstanceDepth(t, subst, 0)
}

func (c *checker) substituteInstanceDepth(t *TypeInfo, subst map[string]*TypeInfo, depth int) *TypeInfo {
	if t == nil || depth > 8 {
		return t
	}
	switch t.Kind {
	case TkTypeParam:
		if r, ok := subst[t.ParamName]; ok {
			return r
		}
		return t
	case TkRef:
		e := c.substituteInstanceDepth(t.Elem, subst, depth+1)
		if e == t.Elem {
			return t
		}
		return OptionalOf(e)
	case TkFunc:
		// a function type (`function(T) return T`): each parameter and result substituted
		changed := false
		ps := make([]*TypeInfo, len(t.Params))
		for i, p := range t.Params {
			ps[i] = c.substituteInstanceDepth(p, subst, depth+1)
			changed = changed || ps[i] != p
		}
		rs := make([]*TypeInfo, len(t.Returns))
		for i, r := range t.Returns {
			rs[i] = c.substituteInstanceDepth(r, subst, depth+1)
			changed = changed || rs[i] != r
		}
		if !changed {
			return t
		}
		cp := *t
		cp.Params, cp.Returns = ps, rs
		return &cp
	case TkSequence, TkSet:
		el := seqElementType(t)
		e := c.substituteInstanceDepth(el, subst, depth+1)
		if e == el {
			return t
		}
		cp := *t
		cp.Elem = e
		if len(t.Params) > 0 {
			cp.Params = append([]*TypeInfo{e}, t.Params[1:]...)
		}
		return &cp
	case TkCollection:
		k, v := mapKeyValue(t)
		nk, nv := c.substituteInstanceDepth(k, subst, depth+1), c.substituteInstanceDepth(v, subst, depth+1)
		if nk == k && nv == v {
			return t
		}
		cp := *t
		cp.Key, cp.Value = nk, nv
		if len(t.Params) >= 2 {
			cp.Params = append([]*TypeInfo{nk, nv}, t.Params[2:]...)
		}
		return &cp
	case TkGroup, TkClass, TkUnion, TkContract:
		if t.Kind == TkContract && len(t.Cases) == 0 {
			return t
		}
		if !mentionsTypeParam(t) {
			return t
		}
		base := c.cr.GenericBase(t)
		if base == nil && c.implicitClassInstance(t) {
			base = t // a group nested in a generic class: Node(T) itself
		}
		if base == nil {
			return t
		}
		args := make([]*TypeInfo, len(t.Params))
		for i, p := range t.Params {
			args[i] = c.substituteInstanceDepth(p, subst, depth+1)
		}
		inst := instantiate(c.cr, base, args)
		if inst != nil && inst != base && inst.GenericName == "" {
			inst.GenericName = t.GenericName
		}
		return inst
	}
	return t
}

// unifyTypeParams matches a declared parameter type against an argument
// type and records, for each type parameter it meets, the argument type in
// its place (the first binding wins).
func unifyTypeParams(param, arg *TypeInfo, subst map[string]*TypeInfo) {
	unifyTP(param, arg, subst, false)
}

// unifyTP: anyTP also binds a type parameter to a type-parameter argument.
func unifyTP(param, arg *TypeInfo, subst map[string]*TypeInfo, anyTP bool) {
	if param == nil || arg == nil || arg.Kind == TkBad {
		return
	}
	switch param.Kind {
	case TkTypeParam:
		if param.ParamName != "" && (anyTP || arg.Kind != TkTypeParam) {
			if _, seen := subst[param.ParamName]; !seen {
				subst[param.ParamName] = arg
			}
		}
	case TkRef:
		if arg.Kind == TkRef {
			unifyTP(param.Elem, arg.Elem, subst, anyTP)
		} else {
			unifyTP(param.Elem, arg, subst, anyTP) // the implicit T -> @T
		}
	case TkSequence, TkSet, TkChannel:
		if arg.Kind == param.Kind {
			unifyTP(seqElementType(param), seqElementType(arg), subst, anyTP)
		} else if param.Kind == TkSequence && IsText(arg) {
			// A String is the List of its code points (§17.3,
			// R-02-SUBSET-3): List(T) binds T to CodePoint (finding #1175).
			unifyTP(seqElementType(param), typeChar, subst, anyTP)
		} else if param.Kind == TkSequence && arg.Kind == TkSet {
			// A Set is Iterable: a Query source `List(T)` reads it as the
			// List of its elements, ascending (§17.2, R-17-SET-3; FX8).
			unifyTP(seqElementType(param), seqElementType(arg), subst, anyTP)
		}
	case TkGroup, TkClass, TkUnion:
		// An instance parameter (`b: Box(T)`) binds T from the argument's
		// instance (`Box(Small)`), finding #526.
		if arg.Kind == param.Kind && len(param.Params) == len(arg.Params) {
			for i := range param.Params {
				unifyTP(param.Params[i], arg.Params[i], subst, anyTP)
			}
		}
		if arg.Kind == TkChannel && len(param.Params) == 1 && arg.Elem != nil {
			// a built-in channel or a gateway callback bound where a
			// channel end is expected (callbackBindsAsEnd): the end's T
			// is the channel's element (`try_receive(cb)` is an @T of
			// the callback's parameter type)
			unifyTP(param.Params[0], arg.Elem, subst, anyTP)
		}
	case TkContract:
		// The prelude's Result is a contract-shaped union. The type of
		// an owning acquisition fixes the type parameters in its Ok arm.
		if pv, pe, isResult := resultArgs(param); isResult {
			if av, ae, isResult := resultArgs(arg); isResult {
				unifyTP(pv, av, subst, anyTP)
				unifyTP(pe, ae, subst, anyTP)
			}
		}
	case TkFunc:
		// A function-typed parameter (`f: function(T) return R`) binds
		// its placeholders from the function value's signature (Parse's
		// map, lazy, finding #527).
		if arg.Kind == TkFunc && len(param.Params) == len(arg.Params) {
			for i := range param.Params {
				unifyTP(param.Params[i], arg.Params[i], subst, anyTP)
			}
			for i := 0; i < len(param.Returns) && i < len(arg.Returns); i++ {
				unifyTP(param.Returns[i], arg.Returns[i], subst, anyTP)
			}
		}
	case TkCollection:
		if arg.Kind == TkCollection {
			pk, pv := param.Key, param.Value
			ak, av := arg.Key, arg.Value
			if pk == nil && len(param.Params) == 2 {
				pk, pv = param.Params[0], param.Params[1]
			}
			if ak == nil && len(arg.Params) == 2 {
				ak, av = arg.Params[0], arg.Params[1]
			}
			unifyTP(pk, ak, subst, anyTP)
			unifyTP(pv, av, subst, anyTP)
		}
	}
}

// CallTypeArgs: the type arguments of a call of the generic function fd
// whose parameter types are params, unified from the argument types argTy
// gives (finding #832). An argument whose type is itself a type parameter
// (a call inside another generic body) binds the callee's parameter to it.
// ok is false when some type parameter of params or result is left unbound.
func CallTypeArgs(params []*TypeInfo, result []*TypeInfo, argTys []*TypeInfo) (map[string]*TypeInfo, bool) {
	subst := map[string]*TypeInfo{}
	for i, pt := range params {
		if i < len(argTys) {
			unifyTypeParamsAny(collectionViewKV(pt), argTys[i], subst)
		}
	}
	var need []string
	for _, t := range append(append([]*TypeInfo{}, params...), result...) {
		collectTypeParams(t, map[*TypeInfo]bool{}, &need)
	}
	if len(need) == 0 {
		return nil, false
	}
	for _, n := range need {
		if subst[n] == nil {
			return nil, false
		}
	}
	return subst, true
}

func collectTypeParams(t *TypeInfo, seen map[*TypeInfo]bool, out *[]string) {
	if t == nil || seen[t] {
		return
	}
	seen[t] = true
	if t.Kind == TkTypeParam {
		if t.ParamName != "" {
			*out = append(*out, t.ParamName)
		}
		return
	}
	for _, x := range append([]*TypeInfo{t.Elem, t.Key, t.Value}, t.Params...) {
		collectTypeParams(x, seen, out)
	}
	for _, x := range t.Returns {
		collectTypeParams(x, seen, out)
	}
}

// unifyTypeParamsAny is unifyTypeParams that also binds a type parameter
// to an argument whose type is a type parameter.
func unifyTypeParamsAny(param, arg *TypeInfo, subst map[string]*TypeInfo) {
	unifyTP(param, arg, subst, true)
}

// SubstituteInstance replaces each type parameter of t named in subst by
// its type argument, re-instantiating generic instances (finding #832).
func SubstituteInstance(cr *CheckResult, t *TypeInfo, subst map[string]*TypeInfo) *TypeInfo {
	if len(subst) == 0 {
		return t
	}
	return (&checker{cr: cr}).substituteInstance(t, subst)
}

// collectionViewKV is LibraryCollectionView with a Map's key and value
// types: the standard library's `class Map(K, V)` parameter of a call
// binds K and V from the built-in Map argument (#832).
func collectionViewKV(ti *TypeInfo) *TypeInfo {
	v := LibraryCollectionView(ti)
	if v != ti && v.Kind == TkCollection && len(ti.Params) == 2 {
		v.Key, v.Value, v.Elem = ti.Params[0], ti.Params[1], nil
	}
	return v
}

// InstanceFieldType: the type of a field of the generic instance ti
// (`Bag(Small)`) with each type parameter of its generic base replaced by its
// type argument, deeply (`List(T)` becomes `List(Small)`). instantiate
// substitutes only a field typed by a bare parameter (substituteFields). ft is
// returned unchanged when ti is not an instance (R-00-VERIFY-6: an instance is
// proven at its concrete types).
func InstanceFieldType(cr *CheckResult, ti *TypeInfo, ft *TypeInfo) *TypeInfo {
	if ti == nil || ti.InstanceOf == nil || len(ti.Params) == 0 {
		return ft
	}
	names := paramNames(cr, ti.InstanceOf)
	subst := map[string]*TypeInfo{}
	for i, a := range ti.Params {
		if i < len(names) && a != nil {
			subst[names[i]] = a
		}
	}
	return SubstituteInstance(cr, ft, subst)
}

// CallTypeArgsResult is CallTypeArgs with the call's own type resTy (the
// checker's type of the call expression) unified with the single result: a
// type parameter that only the result mentions (a generic class's
// constructor, `make() return Box(T)`) is fixed by it (R-00-VERIFY-6).
func CallTypeArgsResult(params []*TypeInfo, result []*TypeInfo, argTys []*TypeInfo, resTy *TypeInfo) (map[string]*TypeInfo, bool) {
	if s, ok := CallTypeArgs(params, result, argTys); ok || resTy == nil || len(result) != 1 {
		return s, ok
	}
	subst := map[string]*TypeInfo{}
	for i, pt := range params {
		if i < len(argTys) {
			unifyTypeParamsAny(collectionViewKV(pt), argTys[i], subst)
		}
	}
	unifyTypeParamsAny(collectionViewKV(result[0]), resTy, subst)
	unifyInstanceResult(result[0], resTy, subst)
	var need []string
	for _, t := range append(append([]*TypeInfo{}, params...), result...) {
		collectTypeParams(t, map[*TypeInfo]bool{}, &need)
	}
	if len(need) == 0 {
		return nil, false
	}
	for _, n := range need {
		if subst[n] == nil {
			return nil, false
		}
	}
	return subst, true
}

// unifyInstanceResult binds the type parameters of a generic class or group
// result (`return Box(T)`, declared as the generic base or an instance of it
// over parameters) from the call's instance type (`Box(Doc)`).
func unifyInstanceResult(r, resTy *TypeInfo, subst map[string]*TypeInfo) {
	if r == nil || resTy == nil || resTy.InstanceOf == nil || len(resTy.Params) == 0 {
		return
	}
	base := resTy.InstanceOf
	if r != base && r.InstanceOf != base {
		return
	}
	var names []string
	if r.InstanceOf == base && len(r.Params) == len(resTy.Params) {
		for _, p := range r.Params {
			if p == nil || p.Kind != TkTypeParam || p.ParamName == "" {
				names = append(names, "")
				continue
			}
			names = append(names, p.ParamName)
		}
	} else {
		names = paramNames(nil, base)
	}
	for i, n := range names {
		if n != "" && i < len(resTy.Params) && subst[n] == nil {
			subst[n] = resTy.Params[i]
		}
	}
}

// implicitClassInstance reports a group nested in a generic class: the
// implicit instance Node(T) over the class's parameters, whose Params are
// those parameters (finding #998).
func (c *checker) implicitClassInstance(t *TypeInfo) bool {
	if t == nil || t.Kind != TkGroup || t.InstanceOf != nil || len(t.Params) == 0 {
		return false
	}
	gd, ok := c.cr.DeclForType(t).(*parse.GroupDecl)
	return ok && len(gd.Params) == 0
}
