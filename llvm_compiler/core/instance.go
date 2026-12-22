package core

import (
	"sort"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// Generic functions in the run mode (findings #1390, #1392): the core is
// monomorphic (rationale 27 section 3), so a generic function of the unit is
// translated once per instance, at the calls that create one. Each instance is
// the function translated with its type parameters replaced by the type
// arguments the call fixes (`check.CallTypeArgsResult`, as the proof mode's
// `instanceAt` does), named `f'T1,T2`. The generic form itself is never
// translated: it has no core type.

// runInst is one instance waiting to be translated.
type runInst struct {
	fd    *parse.FunctionDecl
	subst map[string]*check.TypeInfo
	name  string
	loan  bool // the value-returning copy of a function with `mutable` parameters (loanCallee)
	spec  *dslSpec
}

// genericRun: fd is a generic function the run mode translates per instance.
func (t *translator) genericRun(fd *parse.FunctionDecl) bool {
	return !t.proof && fd != nil && isGeneric(t.crOf(fd), fd)
}

// typeWitness returns the name introduced by a type-only formal.
func (t *translator) typeWitness(fd *parse.FunctionDecl, i int) string {
	p := fd.Params[i]
	if name := p.TypeParamName(); name != "" {
		return name
	}
	cr := t.crOf(fd)
	if cr == nil {
		return ""
	}
	// Constraint form: `T: Equatable` introduces T as a type parameter.
	if scope := cr.Scopes[fd]; scope != nil {
		if s := scope.Lookup(p.Name.Name); s != nil && s.Kind == check.SymTypeParam {
			return p.Name.Name
		}
	}
	return ""
}

// runInstance returns the core name of the instance of the generic fd that the
// call c creates, queueing its translation; ok is false when the call fixes no
// type argument set (a diagnostic is then the caller's).
func (t *translator) runInstance(fd *parse.FunctionDecl, sym *check.Symbol, c *parse.CallExpr, args []parse.Expr) (string, bool) {
	subst, ks, ok := t.callTypeArgs(fd, c, args)
	if !ok {
		return "", false
	}
	var shown []string
	for _, k := range ks {
		shown = append(shown, t.argName(subst[k]))
	}
	name := t.fnName[fd] + "'" + strings.Join(shown, ",")
	spec := t.nextSpec
	t.nextSpec = nil
	if spec != nil {
		// the instance specialised to a Query argument that reads variables (dsl.go)
		name += "'" + spec.fn
	}
	if t.instNames == nil {
		t.instNames = map[string]bool{}
		t.instKeys = map[string]string{}
	}
	key := name
	if n, ok := t.instKeys[key]; ok {
		return n, true
	}
	base := name
	for n := 2; t.instNames[name]; n++ {
		name = base + "'" + strconv.Itoa(n)
	}
	t.instNames[name] = true
	t.instKeys[key] = name
	t.instQueue = append(t.instQueue, runInst{fd: fd, subst: subst, name: name, spec: spec})
	return name, true
}

// callTypeArgs: the type arguments the call c of the generic fd fixes, with
// their parameter names in order; ok is false when they are not all concrete.
func (t *translator) callTypeArgs(fd *parse.FunctionDecl, c *parse.CallExpr, args []parse.Expr) (map[string]*check.TypeInfo, []string, bool) {
	fty := (*check.TypeInfo)(nil)
	if s := t.crOf(fd).Symbols[fd]; s != nil {
		fty = s.Type
	}
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Params) != len(args) {
		return nil, nil, false
	}
	argTys := make([]*check.TypeInfo, len(args))
	for i, a := range args {
		argTys[i] = t.typeOf(a)
		if !t.proof {
			if _, elem := t.iterableDecl(argTys[i]); elem != nil && fty.Params[i] != nil && fty.Params[i].Kind == check.TkSequence {
				// a value of a user Iterable class read through Query's `List(T)`: its elements
				argTys[i] = &check.TypeInfo{Kind: check.TkSequence, Elem: elem}
			}
		}
		if !t.proof && check.IsIterableContract(t.cr, argTys[i]) && fty.Params[i] != nil && fty.Params[i].Kind == check.TkSequence {
			// an `Iterable(T)` value is the List of its elements in the core
			argTys[i] = &check.TypeInfo{Kind: check.TkSequence, Elem: typeArg(argTys[i], nil, 0)}
		}
		if !t.proof && check.IsRangeValue(argTys[i]) && fty.Params[i] != nil && fty.Params[i].Kind == check.TkSequence {
			// a range bound to a `List(T)`: its elements (R-09-RANGE-2)
			argTys[i] = &check.TypeInfo{Kind: check.TkSequence, Elem: argTys[i].Elem}
		}
		if ac, ok := a.(*parse.CallExpr); ok && (argTys[i] == nil || argTys[i].Kind == check.TkBad) {
			if ft := t.typeOf(ac.Func); ft != nil && ft.Kind == check.TkFunc && len(ft.Returns) == 1 {
				argTys[i] = ft.Returns[0]
			}
		}
	}
	var res *check.TypeInfo
	if c != nil {
		res = t.cr.TypeOf[c]
		if dst := t.cr.ExprTypes[c]; !t.proof && dst != nil && (res == nil || res.Kind == check.TkBad || hasTypeParam(res, map[*check.TypeInfo]bool{})) {
			res = dst
		}
		if res != nil && t.subst != nil {
			res = check.SubstituteInstance(t.cr, res, t.subst)
		}
		if res != nil && (res.Kind == check.TkBad || hasTypeParam(res, map[*check.TypeInfo]bool{})) {
			res = nil
		}
		if (res == nil || res.InstanceOf != nil && t.hintTy != nil && t.hintTy.InstanceOf != nil && t.hintTy.Kind == res.Kind) && t.hintCall == c && t.hintTy != nil && !hasTypeParam(t.hintTy, map[*check.TypeInfo]bool{}) {
			// `pq: PriorityQueue(Node) = priority_queue()`: the binding's type fixes the arguments
			res = t.hintTy
		}
	}
	if !t.proof {
		t.dslFnTypes(fty, args, argTys, res)
	}
	if res != nil && t.hintCall == c && res == t.hintTy && !t.proof {
		// a constructor bound to an instance (`b: Box(Small) = Box(1)`): the binding's type, not a
		// literal's, fixes the type argument
		lit := make([]*check.TypeInfo, len(argTys))
		copy(lit, argTys)
		any := false
		for i, a := range args {
			if isNumLit(a) {
				lit[i], any = nil, true
			}
		}
		if any {
			if s, ok := check.CallTypeArgsResult(fty.Params, fty.Returns, lit, res); ok && len(s) > 0 {
				argTys = lit
			}
		}
	}
	if !t.proof {
		for i, at := range argTys {
			// An open argument call takes the instance fixed by the other
			// arguments or result. Its unresolved type cannot fix that instance.
			if _, call := args[i].(*parse.CallExpr); call && at != nil && hasTypeParam(at, map[*check.TypeInfo]bool{}) {
				argTys[i] = nil
			}
		}
	}
	subst, ok := check.CallTypeArgsResult(fty.Params, fty.Returns, argTys, res)
	if !ok || len(subst) == 0 {
		return nil, nil, false
	}
	var ks []string
	for k := range subst {
		if hasTypeParam(subst[k], map[*check.TypeInfo]bool{}) {
			return nil, nil, false
		}
		ks = append(ks, k)
	}
	sort.Strings(ks)
	return subst, ks, true
}

// genericResult: the type of the call c of a generic function in its instance:
// the checker types the call by the declared result (`T`), the instance's is
// that result with the call's type arguments.
func (t *translator) genericResult(c *parse.CallExpr) *check.TypeInfo {
	c = t.asFunctionCall(c)
	sym, _ := t.calleeSym(c)
	if sym == nil {
		return nil
	}
	fd := declFn(sym)
	if !t.genericRun(fd) {
		return nil
	}
	fty := t.crOf(fd).Symbols[fd].Type
	if fty == nil || fty.Kind != check.TkFunc || len(fty.Returns) != 1 {
		return nil
	}
	args := make([]parse.Expr, len(c.Args))
	for i, a := range c.Args {
		args[i] = a.Value
	}
	subst, _, ok := t.callTypeArgs(fd, c, args)
	if !ok {
		return nil
	}
	return check.SubstituteInstance(t.cr, fty.Returns[0], subst)
}

// iterableDecl: the `iterator` generator of the user class at (a function of this unit or of a
// loaded package that takes at and yields one element type), and that element type; nil when at is
// not an Iterable class.
func (t *translator) iterableDecl(at *check.TypeInfo) (*parse.FunctionDecl, *check.TypeInfo) {
	if at == nil || at.Kind != check.TkClass {
		return nil, nil
	}
	match := func(fd *parse.FunctionDecl, cr *check.CheckResult) *check.TypeInfo {
		if fd.Name.Name != "iterator" || !fd.Yields || len(fd.Params) != 1 || cr == nil {
			return nil
		}
		sym := cr.Symbols[fd]
		if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) != 1 || len(sym.Type.Returns) != 1 {
			return nil
		}
		p := sym.Type.Params[0]
		if p == at || (p != nil && p.Kind == at.Kind && check.DisplayName(cr, p) == check.DisplayName(t.cr, at)) {
			return sym.Type.Returns[0]
		}
		return nil
	}
	for fd := range t.fnName {
		if e := match(fd, t.cr); e != nil {
			return fd, e
		}
	}
	for fd, cr := range t.others {
		if e := match(fd, cr); e != nil {
			return fd, e
		}
	}
	return nil, nil
}
