package core

// Run mode: a call of a function with `mutable` parameters that also answers a value
// (`top: Score = dequeue(mutable queue)`).
//
// The core's loan call is a statement that copies the lent variables back and drops the value.
// The call at the head of a declaration, a binding or a `return` is therefore translated through a
// value-returning copy of the callee, `f'loan`: its `mutable` parameters are taken by value (`x'in`)
// and declared as variables of the body, and each `return e` answers the record
// `{r: e, m<i>: the final value of the i-th lent parameter}`. The call becomes
//
//	loan__n = f'loan(args)    (the lent variables passed by value)
//	q = loan__n.m<i>          (copy back, in parameter order)
//	... loan__n.r ...         (the value, where the call stood)
//
// which is the loan the core evaluates (§5 "A loan"). A call nested deeper inside an expression
// stays rejected: hoisting it would reorder its evaluation against the operands before it.

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/parse"
)

// loanRequireUsesParams reports whether every requirement can run in the
// copy's entry frame, before the working locals for lent arguments exist.
func loanRequireUsesParams(req, params []T) bool {
	reads := make(map[string]bool)
	for _, r := range req {
		collectVars(r, reads)
	}
	for _, p := range params {
		delete(reads, paramName(p))
	}
	return len(reads) == 0
}

// parseCall: c calls a function the run mode rejects (the Discrete package's text-to-value
// conversions): reported, true.
func (t *translator) parseCall(c *parse.CallExpr, sym *check.Symbol, name string) bool {
	if t.proof || sym == nil {
		return false
	}
	fd := declFn(sym)
	if fd != nil && t.libPkg[fd] == "Discrete" && (name == "parse" || name == "try_parse") {
		t.unsupported(c, "a call of %s of the Discrete package: the text-to-value conversion of a type named as an argument has no core form (the core has no primitive that reads a number from text, and a type is no value)", name)
		return true
	}
	// the Parse package translates: every Parser(T) is one core record, and a `brava.as_word`
	// conversion between the layouts is its argument (`wordCall`); a closure's word is the oracle's
	// answer (`Parse.thunk_word`)
	return false
}

// loanTopCall: the call at the head of the statement s, when s is a declaration with an initializer,
// a binding to a name, a `return` of one value, or an `if` condition, and
// the call passes a `mutable` argument.
func loanTopCall(s parse.Stmt) *parse.CallExpr {
	var e parse.Expr
	switch x := s.(type) {
	case *parse.TypedVarDecl:
		e = x.Init
	case *parse.MutableVarDecl:
		e = x.Init
	case *parse.NameBindStmt:
		if _, ok := x.LHS.(*parse.IdentExpr); ok {
			e = x.RHS
		}
	case *parse.ReturnStmt:
		if len(x.Values) == 1 {
			e = x.Values[0]
		}
	case *parse.IfStmt:
		e = x.Cond
	}
	// the call is the first thing the expression evaluates: the head of a member access, a
	// subscript, a left operand, a unary operand or the first argument of another call
	for depth := 0; e != nil && depth < 16; depth++ {
		switch x := e.(type) {
		case *parse.CallExpr:
			for _, a := range x.Args {
				if a.Mutable {
					return x
				}
			}
			if len(x.Args) == 0 {
				return nil
			}
			e = x.Args[0].Value
		case *parse.MemberExpr:
			e = x.Object
		case *parse.IndexExpr:
			e = x.Array
		case *parse.BinaryExpr:
			e = x.Left
		case *parse.UnaryExpr:
			e = x.X
		default:
			return nil
		}
	}
	return nil
}

// loanHoist: the statements that perform the call c through the value-returning copy of its
// callee, and the term of its value; ok is false (nothing reported) when c is not a call of a
// function of the program with one result.
func (t *translator) loanHoist(c *parse.CallExpr) (pre []T, value T, ok bool) {
	sym, _ := t.calleeSym(c)
	if sym == nil || sym.Kind != check.SymFunction {
		return nil, nil, false
	}
	fd := declFn(sym)
	if fd == nil || fd.Body == nil || fd.Yields {
		return nil, nil, false
	}
	fsym := t.crOf(fd).Symbols[fd]
	if fsym == nil || fsym.Type == nil || fsym.Type.Kind != check.TkFunc || len(fsym.Type.Returns) != 1 ||
		fsym.Type.Returns[0] == nil || fsym.Type.Returns[0].Kind == check.TkUnit || len(fsym.Type.Params) != len(fd.Params) {
		return nil, nil, false
	}
	fty := fsym.Type
	base, found := t.callee(fd)
	if !found {
		return nil, nil, false
	}
	args, good := t.orderArgs(c, fd.Params)
	if !good {
		return nil, nil, false
	}
	if t.reordered(c, t.sourcePerm(c)) {
		t.unsupported(c, "named arguments out of parameter order with a `mutable` argument (R-11-ARGORDER-1)")
		return nil, nil, false
	}
	for _, a := range args {
		if !a.Mutable {
			continue
		}
		if _, isVar := a.Value.(*parse.IdentExpr); !isVar {
			t.unsupported(c, "a `mutable` argument that is not a variable")
			return nil, nil, false
		}
	}
	// the copy's name, and its type arguments when the callee is generic
	name := base + "'loan"
	var subst map[string]*check.TypeInfo
	t.instSubst = nil
	if t.genericRun(fd) {
		vs := make([]parse.Expr, len(args))
		for i, a := range args {
			vs[i] = a.Value
		}
		sub, ks, fixed := t.callTypeArgs(fd, c, vs)
		if !fixed {
			t.unsupported(c, "a call of the generic function %s whose type arguments are not fixed by its arguments", fd.Name.Name)
			return nil, nil, false
		}
		var shown []string
		for _, k := range ks {
			shown = append(shown, t.argName(sub[k]))
		}
		subst = sub
		name = t.fnName[fd] + "'" + strings.Join(shown, ",") + "'loan"
		if t.fnName[fd] == "" {
			name = base + "'" + strings.Join(shown, ",") + "'loan"
		}
	}
	isub := t.instSubst
	if subst != nil {
		isub = subst
	}
	if t.instNames == nil {
		t.instNames = map[string]bool{}
		t.instKeys = map[string]string{}
	}
	if !t.instNames[name] {
		t.instNames[name] = true
		t.instQueue = append(t.instQueue, runInst{fd: fd, subst: subst, name: name, loan: true})
	}
	// the record the copy answers, typed at the call's type arguments
	at := func(ti *check.TypeInfo) T {
		if isub != nil {
			ti = check.SubstituteInstance(t.cr, ti, isub)
		}
		return t.ty(ti, c)
	}
	fnames, ftys := []string{"r"}, []T{at(fty.Returns[0])}
	var as []T
	for i, a := range args {
		if a.Mutable {
			id := a.Value.(*parse.IdentExpr)
			as = append(as, eVar(local(id.Name.Name)))
			fnames = append(fnames, fmt.Sprintf("m%d", i))
			ftys = append(ftys, at(fty.Params[i]))
			continue
		}
		t.instSubst = isub
		as = append(as, t.argExpr(fd, i, a.Value))
	}
	for _, v := range t.capArgs(fd) {
		as = append([]T{v}, as...)
	}
	t.fresh++
	tmp := fmt.Sprintf("loan__%d", t.fresh)
	pre = []T{sDecl(tmp, tyRecord(name+"'ret", fnames, ftys), eCall(name, as))}
	for i, a := range args {
		if a.Mutable {
			id := a.Value.(*parse.IdentExpr)
			pre = append(pre, sAssign(local(id.Name.Name), eField(eVar(tmp), fmt.Sprintf("m%d", i))))
		}
	}
	return pre, eField(eVar(tmp), "r"), true
}
