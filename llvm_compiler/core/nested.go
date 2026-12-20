package core

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// Nested functions in the run mode (findings #1395; spec R-11-NEST-1 ... R-11-NEST-8).
//
// A function declared in another function's body is a function of the program named
// `outer'inner`; the declaration itself has no run-time effect. What it reads of the
// enclosing function's variables and parameters (read-only, R-11-NEST-5, and never a
// `mutable` one, R-11-NEST-7) it takes as leading parameters of the same names, and every
// call of it, from the enclosing function or a sibling, passes the current values: "a
// captured variable's value is the one it holds when the nested function is called"
// (R-11-NEST-6), the enclosing function being suspended during the call. A nested function
// that calls a sibling takes the sibling's captures as well.
//
// The core's closures carry a literal environment record (Core.lean `Val.closure`, built
// by no expression), so a nested function that captures a variable cannot be passed as a
// function value: it is rejected (the pass of a capture-free nested function, a function of
// the program as any other, is `funcValue`).

// capVar is a variable of an enclosing function a nested function reads.
type capVar struct {
	name string
	ti   *check.TypeInfo
}

// nestedFunc is the translation of the declaration statement of the nested function fd.
func (t *translator) nestedFunc(x *parse.NestedFuncStmt) []T {
	fd := x.Decl
	if fd == nil || fd.Body == nil {
		t.unsupported(x, "a nested function with no body")
		return nil
	}
	if _, ok := t.fnName[fd]; ok {
		return nil
	}
	outer := "main"
	if t.curFn != nil {
		outer = t.fnName[t.curFn]
	}
	name := outer + "'" + fd.Name.Name
	for k := 2; t.nestedNames[name]; k++ {
		name = fmt.Sprintf("%s'%s__%d", outer, fd.Name.Name, k)
	}
	if t.nestedNames == nil {
		t.nestedNames = map[string]bool{}
		t.caps = map[*parse.FunctionDecl][]capVar{}
	}
	t.nestedNames[name] = true
	t.fnName[fd] = name
	t.caps[fd] = t.captures(fd)
	return nil
}

// captures: the variables and parameters declared outside fd that its body reads, or that a
// nested function it calls reads, in order of first appearance.
func (t *translator) captures(fd *parse.FunctionDecl) []capVar {
	in := parse.NodeSpan(fd)
	own := map[string]bool{}
	for _, p := range fd.Params {
		own[p.Name.Name] = true
	}
	seen := map[string]bool{}
	var out []capVar
	add := func(c capVar) {
		if !own[c.name] && !seen[c.name] {
			seen[c.name] = true
			out = append(out, c)
		}
	}
	parse.Walk(fd.Body, func(n parse.Node) {
		id, ok := n.(*parse.IdentExpr)
		if !ok {
			return
		}
		sym := t.cr.Refs[id]
		if sym == nil {
			return
		}
		switch sym.Kind {
		case check.SymVariable, check.SymParameter:
			if own[id.Name.Name] || sym.Decl == nil || sym.Type == nil {
				return
			}
			ds := parse.NodeSpan(sym.Decl)
			if ds.Start >= in.Start && ds.End <= in.End {
				return // declared in fd
			}
			add(capVar{id.Name.Name, sym.Type})
		case check.SymFunction:
			if sib := declFn(sym); sib != nil && sib != fd {
				for _, c := range t.caps[sib] {
					add(c)
				}
			}
		}
	})
	return out
}

// capParams are the leading parameters of the nested function fd: its captures.
func (t *translator) capParams(fd *parse.FunctionDecl) []T {
	var ps []T
	for _, c := range t.caps[fd] {
		ps = append(ps, param(local(c.name), t.ty(c.ti, fd), false))
	}
	return ps
}

// capArgs are the values a call of the nested function fd passes for its captures.
func (t *translator) capArgs(fd *parse.FunctionDecl) []T {
	var as []T
	for _, c := range t.caps[fd] {
		as = append(as, eVar(local(c.name)))
	}
	return as
}
