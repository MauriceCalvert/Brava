package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// The capacity of a bounded collection is a property of its type
// (R-17-BOUNDED-2: its count lies in 0..Capacity, which the prover knows,
// R-00-VERIFY-5), established where every bounded value is made: each growth
// is checked against the capacity (boundedGrowth, R-17-BOUNDED-3). A
// parameter of a bounded type states it as a `require` (boundedParamFacts).
// A bounded collection held in a group field (`order.lines`), or a local
// bound to a value the proof knows by its type only (a call's result), would
// otherwise be read as any list (finding #2660).
//
// The proof translation therefore states the invariant where such a value is
// bound: after the binding of a parameter (at the head of the body), of a
// local's declaration and of an assignment to a whole local, for each path
// below it that holds a bounded collection (the value itself, or a field of a
// group, of a group, ...), the guard
//
//	if Capacity < count(path) then panic
//
// The guard never fires: the value was made by a checked growth. It is the
// same dead check the bounded `for` states (forEach), and both proof layers
// read the path's count from its else branch (Go `narrowCollectionPath`,
// Lean `narrowCollectionField`, proven sound by `narrowCollectionPath_sound`).
// A guard is a plain core statement, so it adds no obligation to any caller.
// The run-mode core does not state it: only the proof reads it.
//
// Values reached any other way (an element of a list of groups, the binder of
// a `case`, a field of a call's result read in place) keep the plain count
// bound: the documented limit of the analysis.

const boundedGuardDepth = 4

// boundedGuards: the guards over root, a value of the checked type ti whose
// core type is coreTy. Only paths whose core form is a record field chain
// ending in a list, set or map are guarded.
func (t *translator) boundedGuards(root T, ti *check.TypeInfo, coreTy T, depth int) []T {
	if ti == nil || coreTy == nil || depth > boundedGuardDepth {
		return nil
	}
	if t.subst != nil {
		ti = check.SubstituteInstance(t.cr, ti, t.subst)
	}
	ti = libraryView(ti)
	if ti == nil {
		return nil
	}
	k, a := coreCtor(coreTy)
	if check.IsBounded(ti) {
		switch ti.Kind {
		case check.TkSequence, check.TkSet, check.TkCollection:
		default:
			return nil
		}
		if k != "list" && k != "set" && k != "map" {
			return nil
		}
		return []T{sCond(ePrim("lt", eVal(valInt(big.NewInt(ti.BoundedCap))), ePrim("count", root)),
			[]T{sPanic(eVal(valStr("capacity")))}, nil)}
	}
	if ti.Kind != check.TkGroup || k != "record" {
		return nil
	}
	fs, _ := a["fields"].([]T)
	var out []T
	for _, f := range ti.Fields {
		ft := coreFieldTy(fs, f.Name)
		if ft == nil {
			continue
		}
		out = append(out, t.boundedGuards(eField(root, f.Name), f.Type, ft, depth+1)...)
	}
	return out
}

// coreCtor: the constructor name and arguments of a core term.
func coreCtor(x T) (string, map[string]T) {
	m, ok := x.(map[string]T)
	if !ok || len(m) != 1 {
		return "", nil
	}
	for k, v := range m {
		a, _ := v.(map[string]T)
		return k, a
	}
	return "", nil
}

// coreFieldTy: the core type of the field name among a record's fields.
func coreFieldTy(fs []T, name string) T {
	for _, f := range fs {
		p, ok := f.([]T)
		if !ok || len(p) != 2 {
			continue
		}
		if n, ok := p[0].(string); ok && n == name {
			return p[1]
		}
	}
	return nil
}

// paramBoundedGuards: the guards over the parameters of fd, stated at the head
// of its body. A parameter of a bounded type itself has its `require`
// (boundedParamFacts); its guard would restate it.
func (t *translator) paramBoundedGuards(fd *parse.FunctionDecl, params []T) []T {
	tys := t.paramTys(fd)
	if len(tys) != len(fd.Params) || len(params) != len(fd.Params) {
		return nil
	}
	var out []T
	for i, p := range fd.Params {
		pm, ok := params[i].(map[string]T)
		if !ok || check.IsBounded(tys[i]) {
			continue
		}
		out = append(out, t.boundedGuards(eVar(local(p.Name.Name)), tys[i], pm["ty"], 0)...)
	}
	return out
}

// localBoundedGuards: the guards after s, which binds the local name of the
// checked type ti, when out (s's translation) declares or assigns that local
// at its top level. The local's core type is its declaration's, recorded when
// it is declared.
func (t *translator) localBoundedGuards(out []T, name string, ti *check.TypeInfo) []T {
	x := local(name)
	bound := false
	for _, s := range out {
		k, a := coreCtor(s)
		if (k == "decl" || k == "assign") && a["x"] == x {
			if k == "decl" {
				if t.localCoreTy == nil {
					t.localCoreTy = map[string]T{}
				}
				t.localCoreTy[x] = a["ty"]
			}
			bound = true
		}
	}
	if !bound {
		return nil
	}
	return t.boundedGuards(eVar(x), ti, t.localCoreTy[x], 0)
}

// boundLocal: the local a statement binds as a whole, and its checked type.
func (t *translator) boundLocal(s parse.Stmt) (string, *check.TypeInfo) {
	switch x := s.(type) {
	case *parse.TypedVarDecl:
		if sym := t.symFor(x, x.Name.Name); sym != nil {
			return x.Name.Name, sym.Type
		}
	case *parse.MutableVarDecl:
		if sym := t.symFor(x, x.Name.Name); sym != nil {
			return x.Name.Name, sym.Type
		}
	case *parse.NameBindStmt:
		if l, ok := x.LHS.(*parse.IdentExpr); ok && l.Name.Name != "_" {
			if sym := t.cr.Refs[l]; sym != nil {
				return l.Name.Name, sym.Type
			}
		}
	}
	return "", nil
}

// hoistBoundedRead (proof mode): r, the term of e, when e is a member read the
// translation gives as an opaque value of its type (`order.value` of a
// `Result(Order, E)` in its `when Ok` arm) whose type holds a bounded
// collection. The proof knows such a value by its type only, a fresh one at
// each read, so no guard can name it: the read is bound to a hidden local
// before the statement (t.atPre), with the guards over that local, and the
// local stands for it. The read is a member access over a parameter or a
// local the function's statements declare, through member accesses only: it
// is total and has no effect, so evaluating it before the statement moves
// nothing that can fail.
func (t *translator) hoistBoundedRead(e parse.Expr, r T) T {
	m, ok := e.(*parse.MemberExpr)
	if !ok || t.atPre == nil {
		return r
	}
	k, a := coreCtor(r)
	if k != "opaque" || a["typed"] != true || a["ty"] == nil {
		return r
	}
	root := m.Object
	for {
		inner, ok := root.(*parse.MemberExpr)
		if !ok {
			break
		}
		root = inner.Object
	}
	id, ok := root.(*parse.IdentExpr)
	if !ok {
		return r
	}
	sym := t.cr.Refs[id]
	if sym == nil {
		return r
	}
	switch sym.Kind {
	case check.SymParameter:
	case check.SymVariable:
		switch sym.Decl.(type) {
		case *parse.TypedVarDecl, *parse.MutableVarDecl, *parse.NameBindStmt:
		default:
			return r
		}
	default:
		return r
	}
	t.fresh++
	x := fmt.Sprintf("read__%d", t.fresh)
	guards := t.boundedGuards(eVar(x), t.typeOf(e), a["ty"], 0)
	if len(guards) == 0 {
		return r
	}
	*t.atPre = append(append(*t.atPre, sDecl(x, a["ty"], r)), guards...)
	return eVar(x)
}
