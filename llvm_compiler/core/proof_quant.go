package core

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// quantAtom (finding #1361, R-09-QUANT-4): a quantifier `all x in xs: p` /
// `some x in xs: p` whose body p is total (a comparison, `not`, `and`, `or` of
// variables, constants and field reads: no obligation at any element) over a
// List is the call atom of a pure external Boolean function of `xs` and the
// variables p reads. Two occurrences of the same quantifier over the same
// values are one atom, so a contract `ensure result implies (all x in xs: p)`
// is discharged by a body that returns the same quantifier, and a callee's
// quantified `ensure` or `require` is a fact about, or an obligation on, that
// atom. The model has no element semantics (it never proves a fact about one
// element from the quantifier), so it needs no bound on the collection and
// never guesses one. A body that is not total, or a source that is not a List,
// keeps the opaque call (always sound).
func (t *translator) quantAtom(c *parse.CallExpr) (T, bool) {
	if c.Quant == "" || len(c.Args) != 1 || t.subst != nil {
		return nil, false
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok {
		return nil, false
	}
	from, ok := m.Object.(*parse.CallExpr)
	if !ok || len(from.Args) != 1 {
		return nil, false
	}
	fm, ok := from.Func.(*parse.MemberExpr)
	if !ok || fm.Member.Name != "from" {
		return nil, false
	}
	bid, ok := from.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	src, body := fm.Object, c.Args[0].Value
	st := t.typeOf(src)
	if st == nil || st.Kind != check.TkSequence || hasTypeParam(st, map[*check.TypeInfo]bool{}) {
		return nil, false
	}
	// the body is built of nodes that cannot raise at any element
	free := map[string]*parse.IdentExpr{}
	var order []string
	simple := true
	var walk func(n parse.Expr)
	walk = func(n parse.Expr) {
		switch x := n.(type) {
		case *parse.IdentExpr:
			if x.Name.Name == bid.Name.Name && t.cr.Refs[x] == nil {
				return
			}
			sym := t.cr.Refs[x]
			if sym == nil {
				simple = false
				return
			}
			switch sym.Kind {
			case check.SymVariable, check.SymParameter:
				if _, seen := free[x.Name.Name]; !seen {
					free[x.Name.Name] = x
					order = append(order, x.Name.Name)
				}
			default:
				simple = false
			}
		case *parse.IntLiteral, *parse.BoolLit:
		case *parse.CallExpr:
			// a literal in a named type, `Val(50)`: a value once translated
			// (the term check below rejects any other result)
			fid, isID := x.Func.(*parse.IdentExpr)
			if !isID || len(x.Args) != 1 || x.Quant != "" {
				simple = false
				return
			}
			if sym := t.cr.Refs[fid]; sym == nil || sym.Kind != check.SymType {
				simple = false
				return
			}
			if _, lit := x.Args[0].Value.(*parse.IntLiteral); !lit {
				simple = false
			}
		case *parse.MemberExpr:
			walk(x.Object)
		case *parse.UnaryExpr:
			if x.Op != scan.KW_NOT {
				simple = false
				return
			}
			walk(x.X)
		case *parse.BinaryExpr:
			switch x.Op {
			case scan.KW_AND, scan.KW_OR, scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
				walk(x.Left)
				walk(x.Right)
			default:
				simple = false
			}
		default:
			simple = false
		}
	}
	walk(body)
	if !simple {
		return nil, false
	}
	// translate the body with the binder as a fresh variable, and keep the atom
	// only if the term is total
	const elem = "q'elem"
	var bound []*parse.IdentExpr
	parse.Walk(body, func(n parse.Node) {
		if id, ok := n.(*parse.IdentExpr); ok && id.Name.Name == bid.Name.Name && t.cr.Refs[id] == nil {
			bound = append(bound, id)
		}
	})
	if t.hoisted == nil {
		t.hoisted = map[parse.Expr]string{}
	}
	et := typeArg(st, st.Elem, 0)
	if et == nil || et.Kind == check.TkBad {
		return nil, false
	}
	if t.hoistTy == nil {
		t.hoistTy = map[parse.Expr]*check.TypeInfo{}
	}
	saved := map[*parse.IdentExpr]string{}
	for _, id := range bound {
		t.hoistTy[id] = et
		if old, had := t.hoisted[id]; had {
			saved[id] = old
		}
		t.hoisted[id] = elem
	}
	beforeUnsup, beforeWhy := t.unsup, t.why
	pt := t.expr(body)
	unsupported := t.unsup != beforeUnsup
	t.unsup, t.why = beforeUnsup, beforeWhy
	for _, id := range bound {
		delete(t.hoistTy, id)
		if old, had := saved[id]; had {
			t.hoisted[id] = old
		} else {
			delete(t.hoisted, id)
		}
	}
	if unsupported || !totalTerm(pt) {
		return nil, false
	}
	// every variable the term reads is the binder or a free variable of the body
	vars := map[string]bool{}
	collectVars(pt, vars)
	delete(vars, elem)
	if len(vars) != len(free) {
		return nil, false
	}
	ps := []T{param("p1", t.ty(st, src), false)}
	args := []T{t.expr(src)}
	for i, name := range order {
		if !vars[name] {
			return nil, false
		}
		id := free[name]
		it := t.typeOf(id)
		if it == nil || it.Kind == check.TkBad {
			return nil, false
		}
		ps = append(ps, param(fmt.Sprintf("p%d", i+2), t.ty(it, id), false))
		args = append(args, eVar(name))
	}
	enc, _ := Encode(ps)
	encB, _ := Encode(pt)
	key := fmt.Sprintf("quant'%s'%x", c.Quant, hashOf(string(enc)+string(encB)))
	if !t.px.lib[key] {
		t.px.lib[key] = true
		f := fn(key, ps, tyBoolean, nil, nil, nil).(map[string]T)
		f["external"] = true
		f["isPure"] = true
		t.px.fns = append(t.px.fns, f)
	}
	return eCall(key, args), true
}

// quantGroupInvariant exposes the field arguments of a generated invariant
// whose entire body is a total quantifier. Match the generated wrapper and
// the checked field predicate, then substitute the wrapper's field reads
// into the existing quantifier atom. Both calls have no other clauses.
func (t *translator) quantGroupInvariant(c *parse.CallExpr) (T, bool) {
	if len(c.Args) != 1 || !positionalArgs(c) || t.subst != nil {
		return nil, false
	}
	sym, _ := t.calleeSym(c)
	if sym == nil {
		return nil, false
	}
	wrapper := declFn(sym)
	if wrapper == nil || wrapper.InvariantOf == "" ||
		wrapper.Name.Name != parse.GroupInvariantName(wrapper.InvariantOf) || len(wrapper.Params) != 1 {
		return nil, false
	}
	fields, ok := singleReturnCall(wrapper)
	if !ok {
		return nil, false
	}
	var predicate *parse.FunctionDecl
	t.inUnitOf(wrapper, func() {
		sym, _ := t.calleeSym(fields)
		if sym != nil {
			predicate = declFn(sym)
		}
	})
	if predicate == nil || predicate.InvariantOf != wrapper.InvariantOf ||
		len(predicate.Params) != len(fields.Args) {
		return nil, false
	}
	quantifier, ok := singleReturnCall(predicate)
	if !ok || quantifier.Quant == "" {
		return nil, false
	}
	for i, param := range predicate.Params {
		field, ok := fields.Args[i].Value.(*parse.MemberExpr)
		if !ok || field.Member.Name != param.Name.Name {
			return nil, false
		}
		object, ok := field.Object.(*parse.IdentExpr)
		if !ok || object.Name.Name != wrapper.Params[0].Name.Name {
			return nil, false
		}
	}

	// A field projection may be used by more than one atom argument. Only
	// duplicate reads whose translated value is just a variable or field.
	group := t.expr(c.Args[0].Value)
	if !quantFieldRead(group) {
		return nil, false
	}
	var term T
	t.inUnitOf(predicate, func() {
		term, ok = t.quantAtom(quantifier)
	})
	if !ok {
		return nil, false
	}
	call := term.(map[string]T)["call"].(map[string]T)
	args := call["args"].([]T)
	projected := make([]T, 0, len(args))
	for _, arg := range args {
		m, ok := arg.(map[string]T)
		if !ok {
			return nil, false
		}
		variable, ok := m["var"].(map[string]T)
		if !ok {
			return nil, false
		}
		name, ok := variable["x"].(string)
		if !ok {
			return nil, false
		}
		matched := false
		for _, param := range predicate.Params {
			if name == local(param.Name.Name) {
				projected = append(projected, eField(group, param.Name.Name))
				matched = true
				break
			}
		}
		if !matched {
			return nil, false
		}
	}
	return eCall(call["fn"].(string), projected), true
}

func quantFieldRead(term T) bool {
	m, ok := term.(map[string]T)
	if !ok {
		return false
	}
	if _, ok := m["var"]; ok {
		return true
	}
	field, ok := m["field"].(map[string]T)
	return ok && quantFieldRead(field["e"])
}

func singleReturnCall(fn *parse.FunctionDecl) (*parse.CallExpr, bool) {
	if fn.Body == nil || len(fn.Body.Stmts) != 1 {
		return nil, false
	}
	ret, ok := fn.Body.Stmts[0].(*parse.ReturnStmt)
	if !ok || len(ret.Values) != 1 {
		return nil, false
	}
	c, ok := ret.Values[0].(*parse.CallExpr)
	return c, ok
}

// totalTerm: the core term raises at no value of its variables: values,
// variables, the comparisons and the Boolean connectives, field reads.
func totalTerm(e T) bool {
	m, ok := e.(map[string]T)
	if !ok || len(m) != 1 {
		return false
	}
	for k, v := range m {
		a, _ := v.(map[string]T)
		switch k {
		case "val", "var":
			return true
		case "field":
			return totalTerm(a["e"])
		case "prim":
			switch a["op"] {
			case "not", "and", "or", "eq", "ne", "lt", "le":
			default:
				return false
			}
			args, _ := a["args"].([]T)
			for _, x := range args {
				if !totalTerm(x) {
					return false
				}
			}
			return true
		}
	}
	return false
}

// collectVars adds the names of the variables a term reads.
func collectVars(e T, out map[string]bool) {
	switch x := e.(type) {
	case map[string]T:
		for k, v := range x {
			if k == "var" {
				if a, ok := v.(map[string]T); ok {
					if n, ok := a["x"].(string); ok {
						out[n] = true
					}
				}
				continue
			}
			collectVars(v, out)
		}
	case []T:
		for _, y := range x {
			collectVars(y, out)
		}
	}
}
