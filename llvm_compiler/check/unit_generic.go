package check

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"bravac/parse"
)

// Units of type parameters (R-11-TYPEPARAM-5; si_units_plan item 7,
// design §7.14).
//
// A type parameter has a unit, fixed and unknown throughout the
// declaration that introduces it. Inside a generic body it is a symbolic
// base unit of its own, [T], keyed by the declaration and the letter
// (typeParamUnit): no declared unit is commensurable with it, so `T + T`
// is in [T], `T * T` in [T]², and `T + Metres` or `T + 1` is reported; the
// literal zero stays in every unit (R-02-UNIT-6). A `unit U` clause after
// the parameter's contract makes U its unit instead, U a unit expression
// in which a type parameter introduced earlier stands for its unit
// (`to: type E: Approximate unit M * V ** 2` is [M]·[V]²). The body is
// checked once with these units (genericSig, typeParamUnit).
//
// At a call, each type parameter's actual unit is read from the
// arguments (genericCallUnits): from the unit of the argument expression
// where a parameter's type is the type parameter itself (so an
// intermediate `force * arm` binds T to N·m, not to the type of its left
// operand), from the type where it is a structure over it (`List(T)`), and
// from the named type for a `type` parameter. Each clause is then checked
// against the actual unit, the parameters it names substituted, with the
// diagnostics of a binding at the argument that fixed the parameter, and
// the call's result is in the result type's unit with every symbolic unit
// substituted (substituteTypeParams).
//
// Units are erased before monomorphisation, so none of this reaches the
// lowerer: a symbolic unit is never recorded in CheckResult.ExprUnits.

// typeParamKeyPrefix starts the key of every symbolic unit; the owner's
// identity follows, then the letter.
const typeParamKeyPrefix = "typeparam:"

// typeParamOwnerPrefix is the key prefix of the symbolic units of the
// type parameters owner (a function declaration) introduces.
func typeParamOwnerPrefix(owner parse.Node) string {
	return fmt.Sprintf("%s%p:", typeParamKeyPrefix, owner)
}

// typeParamUnit is [name], the symbolic unit of the type parameter name of
// owner: a base unit of its own, spelled by the letter.
func typeParamUnit(owner parse.Node, name string) *Unit {
	return baseUnit(typeParamOwnerPrefix(owner)+name, name, "["+name+"]")
}

// mentionsTypeParamUnit reports whether u is made with a symbolic unit.
func (u *Unit) mentionsTypeParamUnit() bool {
	for k := range u.orOne().Dims {
		if strings.HasPrefix(k, typeParamKeyPrefix) {
			return true
		}
	}
	return false
}

// typeParamNote explains the symbolic units of us in a diagnostic.
func typeParamNote(us ...*Unit) string {
	seen := map[string]bool{}
	var names []string
	for _, u := range us {
		for _, t := range u.orOne().Terms {
			if strings.HasPrefix(t.Key, typeParamKeyPrefix) && !seen[t.Name] {
				seen[t.Name] = true
				names = append(names, t.Name)
			}
		}
	}
	sort.Strings(names)
	if len(names) == 1 {
		return fmt.Sprintf("[%s] is the unit of type parameter %s, fixed and unknown in this body, and no other unit stands for it (R-11-TYPEPARAM-5)",
			names[0], names[0])
	}
	units := make([]string, len(names))
	for i, n := range names {
		units[i] = "[" + n + "]"
	}
	return fmt.Sprintf("%s are the units of type parameters %s, fixed and unknown in this body, and no other unit stands for them (R-11-TYPEPARAM-5)",
		andList(units), andList(names))
}

func andList(xs []string) string {
	if len(xs) <= 1 {
		return strings.Join(xs, "")
	}
	return strings.Join(xs[:len(xs)-1], ", ") + " and " + xs[len(xs)-1]
}

// genericSig is what a function declaration says of its type parameters'
// units: the letters in order of introduction, each one's clause, and
// each one's unit in the body (its clause's, else its symbolic unit).
type genericSig struct {
	owner   parse.Node
	names   []string
	clauses map[string]*parse.UnitExpr
	units   map[string]*Unit
	// bad lists the clauses whose unit could not be computed, with why
	// (reported once, at the declaration, by checkTypeParamClauses).
	bad []sigProblem
}

type sigProblem struct {
	span parse.Span
	msg  string
}

// genericSigOf is the signature fact of the function decl (a
// FunctionDecl), its clauses evaluated in scope; nil for any other node.
func (c *checker) genericSigOf(decl parse.Node, scope *Scope) *genericSig {
	fd, ok := decl.(*parse.FunctionDecl)
	if !ok || fd == nil {
		return nil
	}
	if s, ok := c.genericSigs[fd]; ok {
		return s
	}
	if c.genericSigs == nil {
		c.genericSigs = map[*parse.FunctionDecl]*genericSig{}
	}
	sig := &genericSig{owner: fd, clauses: map[string]*parse.UnitExpr{}, units: map[string]*Unit{}}
	c.genericSigs[fd] = sig
	seen := map[string]bool{}
	add := func(name string, clause *parse.UnitExpr) {
		if !seen[name] {
			seen[name] = true
			sig.names = append(sig.names, name)
		}
		if clause != nil && sig.clauses[name] == nil {
			sig.clauses[name] = clause
		}
	}
	var walk func(te parse.TypeExpr)
	walk = func(te parse.TypeExpr) {
		switch t := te.(type) {
		case *parse.ConstrainedType:
			add(t.Name.Name, t.Unit)
		case *parse.NamedType:
			if len(t.Name) == 1 && isTypeParamName(t.Name[0].Name) {
				add(t.Name[0].Name, nil)
			}
		case *parse.RefType:
			walk(t.Elem)
		case *parse.ParamType:
			walk(t.Base)
			for _, a := range t.Args {
				walk(a)
			}
		case *parse.FuncType:
			for _, p := range t.Params {
				walk(p)
			}
			for _, r := range t.Returns {
				walk(r)
			}
		}
	}
	for _, p := range fd.Params {
		if p.TypeParam != nil {
			add(p.TypeParam.Name.Name, p.TypeParam.Unit)
		}
		if p.Typ != nil {
			walk(p.Typ)
		}
	}
	for _, r := range fd.Returns {
		walk(r)
	}
	// each parameter's unit: its clause's, the letters it names standing
	// for the units of the parameters introduced before it
	order := map[string]int{}
	for i, n := range sig.names {
		order[n] = i
	}
	for i, name := range sig.names {
		cl := sig.clauses[name]
		if cl == nil {
			sig.units[name] = typeParamUnit(fd, name)
			continue
		}
		u, prob := evalTypeParamClause(cl, scope, func(id parse.Ident) (*Unit, string) {
			j, ok := order[id.Name]
			switch {
			case !ok:
				return nil, fmt.Sprintf("names %s, which is not a type parameter of %s", id.Name, fd.Name.Name)
			case j >= i:
				return nil, fmt.Sprintf("names %s, which is introduced after %s: a clause names the type parameters introduced before it", id.Name, name)
			}
			if u := sig.units[id.Name]; u != nil {
				return u, ""
			}
			return nil, "" // that parameter's own clause is reported
		})
		if prob != nil {
			if prob.msg != "" {
				sig.bad = append(sig.bad, sigProblem{span: prob.span,
					msg: fmt.Sprintf("the unit of type parameter %s %s (R-11-TYPEPARAM-5)", name, prob.msg)})
			}
			delete(sig.clauses, name) // its unit is not known: nothing is judged against it
			continue
		}
		sig.units[name] = u
	}
	return sig
}

type clauseProblem struct {
	span parse.Span
	msg  string // empty: reported elsewhere (the names check, a unit's declaration)
}

// evalTypeParamClause is the unit a type parameter's clause states: unit
// names, `1`, products, quotients and powers (R-02-UNIT-4), a letter
// standing for the unit tp gives it.
func evalTypeParamClause(e *parse.UnitExpr, scope *Scope, tp func(parse.Ident) (*Unit, string)) (*Unit, *clauseProblem) {
	if e == nil {
		return nil, &clauseProblem{}
	}
	switch e.Op {
	case parse.UnitName:
		if len(e.Name) == 1 && isTypeParamName(e.Name[0].Name) {
			if sym := lookupUnitPath(scope, e.Name); !isUnitSym(sym) {
				u, msg := tp(e.Name[0])
				if u == nil {
					return nil, &clauseProblem{span: e.Span, msg: msg}
				}
				return u, nil
			}
		}
		sym := lookupUnitPath(scope, e.Name)
		if u := UnitOfSymbol(sym); u != nil {
			return u, nil
		}
		return nil, &clauseProblem{} // the names check or the declaration says why
	case parse.UnitNumber:
		if !e.Real && e.Text == "1" {
			return UnitOne(), nil
		}
		return nil, &clauseProblem{}
	case parse.UnitMul, parse.UnitDiv:
		a, p := evalTypeParamClause(e.Left, scope, tp)
		if p != nil {
			return nil, p
		}
		b, p := evalTypeParamClause(e.Right, scope, tp)
		if p != nil {
			return nil, p
		}
		if e.Op == parse.UnitMul {
			return a.Mul(b), nil
		}
		return a.Div(b), nil
	case parse.UnitPow:
		a, p := evalTypeParamClause(e.Left, scope, tp)
		if p != nil || e.Den == 0 {
			return nil, &clauseProblem{}
		}
		return a.Pow(big.NewRat(e.Num, e.Den)), nil
	}
	return nil, &clauseProblem{}
}

// checkTypeParamClauses reports, at the declaration, a clause whose unit
// cannot be computed (R-11-TYPEPARAM-5).
func (c *checker) checkTypeParamClauses(fd *parse.FunctionDecl) {
	sig := c.genericSigOf(fd, c.sigScope(fd))
	if sig == nil {
		return
	}
	for _, p := range sig.bad {
		c.unitError(p.span, "E_UNIT_DECL", "%s", p.msg)
	}
}

// sigScope is the scope fd's clauses are read in.
func (c *checker) sigScope(fd *parse.FunctionDecl) *Scope {
	if s := c.cr.Scopes[fd]; s != nil {
		return s
	}
	return c.scope
}

// typeParamUnit is the unit of the type parameter name in the body being
// checked: known where the current function's signature introduces it.
func (c *checker) typeParamUnit(name string) unitInfo {
	fd := c.currentFn
	if fd == nil {
		return unitUnknown
	}
	sig := c.genericSigOf(fd, c.sigScope(fd))
	if sig == nil {
		return unitUnknown
	}
	if u, ok := sig.units[name]; ok {
		return unitKnown(u)
	}
	return unitUnknown
}

// substituteTypeParams is u with the symbolic unit of each type parameter
// of owner replaced by its actual unit; ok is false where one of them has
// none known (or is bound to points).
func substituteTypeParams(u *Unit, owner parse.Node, actual map[string]unitInfo) (*Unit, bool) {
	u = u.orOne()
	prefix := typeParamOwnerPrefix(owner)
	out := &Unit{Mag: u.Mag, Dims: map[string]*big.Rat{}}
	found := false
	for k, e := range u.Dims {
		if !strings.HasPrefix(k, prefix) {
			out.Dims[k] = e
			continue
		}
		v, ok := actual[strings.TrimPrefix(k, prefix)]
		if !ok || !v.known || v.point != nil {
			return nil, false
		}
		found = true
	}
	if !found {
		return u, true
	}
	var subs []UnitTerm
	for _, t := range u.Terms {
		if strings.HasPrefix(t.Key, prefix) {
			subs = append(subs, t)
		} else {
			out.Terms = append(out.Terms, t)
		}
	}
	// the actual units replace the letters where they were written: a
	// symbolic unit's term and its exponent are one (typeParamUnit)
	for _, t := range subs {
		out = out.Mul(actual[strings.TrimPrefix(t.Key, prefix)].u.Pow(t.Exp))
	}
	return out, true
}

// genericCall is what a call to a generic function binds: each type
// parameter's actual unit, the argument that fixed it, and the type it
// was fixed by where a type fixed it.
type genericCall struct {
	sym   *Symbol
	sig   *genericSig
	units map[string]unitInfo
	by    map[string]parse.Expr
	types map[string]*TypeInfo
}

// unitCallArgs pairs a call's arguments with the callee's parameters, in
// the free form and in the method form (the receiver is parameter 1):
// the callee, the arguments, their parameter types and their parameter
// indices (-1 where none). sym is nil where the callee is not known.
func (c *checker) unitCallArgs(call *parse.CallExpr) (sym *Symbol, args []parse.Expr, params []*TypeInfo, idx []int) {
	if s := c.unitCallee(call); s != nil {
		sym = s
		decl, _ := declParams(s.Decl)
		for i, a := range call.Args {
			j := i
			if a.Name.Name != "" {
				j = -1
				for k := range decl {
					if decl[k].Name.Name == a.Name.Name {
						j = k
						break
					}
				}
			}
			var pt *TypeInfo
			if j >= 0 && j < len(s.Type.Params) {
				pt = s.Type.Params[j]
			} else {
				j = -1
			}
			args = append(args, a.Value)
			params = append(params, pt)
			idx = append(idx, j)
		}
		return
	}
	recv, s := c.unitMethodCallee(call)
	if s == nil {
		return nil, nil, nil, nil
	}
	sym = s
	// method form: call.Args are in parameter order 2.. (NormaliseArgs)
	args = append(args, recv)
	params = append(params, s.Type.Params[0])
	idx = append(idx, 0)
	decl, _ := declParams(s.Decl)
	for i, a := range call.Args {
		j := i + 1
		if a.Name.Name != "" {
			j = -1
			for k := range decl {
				if decl[k].Name.Name == a.Name.Name {
					j = k
				}
			}
		}
		if j >= 1 && j < len(s.Type.Params) {
			args = append(args, a.Value)
			params = append(params, s.Type.Params[j])
			idx = append(idx, j)
		}
	}
	return
}

// isGenericCallee reports a function whose signature introduces a type
// parameter.
func isGenericCallee(sym *Symbol) bool {
	if sym == nil || sym.Type == nil {
		return false
	}
	if decl, ok := declParams(sym.Decl); ok {
		for _, p := range decl {
			if p.TypeParam != nil {
				return true
			}
		}
	}
	for _, p := range sym.Type.Params {
		if mentionsTypeParam(p) {
			return true
		}
	}
	for _, r := range sym.Type.Returns {
		if mentionsTypeParam(r) {
			return true
		}
	}
	return false
}

// directTypeParam is the letter of a parameter typed by a type parameter
// itself (T or @T), else "".
func directTypeParam(pt *TypeInfo) string {
	if t := unwrapRef(pt); t != nil && t.Kind == TkTypeParam {
		return t.ParamName
	}
	return ""
}

// typeArgType is the type a `type` argument names, or nil.
func (c *checker) typeArgType(e parse.Expr) *TypeInfo {
	var sym *Symbol
	switch x := e.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[x]
	case *parse.MemberExpr:
		sym = c.packageMember(x)
	}
	if sym == nil || (sym.Kind != SymType && sym.Kind != SymTypeParam) {
		return nil
	}
	return sym.Type
}

// genericCallUnits binds the type parameters of a call to a generic
// function, judging the arguments typed by one and every unit clause
// against the actual units (R-11-TYPEPARAM-5, R-02-UNIT-8); nil where
// the callee is not a generic function. Computed once per call.
func (c *checker) genericCallUnits(call *parse.CallExpr) *genericCall {
	if gc, ok := c.genericCalls[call]; ok {
		return gc
	}
	if c.genericCalls == nil {
		c.genericCalls = map[*parse.CallExpr]*genericCall{}
	}
	c.genericCalls[call] = nil
	sym, args, params, idx := c.unitCallArgs(call)
	if !isGenericCallee(sym) {
		return nil
	}
	decl, _ := declParams(sym.Decl)
	gc := &genericCall{sym: sym, units: map[string]unitInfo{}, by: map[string]parse.Expr{}, types: map[string]*TypeInfo{}}
	gc.sig = c.genericSigOf(sym.Decl, homeOf(sym))
	c.genericCalls[call] = gc
	fix := func(name string, v unitInfo, by parse.Expr, t *TypeInfo) {
		if _, set := gc.units[name]; set || !v.known || v.zero {
			return
		}
		gc.units[name], gc.by[name], gc.types[name] = v, by, t
	}
	// a `type` argument names the type outright
	for i, a := range args {
		if j := idx[i]; j >= 0 && j < len(decl) && decl[j].TypeParam != nil && decl[j].Typ == nil {
			if t := c.typeArgType(a); t != nil {
				fix(decl[j].TypeParam.Name.Name, c.unitOfValueType(t), a, t)
			}
		}
	}
	// a structure over a type parameter (`List(T)`) binds it to a type:
	// typed arguments first, so a literal's universal type does not fix T
	// where a List(Metres) beside it does
	for pass := 0; pass < 2; pass++ {
		for i, pt := range params {
			if pt == nil || directTypeParam(pt) != "" || !mentionsTypeParam(pt) {
				continue
			}
			if (pass == 0) == c.isUniversalNumeric(args[i]) {
				continue
			}
			subst := map[string]*TypeInfo{}
			unifyTypeParams(pt, c.cr.TypeOf[args[i]], subst)
			names := make([]string, 0, len(subst))
			for n := range subst {
				names = append(names, n)
			}
			sort.Strings(names)
			for _, n := range names {
				if t := subst[n]; t != nil && t.Kind != TkBad && !isUntypedNumeric(t) {
					fix(n, c.unitOfValueType(t), args[i], t)
				}
			}
		}
	}
	// a parameter typed by the type parameter itself takes the unit of its
	// argument, the expression's and not its type's (an intermediate
	// `force * arm` is in N·m, whatever type its left operand has); the
	// first fixes it, and the others are bound to it
	for pass := 0; pass < 2; pass++ {
		for i, pt := range params {
			name := directTypeParam(pt)
			if name == "" || (pass == 0) == c.isUniversalNumeric(args[i]) {
				continue
			}
			v := c.unitOf(args[i])
			if !v.known {
				continue
			}
			if cur, set := gc.units[name]; set {
				if t := gc.types[name]; t != nil {
					c.checkUnitBinding(args[i], t)
				} else {
					c.unitBindSlot(args[i], v, cur.u, cur.point, name)
				}
				continue
			}
			var t *TypeInfo
			if !c.isUniversalNumeric(args[i]) {
				// a typed value: its type names the slot the others bind to,
				// where its unit is its type's
				if at := c.cr.TypeOf[args[i]]; at != nil {
					if tv := c.unitOfValueType(at); tv.known && tv.u.Same(v.u) && sameScale(tv.point, v.point) == (tv.point != nil) {
						t = at
					}
				}
			}
			fix(name, v, args[i], t)
		}
	}
	c.checkClauses(call, gc)
	return gc
}

// checkClauses judges each unit clause of a generic call's callee
// against the actual unit of its type parameter (R-11-TYPEPARAM-5), and
// each point bound to a numeric type parameter.
func (c *checker) checkClauses(call *parse.CallExpr, gc *genericCall) {
	sig := gc.sig
	if sig == nil {
		return
	}
	fname := gc.sym.Name
	for _, name := range sig.names {
		cl := sig.clauses[name]
		if cl == nil {
			continue
		}
		want, ok := substituteTypeParams(sig.units[name], sig.owner, gc.units)
		if !ok {
			continue
		}
		got, set := gc.units[name]
		if !set {
			gc.units[name] = unitKnown(want) // fixed by the clause alone
			continue
		}
		by := gc.by[name]
		_, isType := by.(*parse.IdentExpr)
		isType = isType && c.typeArgType(by) != nil
		if _, ok := by.(*parse.MemberExpr); ok && c.typeArgType(by) != nil {
			isType = true
		}
		span := UnitWrittenSpan(c.cr, by)
		head := fmt.Sprintf("type parameter %s of `%s` is in %s (`unit %s`)", name, fname, want.Text(), cl.String())
		switch {
		case got.point != nil:
			c.unitError(span, "E_POINT_MISMATCH", "%s, got a reading in %s: a point is not an amount", head, got.point.Text())
		case got.u.Same(want):
		case got.u.IsOne():
			fixText := fmt.Sprintf("; write the unit: `… * %s`", want.Spell())
			if isType || want.mentionsTypeParamUnit() {
				fixText = ""
			}
			c.unitError(span, "E_UNIT_MISSING", "%s, got a plain number%s", head, fixText)
		case want.mentionsTypeParamUnit() || got.u.mentionsTypeParamUnit():
			c.unitError(span, "E_UNIT_MISMATCH", "%s, got %s: %s", head, got.u.Text(), typeParamNote(want, got.u))
		case got.u.Commensurable(want):
			ratio, _ := UnitRatio(got.u, want)
			fixText := fmt.Sprintf("convert it: `… to %s`", want.Spell())
			if isType {
				fixText = fmt.Sprintf("name a type in %s", want.Text())
			}
			c.unitError(span, "E_UNIT_MISMATCH", "%s, got %s (1 %s = %s %s exactly); %s",
				head, got.u.Text(), got.u.Text(), ratio.String(), want.Text(), fixText)
		default:
			c.unitError(span, "E_DIMENSION_MISMATCH", "%s, got %s: they measure different things, and no conversion relates them",
				head, got.u.Text())
		}
	}
	// a point bound to a type parameter the body may compute with: the
	// body was checked for amounts (R-11-TYPEPARAM-5, design §16.2)
	fd, _ := sig.owner.(*parse.FunctionDecl)
	if fd == nil || fd.Body == nil {
		return // compiler-provided (`fixed`, `to_string`): nothing computes on it
	}
	contracts := placeholderContracts(fd)
	for _, p := range fd.Params {
		if p.TypeParam != nil && p.TypeParam.Constraint != nil {
			if nt, ok := p.TypeParam.Constraint.(*parse.NamedType); ok && len(nt.Name) > 0 {
				contracts[p.TypeParam.Name.Name] = nt.Name[len(nt.Name)-1].Name
			}
		}
	}
	for _, name := range sig.names {
		v, set := gc.units[name]
		if !set || v.point == nil || sig.clauses[name] != nil || !numericContracts[contracts[name]] {
			continue
		}
		c.unitError(UnitWrittenSpan(c.cr, gc.by[name]), "E_POINT_MISMATCH",
			"type parameter %s: %s of `%s` is checked as an amount of a fixed unknown unit, got a reading in %s: pass amounts, a difference of two points, or the reading `… / %s`",
			name, contracts[name], fname, v.point.Text(), scaleSpell(v.point))
	}
}

// genericResultUnit is the unit of a call to a generic function whose
// result is typed by a type parameter: the actual unit it was bound to,
// else its unit in the callee (its clause's) with every type parameter
// substituted; unknown where one is not bound.
func (c *checker) genericResultUnit(gc *genericCall) unitInfo {
	if gc == nil || gc.sym.Type == nil || len(gc.sym.Type.Returns) != 1 {
		return unitUnknown
	}
	name := directTypeParam(gc.sym.Type.Returns[0])
	if name == "" {
		return unitUnknown
	}
	if v, ok := gc.units[name]; ok && v.known {
		if v.point != nil {
			return pointOn(v.point)
		}
		return unitKnown(v.u)
	}
	if gc.sig == nil {
		return unitUnknown
	}
	u, ok := gc.sig.units[name]
	if !ok {
		return unitUnknown
	}
	if s, ok := substituteTypeParams(u, gc.sig.owner, gc.units); ok {
		return unitKnown(s)
	}
	return unitUnknown
}

// rejectTypeListUnits reports a unit clause on a type parameter of a
// group or class (design §16.2): R-11-TYPEPARAM-5 gives a clause where a
// function's signature writes the contract, and the requirement at each
// instantiation of a type is not implemented; the clause is refused
// rather than left unenforced.
func (r *resolver) rejectTypeListUnits(params []parse.TypeParam, owner string) {
	for _, p := range params {
		if p.Unit == nil {
			continue
		}
		r.checkUnitExprNames(p.Unit, true, fmt.Sprintf("the unit of type parameter %s", p.Name.Name))
		r.errorf(p.Unit.Span, "E_TYPE",
			"a unit clause on type parameter %s of %s is not implemented: a clause is checked on a function's type parameters (R-11-TYPEPARAM-5); hold the unit in a function's signature, or give the field a quantity type",
			p.Name.Name, owner)
	}
}
