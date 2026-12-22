package check

import (
	"fmt"

	"bravac/parse"
)

// R-02-CONV-7 in a generic body (finding #3496). A value of a concrete real
// type placed where a type parameter is required (a binding, an argument, a
// return, a field, an element, `Ok(...)`) is a conversion into a type the body
// does not know: the parameter may be a narrower float format or a coarser
// delta. The conversion would not round in the body but would in some
// instance, so it is written as `round(x, to = U, mode = m)` in the body, once.

// genericNarrowing is the one judge of "expression e enters a slot of type
// to" (R-02-CONV-7 in a generic body, #3496): reports, once per expression,
// a concrete real value entering a type parameter. Every site calls it with
// the slot's type: a binding, an assignment, a return, a yield, and each
// argument or member that a resolved callee or constructor stores.
func (c *checker) genericNarrowing(e parse.Expr, from, to *TypeInfo, what string) bool {
	if from == nil || to == nil || to.Kind != TkTypeParam || from.Kind == TkBad {
		return false
	}
	if !genericNarrowingSource(from) || isLiteralNumber(e) {
		return false
	}
	if c.narrowSeen[e] {
		return true
	}
	if c.narrowSeen == nil {
		c.narrowSeen = map[parse.Expr]bool{}
	}
	c.narrowSeen[e] = true
	c.errorf(parse.NodeSpan(e), "E_CONVERSION_INEXACT",
		"%s: a %s value stored in type parameter %s is a conversion into a type this body does not know (a narrower format or a coarser step); a conversion never rounds: write round(x, to = %s, mode = m) (R-02-CONV-7)",
		what, c.typeName(from), to.ParamName, to.ParamName)
	return true
}

// genericNarrowingSource: a delta type, or a float wider than a single.
func genericNarrowingSource(from *TypeInfo) bool {
	switch {
	case from.Kind == TkDecimal:
		return true
	case IsApproximate(from):
		return from.FloatDigits == 0 || from.FloatDigits > 6
	}
	return false
}

// isLiteralNumber: a number literal, possibly negated, is judged by its value.
func isLiteralNumber(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.RealLiteral, *parse.IntLiteral:
		return true
	case *parse.UnaryExpr:
		return isLiteralNumber(x.X)
	}
	return false
}

// calleeSymbol is the function a call resolved to (after overload
// resolution), nil for a constructor, a member call or an unresolved name.
func (c *checker) calleeSymbol(call *parse.CallExpr) *Symbol {
	if ov := c.cr.Overload[call]; ov != nil && (ov.Decl != nil || len(ov.Sigs) > 0) {
		return ov
	}
	if id, ok := call.Func.(*parse.IdentExpr); ok {
		if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymFunction {
			return sym
		}
	}
	return nil
}

// judgeCallArgs judges each argument of call against the type its callee
// requires of it, the callee's type parameters bound by subst: a parameter
// whose type becomes a type parameter of this body takes its value into it.
func (c *checker) judgeCallArgs(call *parse.CallExpr, cand *Symbol, subst map[string]*TypeInfo) bool {
	params := c.argParamTypes(call, cand)
	reported := false
	for i, pt := range params {
		if pt == nil || !mentionsTypeParam(pt) {
			continue
		}
		want := c.substituteInstance(pt, subst)
		if pt.Kind == TkTypeParam && subst[pt.ParamName] == nil {
			continue // not bound: the callee's own parameter, not ours
		}
		a := call.Args[i].Value
		if c.genericNarrowing(a, c.cr.TypeOf[a], want, argumentName(call.Args[i].Name.Name, i)) {
			reported = true
		}
	}
	return reported
}

// ruleGenericCallArgs: a call's arguments bind the callee's type parameters
// in order (the first binding wins); a later argument then enters the type
// an earlier one fixed, `append(items, x)` with items a List(U).
func (c *checker) ruleGenericCallArgs(call *parse.CallExpr) {
	cand := c.calleeSymbol(call)
	if cand == nil {
		return
	}
	params := c.argParamTypes(call, cand)
	subst := map[string]*TypeInfo{}
	for i, pt := range params {
		if pt != nil {
			unifyTypeParamsAny(collectionViewKV(pt), collectionViewKV(c.cr.TypeOf[call.Args[i].Value]), subst)
		}
	}
	c.judgeCallArgs(call, cand, subst)
}

// entersViaCall: the call e bound to slot `to` takes the callee's type
// parameters from the slot (`items: List(U) = make(x)`), then each argument
// and member is judged against what the callee, the group, the class or the
// union arm stores it in.
func (c *checker) entersViaCall(e parse.Expr, to *TypeInfo) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok || to == nil {
		return false
	}
	if cand := c.calleeSymbol(call); cand != nil && cand.Type != nil && len(cand.Type.Returns) == 1 {
		subst := map[string]*TypeInfo{}
		unifyTypeParamsAny(collectionViewKV(cand.Type.Returns[0]), collectionViewKV(to), subst)
		return len(subst) > 0 && c.judgeCallArgs(call, cand, subst)
	}
	return c.entersViaConstruction(call, to)
}

// entersViaConstruction: `Holder(item = x)`, `Ok(x)`: the members of the
// slot's own type, a union arm or a group or class, in its instance.
func (c *checker) entersViaConstruction(call *parse.CallExpr, to *TypeInfo) bool {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	var fields []Field
	for _, cs := range to.Cases {
		if cs.Name == id.Name.Name {
			fields = cs.Fields
		}
	}
	if fields == nil && (to.Kind == TkGroup || to.Kind == TkClass) {
		if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymType && sym.Type != nil &&
			(sym.Type == to || c.cr.GenericBase(to) == sym.Type) {
			fields = to.Fields
		}
	}
	if fields == nil && (to.Kind == TkSequence || to.Kind == TkSet) {
		return c.entersCollection(call, id, to)
	}
	reported := false
	for i, a := range call.Args {
		var want *TypeInfo
		for j, f := range fields {
			if (a.Name.Name != "" && f.Name == a.Name.Name) || (a.Name.Name == "" && i == j) {
				want = f.Type
			}
		}
		if want != nil && c.genericNarrowing(a.Value, c.cr.TypeOf[a.Value], want, memberName(a.Name.Name, id.Name.Name)) {
			reported = true
		}
	}
	return reported
}

// checkYieldValues judges each value a yield statement produces against the
// yield type of the enclosing function (#3496).
func (c *checker) checkYieldValues(st *parse.YieldStmt) {
	c.checkExpr(st.Value)
	for _, v := range st.More {
		c.checkExpr(v)
	}
	fd := c.currentFn
	if fd == nil || !fd.Yields {
		return
	}
	sym := c.cr.Symbols[fd]
	if sym == nil || sym.Type == nil {
		return
	}
	vals := append([]parse.Expr{st.Value}, st.More...)
	for i, v := range vals {
		if i >= len(sym.Type.Returns) {
			return
		}
		want := sym.Type.Returns[i]
		if want != nil && want.Kind == TkSequence && len(sym.Type.Returns) == 1 {
			want = seqElementType(want)
		}
		c.genericNarrowing(v, c.cr.TypeOf[v], want, "yield value of "+fd.Name.Name)
	}
}

// calleeIdent returns the identifier a call names.
func calleeIdent(call *parse.CallExpr, ok bool) (*parse.IdentExpr, bool) {
	if !ok || call == nil {
		return nil, false
	}
	id, isID := call.Func.(*parse.IdentExpr)
	return id, isID
}

// argParamTypes is the type each argument of call must have at cand: its
// declared parameters, or a built-in's signature (universe_sigs.go).
func (c *checker) argParamTypes(call *parse.CallExpr, cand *Symbol) []*TypeInfo {
	if cand.Decl == nil && len(cand.Sigs) > 0 {
		sig := c.builtinSigFor(call, cand)
		out := make([]*TypeInfo, len(call.Args))
		for i := range call.Args {
			if sig != nil && i < len(sig.Params) {
				out[i] = sig.Params[i]
			}
		}
		return out
	}
	return callParamTypes(call, cand)
}

// builtinSigFor picks the signature of a built-in whose first parameter has
// the receiver's kind (a Map or a List for `put`).
func (c *checker) builtinSigFor(call *parse.CallExpr, cand *Symbol) *TypeInfo {
	if len(call.Args) == 0 {
		return nil
	}
	recv := collectionViewKV(c.cr.TypeOf[call.Args[0].Value])
	for _, sig := range cand.Sigs {
		if recv != nil && sig.Params[0].Kind == recv.Kind &&
			(sig.Params[0].GenericName == "" || sig.Params[0].GenericName == recv.GenericName) {
			return sig
		}
	}
	return nil
}

// entersCollection: `List(x, y)` or `Set(x)` bound to a List(U) or Set(U)
// slot: the callee is the collection's own type, and each argument is an
// element the collection holds.
func (c *checker) entersCollection(call *parse.CallExpr, id *parse.IdentExpr, to *TypeInfo) bool {
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymType {
		return false
	}
	reported := false
	for _, a := range call.Args {
		if c.genericNarrowing(a.Value, c.cr.TypeOf[a.Value], seqElementType(to), "element") {
			reported = true
		}
	}
	return reported
}

// argumentName names argument i of a call in a diagnostic.
func argumentName(name string, i int) string {
	if name == "" {
		return fmt.Sprintf("argument %d", i+1)
	}
	return "argument " + name
}

// memberName names the member a construction argument fills in a diagnostic.
func memberName(name, construct string) string {
	if name == "" {
		return "member of " + construct
	}
	return "member " + name
}
