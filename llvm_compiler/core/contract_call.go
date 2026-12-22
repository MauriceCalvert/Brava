package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// A call of a contract's function in a generic instance (findings #1392, #1366,
// R-06-COMPOSE-1). `describe(v: T: Vehicle)` calls `Vehicles.name(v)`, a function
// the contract declares without a body; the instance for `T = Car` has a value of
// the class, so the call is the call of the function with a body whose first
// parameter is that class: a direct call, no dispatch (the lowerer's
// `contractImpl` reads the same way). The core is monomorphic, so the choice is
// made at translation, per instance.

// contractImpl is the function with a body that implements the contract function
// sym for the value c's first argument has (its type is a class or group of this
// unit or of a loaded package); nil when sym is no contract function or no one
// function qualifies (none, or several: the call is then not chosen by name).
func (t *translator) contractImpl(sym *check.Symbol, c *parse.CallExpr) *check.Symbol {
	fd := declFn(sym)
	if t.proof || fd == nil || fd.Body != nil || fd.IsExternal || fd.IsSeparate || fd.IntrinsicName != "" ||
		len(c.Args) == 0 || len(c.Args) != len(fd.Params) || sym.Type == nil || sym.Type.Kind != check.TkFunc ||
		len(sym.Type.Params) == 0 || sym.Type.Params[0] == nil || sym.Type.Params[0].Kind != check.TkContract {
		return nil
	}
	at := t.typeOf(c.Args[0].Value)
	if at == nil || (at.Kind != check.TkClass && at.Kind != check.TkGroup) {
		return nil
	}
	want := check.DisplayName(t.cr, at)
	var found *check.Symbol
	n := 0
	consider := func(d *parse.FunctionDecl) {
		if d == fd || d.Body == nil || d.Name.Name != fd.Name.Name || len(d.Params) != len(fd.Params) || d.IsExternal || d.IsSeparate || d.IntrinsicName != "" {
			return
		}
		cr := t.crOf(d)
		s := cr.Symbols[d]
		if s == nil || s.Type == nil || s.Type.Kind != check.TkFunc || len(s.Type.Params) != len(d.Params) ||
			hasTypeParam(s.Type, map[*check.TypeInfo]bool{}) {
			return
		}
		p0 := s.Type.Params[0]
		if p0 == nil || (p0 != at && check.DisplayName(cr, p0) != want) {
			return
		}
		found = s
		n++
	}
	for d := range t.fnName {
		consider(d)
	}
	for d := range t.others {
		if t.fnName[d] == "" {
			consider(d)
		}
	}
	if n != 1 {
		return nil
	}
	return found
}

// proofContractOp is the one contract function of ms (a function the contract declares without a
// body, over the contract type) that a call c of a generic body names; nil when none or several.
//
// It is a resolution beside the checker's, on purpose: the checker records a callee (cr.Overload)
// only for a call whose function is a bare identifier (resolveOverload takes the IdentExpr), so a
// package-qualified call `Shapes.sides(s)` has no recorded resolution to read, and the bare call
// proves only because that record exists. Recording qualified calls there would change the callee
// every later pass sees for every qualified call (lowering included), a checker change of its own.
// The choice here is the contract's own signature, which an implementation's `ensure` can only
// strengthen, so assuming it is sound.
func (t *translator) proofContractOp(ms []*check.Symbol, c *parse.CallExpr) *check.Symbol {
	var found *check.Symbol
	for _, m := range ms {
		fd := declFn(m)
		if m == nil || m.Kind != check.SymFunction || fd == nil || fd.Body != nil || fd.IsExternal || fd.IsSeparate ||
			fd.IntrinsicName != "" || len(c.Args) != len(fd.Params) || m.Type == nil || m.Type.Kind != check.TkFunc ||
			len(m.Type.Params) == 0 || m.Type.Params[0] == nil || m.Type.Params[0].Kind != check.TkContract {
			continue
		}
		if found != nil {
			return nil
		}
		found = m
	}
	return found
}

// callResultHint: the type the checker recorded for the call c, else the type of the binding the
// call initialises (`total: Score = items.sum(it)`); nil when neither is known. It reads the
// recorded types directly, so it is safe inside the call's own callee resolution.
func (t *translator) callResultHint(c *parse.CallExpr) *check.TypeInfo {
	if ti := t.cr.TypeOf[c]; ti != nil && ti.Kind != check.TkBad {
		return ti
	}
	if t.hintCall == c {
		return t.hintTy
	}
	if n := len(c.Args); n > 1 {
		// the field argument of `sum` / `average`: its type is the result type parameter
		if ti := t.cr.TypeOf[c.Args[n-1].Value]; ti != nil && ti.Kind != check.TkBad && ti.Kind != check.TkFunc {
			return ti
		}
		// an element-bound argument (`it`, a field name, `it.field`) has the type the element gives it
		if ti := t.elemArgType(t.cr.TypeOf[c.Args[0].Value], c.Args[n-1].Value); ti != nil {
			return ti
		}
	}
	return nil
}

// elemArgType: the type of an element-bound Query argument (`it`, a field name, `it.field`) over a
// collection of type recv; nil for any other expression.
func (t *translator) elemArgType(recv *check.TypeInfo, arg parse.Expr) *check.TypeInfo {
	if recv == nil {
		return nil
	}
	et := typeArg(recv, recv.Elem, 0)
	if et == nil {
		return nil
	}
	field := func(name string) *check.TypeInfo {
		for _, f := range et.Fields {
			if f.Name == name {
				return f.Type
			}
		}
		return nil
	}
	switch x := arg.(type) {
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok && id.Name.Name == "it" && t.cr.Refs[id] == nil {
			return field(x.Member.Name)
		}
	case *parse.IdentExpr:
		if t.cr.Refs[x] == nil {
			if x.Name.Name == "it" {
				return et
			}
			return field(x.Name.Name)
		}
	}
	return nil
}

// listRangeConversion: a List of one integer range bound to a List of another (a stream's exact
// intermediate bound committed to a `List(Tiny)`, R-02-SUBTYPE_ASSIGN-4). Each element is bound
// to the target range through an integral, so the run raises RangeOverflow at the first element
// that does not fit (the range check of a binding, R-02-ARITH-4).
func (t *translator) listRangeConversion(e parse.Expr, ti *check.TypeInfo) (string, bool) {
	if t.proof || ti == nil || ti.Kind != check.TkSequence {
		return "", false
	}
	if c, ok := e.(*parse.CallExpr); ok {
		if id, ok := c.Func.(*parse.IdentExpr); ok && id.Name.Name == "List" {
			return "", false
		}
	}
	te := typeArg(ti, ti.Elem, 0)
	if te == nil || !isIntLike(te) || te.Kind == check.TkIntegral {
		return "", false
	}
	tt := t.ty(te, e)
	at := t.cr.TypeOf[e]
	if at != nil && at.Kind == check.TkSequence {
		ae := typeArg(at, at.Elem, 0)
		if ae == nil || !isIntLike(ae) || ae.Kind == check.TkIntegral || fmt.Sprint(t.ty(ae, e)) == fmt.Sprint(tt) {
			return "", false
		}
	} else {
		// an untyped stream result (`xs.select(f * 10)`, whose element type is an exact intermediate)
		c, ok := e.(*parse.CallExpr)
		if !ok {
			return "", false
		}
		m, ok := c.Func.(*parse.MemberExpr)
		if !ok || m.Member.Name != "select" {
			return "", false
		}
	}

	name := t.helperName("convlist", ti)
	if !t.genDone[name] {
		t.genDone[name] = true
		one := eVal(valInt(big.NewInt(1)))
		t.gen = append(t.gen, fn(name, []T{param("s", tyList(tyIntegral), false)}, tyList(tt), nil, nil, []T{
			sDecl("r", tyList(tt), eVal(valList(nil))),
			sDecl("j", tyIntegral, one),
			sWhile(eVal(valBool(true)), nil, []T{
				sCond(ePrim("lt", ePrim("count", eVar("s")), eVar("j")), []T{sExit}, nil),
				sDecl("v", tyIntegral, ePrim("index", eVar("s"), eVar("j"))),
				sDecl("w", tt, eVar("v")),
				sAssign("r", ePrim("append", eVar("r"), eVar("w"))),
				sAssign("j", ePrim("add", eVar("j"), one)),
			}),
			sRet(eVar("r")),
		}))
	}
	return name, true
}

// bareReturnIn: b holds a `return` with no value (one that would end a procedure early).
func bareReturnIn(b *parse.Block) bool {
	found := false
	parse.Walk(b, func(n parse.Node) {
		if r, ok := n.(*parse.ReturnStmt); ok && len(r.Values) == 0 {
			found = true
		}
	})
	return found
}
