package check

import (
	"bravac/parse"
	"bravac/scan"
)

// R-01-NUMLIT_TYPE-5 and -6 enforcement (finding #125).
//
// R-01-NUMLIT_TYPE-5: real-typed range bounds (delta D a..b, digits N
// a..b, and bare subtype-of-real bounds) must be real literals — a
// bare integer literal at the bound position is rejected with
// E_REAL_BOUND_NOT_REAL.
//
// R-01-NUMLIT_TYPE-6: every position whose expected type is real
// (delta / digits / subtype-of-real) rejects a bare integer literal
// with E_INT_LITERAL_IN_REAL_CONTEXT. The carve-out is the explicit
// type-conversion form `Voltage(N)` — the integer-literal argument
// to a type-name-as-function call is the documented conversion
// path and is allowed.

// isBareIntLit reports whether e is an integer literal expression at
// its leaf: a direct IntLiteral, or unary `+`/`-` over one. Anything
// compound — identifier, call, member access — returns false because
// the value flowing in is no longer a raw literal that the programmer
// could trivially have written with a decimal point.
func isBareIntLit(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral:
		// the quantity one a unit operand stands for adopts its context's
		// type (unit_erase.go, R-02-UNIT-5)
		return !x.UnitOne
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS || x.Op == scan.PLUS {
			return isBareIntLit(x.X)
		}
	}
	return false
}

// isBareRealLit reports whether e is a real literal expression at
// its leaf, including the conversion form Voltage(0.1) which carries
// the real intent. Identifiers, calls, members, etc. return false.
func isBareRealLit(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.RealLiteral:
		return true
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS || x.Op == scan.PLUS {
			return isBareRealLit(x.X)
		}
	}
	return false
}

// isRealKind reports whether ti is a real-typed kind — delta
// (TkDecimal, i128 fixed-point) or digits (TkReal, IEEE float).
// Subtypes of real bases share the parent's Kind, so this catches
// them too.
func isRealKind(ti *TypeInfo) bool {
	return ti != nil && (ti.Kind == TkDecimal || ti.Kind == TkReal)
}

// emitIntLitInRealContext reports the bare-integer-in-real-context
// diagnostic at the literal's span. The message names the expected
// real type when it can be displayed cleanly.
func (c *checker) emitIntLitInRealContext(lit parse.Expr, declTI *TypeInfo, ctx string) {
	want := "real"
	if declTI != nil {
		if name := c.typeName(declTI); name != "" {
			want = name
		}
	}
	c.errorf(parse.NodeSpan(lit), "E_INT_LITERAL_IN_REAL_CONTEXT",
		"bare integer literal in %s position; expected %s — use a real literal (e.g. 0.0) or an explicit conversion (e.g. %s(0))",
		ctx, want, want)
}

// ruleIntLitInTypedDecl fires for variable / constant / field /
// parameter declarations of the form `name: T = <init>` where T
// resolves to a real-typed kind and `<init>` is a bare integer
// literal.
func (c *checker) ruleIntLitInTypedDecl(typExpr parse.TypeExpr, init parse.Expr, ctx string) {
	if init == nil || typExpr == nil {
		return
	}
	c.ruleNamedNumberExact(typExpr, init) // finding #418, R-02-NAMEDNUM-4
	if cv := c.cr.UnitConversions[init]; cv != nil && cv.Static && isBareRealLit(init) {
		// `3 * Day to Week`: a static conversion, judged by its value
		// against the slot's grid (R-02-UNIT-10)
		if declTI := c.lookupTypeExprName(typExpr); declTI != nil && isIntegerKind(declTI) {
			c.checkStaticConversion(init, declTI)
			return
		}
	}
	if isBareRealLit(init) {
		// R-02-CONV-1: a real literal takes no integer type; there is
		// no implicit conversion (`c: Cost = 14.5` with Cost 0..100).
		if declTI := c.lookupTypeExprName(typExpr); declTI != nil && isIntegerKind(declTI) {
			c.errorf(parse.NodeSpan(init), "E_TYPE",
				"real literal in %s position; %s is an integer type and there is no implicit conversion (R-02-CONV-1)",
				ctx, c.typeName(declTI))
		}
		return
	}
	if !isBareIntLit(init) {
		if c.isIntNamedNumber(init) { // R-02-NAMEDNUM-3 (#431)
			if declTI := c.lookupTypeExprName(typExpr); isRealKind(declTI) {
				c.emitIntNamedNumberInRealContext(init, declTI, ctx)
			}
		}
		return
	}
	declTI := c.lookupTypeExprName(typExpr)
	if !isRealKind(declTI) {
		return
	}
	c.emitIntLitInRealContext(init, declTI, ctx)
}

// ruleIntLitInGroupFieldDefaults fires E_INT_LITERAL_IN_REAL_CONTEXT
// for each field of a group declaration whose declared type is real
// and whose default value is a bare integer literal.
func (c *checker) ruleIntLitInGroupFieldDefaults(gd *parse.GroupDecl) {
	if gd == nil {
		return
	}
	for i := range gd.Fields {
		f := &gd.Fields[i]
		if f.Default == nil {
			continue
		}
		c.ruleIntLitInTypedDecl(f.Typ, f.Default,
			"field "+gd.Name.Name+"."+f.Name.Name+" default")
	}
}

// ruleIntLitInParamDefaults fires for each parameter whose declared
// type is real and whose default is a bare integer literal.
func (c *checker) ruleIntLitInParamDefaults(fd *parse.FunctionDecl) {
	if fd == nil {
		return
	}
	for i := range fd.Params {
		p := &fd.Params[i]
		if p.Default == nil {
			continue
		}
		c.ruleIntLitInTypedDecl(p.Typ, p.Default,
			"parameter "+p.Name.Name+" default")
	}
}

// ruleIntLitInReturn fires for each return-statement value that is a
// bare integer literal when the enclosing function's matching return
// position is real-typed.
func (c *checker) ruleIntLitInReturn(st *parse.ReturnStmt) {
	if st == nil || c.currentFn == nil {
		return
	}
	returns := c.currentFn.Returns
	for i, v := range st.Values {
		if i >= len(returns) {
			break
		}
		c.ruleIntLitInTypedDecl(returns[i], v,
			"return value of "+c.currentFn.Name.Name)
	}
}

// ruleIntLitInCompoundAssign fires for `v += <IntLit>` etc. where v is
// real-typed. The LHS's TypeOf carries the resolved type; the same
// rule applies to all compound operators including `/=` (the existing
// rule_compound_divide check still bars `/=` on integer types and is
// orthogonal to this one).
func (c *checker) ruleIntLitInCompoundAssign(st *parse.CompoundAssignStmt) {
	if st == nil || st.RHS == nil || st.LHS == nil {
		return
	}
	if !isBareIntLit(st.RHS) {
		if c.isIntNamedNumber(st.RHS) { // R-02-NAMEDNUM-3 (#431)
			if lhsTI := c.cr.TypeOf[st.LHS]; isRealKind(lhsTI) {
				c.emitIntNamedNumberInRealContext(st.RHS, lhsTI, "compound-assign RHS")
			}
		}
		return
	}
	lhsTI := c.cr.TypeOf[st.LHS]
	if !isRealKind(lhsTI) {
		return
	}
	c.emitIntLitInRealContext(st.RHS, lhsTI, "compound-assign RHS")
}

// ruleIntLitInBinaryOp catches mixed-type arithmetic and comparison
// where one operand is real-typed and the other is a bare integer
// literal: `v + 1`, `v > 0`, `v == 0.5` etc. Either operand may be
// the literal; symmetric.
func (c *checker) ruleIntLitInBinaryOp(e *parse.BinaryExpr) {
	if e == nil {
		return
	}
	leftLit := isBareIntLit(e.Left)
	rightLit := isBareIntLit(e.Right)
	// R-02-NAMEDNUM-3 (#431): an integer named number is an integer too.
	if !leftLit && !rightLit && e.Op != scan.STARSTAR {
		for _, pair := range [][2]parse.Expr{{e.Left, e.Right}, {e.Right, e.Left}} {
			if c.isIntNamedNumber(pair[0]) {
				if other := c.cr.TypeOf[pair[1]]; isRealKind(other) && other != typeReal {
					c.emitIntNamedNumberInRealContext(pair[0], other, "binary operand")
					return
				}
			}
		}
	}
	if leftLit == rightLit {
		return
	}
	var litExpr parse.Expr
	var otherTI *TypeInfo
	if leftLit {
		litExpr = e.Left
		otherTI = c.cr.TypeOf[e.Right]
	} else {
		litExpr = e.Right
		otherTI = c.cr.TypeOf[e.Left]
	}
	if !isRealKind(otherTI) {
		return
	}
	// Findings #224 / #314: `**` takes an INTEGER exponent by design —
	// exponentiation is repeated multiplication, and a delta base
	// *requires* a non-negative integer-literal exponent (#224,
	// ruleRealExponent owns that position's checks). The exponent slot
	// is therefore never a "real context": `2.0 ** 3` and `coord ** 2`
	// are correct. The old carve-out keyed on IsExact(TypeOf[Left]),
	// which missed a bare real-literal base (typed as the generic real
	// singleton) and every digits base — the same expression was
	// accepted as a module-const initializer but rejected inside a
	// function body (#314).
	if e.Op == scan.STARSTAR && rightLit {
		return
	}
	c.emitIntLitInRealContext(litExpr, otherTI, "binary operand")
}

// ruleIntLitInCallArgs catches `f(0)` where f's parameter at that
// position is real-typed. The carve-out for type-name-as-function
// conversion calls (Voltage(0), Currency(N)) is handled by skipping
// when the callee resolves to a SymType: conversions accept
// integer-literal arguments by design.
func (c *checker) ruleIntLitInCallArgs(call *parse.CallExpr) {
	if call == nil || call.Func == nil {
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil {
		return
	}
	// Conversion form — type-name-as-function. Allowed for any
	// numeric source; the conversion is the documented path.
	if sym.Kind == SymType {
		return
	}
	if sym.Kind != SymFunction {
		return
	}
	// Pull parameter declarations from the resolved overload when
	// available; fall back to the canonical sym. Overload may not
	// be populated yet at the rule pass — fall back gracefully.
	target := sym
	if ov, ok := c.cr.Overload[call]; ok && ov != nil {
		target = ov
	}
	fd, ok := target.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil {
		return
	}
	// Walk positional and named arguments side-by-side with the
	// declared parameter list. For named args, match by name; for
	// positional, by index.
	byName := make(map[string]*parse.Parameter, len(fd.Params))
	for i := range fd.Params {
		byName[fd.Params[i].Name.Name] = &fd.Params[i]
	}
	for i, a := range call.Args {
		var pd *parse.Parameter
		if a.Name.Name != "" {
			pd = byName[a.Name.Name]
		} else if i < len(fd.Params) {
			pd = &fd.Params[i]
		}
		if pd == nil {
			continue
		}
		c.ruleIntLitInTypedDecl(pd.Typ, a.Value,
			"argument "+pd.Name.Name+" of "+fd.Name.Name)
	}
}

// ruleRealBoundNotReal enforces R-01-NUMLIT_TYPE-5: the LOW..HIGH
// bounds of a real-typed range declaration (delta / digits) must be
// real literals; bare integer literals at the bound position are
// rejected with E_REAL_BOUND_NOT_REAL.
//
// Two declaration shapes carry the bounds:
//   - TypeDecl whose Body is *ExactType (delta) or *ApproxType (digits)
//     — bounds live on the body.
//   - SubtypeDecl `type Sub is Voltage -5..5` whose Parent resolves
//     to a real-typed symbol — bounds live on the SubtypeDecl.
func (c *checker) ruleRealBoundNotReal(d parse.Decl) {
	switch x := d.(type) {
	case *parse.TypeDecl:
		switch body := x.Body.(type) {
		case *parse.ExactType:
			c.checkRealBound(body.Low, "delta")
			c.checkRealBound(body.High, "delta")
		case *parse.ApproxType:
			c.checkRealBound(body.Low, "digits")
			c.checkRealBound(body.High, "digits")
		}
	case *parse.SubtypeDecl:
		// The parent must resolve to a real-typed symbol for the
		// bound-must-be-real rule to apply. An integer-typed parent
		// (e.g. `Index 1..999`) accepts integer bounds.
		parentTI := c.lookupTypeExprName(x.Parent)
		if !isRealKind(parentTI) {
			return
		}
		c.checkRealBound(x.Low, "real-subtype")
		c.checkRealBound(x.High, "real-subtype")
	}
}

// checkRealBound emits E_REAL_BOUND_NOT_REAL when the bound
// expression is a bare integer literal. A nil bound (open range —
// not produced by current parsers for these shapes) is silently
// skipped. Non-literal bound expressions (e.g. a named constant) are
// also tolerated: the rule targets the writability mistake of
// `-10..10` vs `-10.0..10.0` specifically.
func (c *checker) checkRealBound(bound parse.Expr, kind string) {
	if bound == nil {
		return
	}
	if !isBareIntLit(bound) {
		return
	}
	c.errorf(parse.NodeSpan(bound), "E_REAL_BOUND_NOT_REAL",
		"%s range bound must be a real literal; got bare integer — write `-10.0..10.0` or `-1e3..1e3`",
		kind)
}

// isIntegerKind reports whether ti is an integer type: an integer
// range, Byte or Integral.
func isIntegerKind(ti *TypeInfo) bool {
	for p := ti.Parent; p != nil; p = p.Parent {
		if isRealKind(p) {
			return false // a subtype of a real type (`Voltage -5.0..5.0`)
		}
	}
	if ti.HasRealBounds || ti.DecScale != 0 {
		return false
	}
	switch ti.Kind {
	case TkRange, TkByte, TkIntegral, TkCountable:
		return true
	}
	return false
}
