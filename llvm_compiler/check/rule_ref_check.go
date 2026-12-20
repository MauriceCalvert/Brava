package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleRefNoneCompare enforces R-08-CHECK-5: `==` / `<>` against NONE
// is forbidden. The only legal way to test a reference for NONE is
// the `?` postfix operator.
func (c *checker) ruleRefNoneCompare(bin *parse.BinaryExpr) {
	if bin == nil {
		return
	}
	if bin.Op != scan.EQEQ && bin.Op != scan.SLASHEQ {
		return
	}
	if isNoneLit(bin.Left) || isNoneLit(bin.Right) {
		c.errorf(bin.Span, "E_REF_UNCHECKED",
			"compare against NONE via `?` (or `not ref?`), not %s",
			tokenSymbol(bin.Op))
	}
}

// isNoneLit reports whether e is the NONE literal, covering both the
// NoneLit AST node and the IdentExpr("NONE") form produced by the
// scanner for uppercase usage (`NONE` is not a keyword; only `none`
// is, and the corpus uses NONE).
func isNoneLit(e parse.Expr) bool {
	if _, ok := e.(*parse.NoneLit); ok {
		return true
	}
	if id, ok := e.(*parse.IdentExpr); ok && id.Name.Name == "NONE" {
		return true
	}
	return false
}

// ruleSafeNavOnPlain enforces R-08-SAFENAV-2: `?.` is only valid on
// `@T` references. Applying it to a plain (non-reference) value is a
// compile error.
func (c *checker) ruleSafeNavOnPlain(sn *parse.SafeNavExpr) {
	if sn == nil {
		return
	}
	t := c.narrowedExprType(sn.Object)
	if t == nil || t.Kind == TkBad {
		return
	}
	if t.Kind != TkRef {
		c.errorf(sn.Span, "E_TYPE",
			"`?.` requires an `@T` operand")
	}
}

// isRefType reports whether t is a known reference type.
func isRefType(t *TypeInfo) bool {
	return t != nil && t.Kind == TkRef
}

// ruleMemberField checks a field read `x.f` (not the callee of a call).
// A read of a field the group or class does not declare is E_TYPE; a
// read through an `@G` not narrowed by a `?` guard is E_REF_UNCHECKED
// (R-08-CHECK-2: the compiler rejects any access to an `@` value not
// guarded by a `?` check).
func (c *checker) ruleMemberField(m *parse.MemberExpr) {
	ot := c.cr.TypeOf[m.Object]
	if ot == nil {
		return
	}
	ref := ot.Kind == TkRef
	if ref {
		ot = ot.Elem
	}
	if ot != nil && !ref && (ot.Kind == TkSequence || ot.Kind == TkSet || ot.Kind == TkCollection) {
		// A collection declares no fields: `xs.x` outside a call names
		// nothing (its functions are called, `xs.count()`), so it is the
		// undeclared-field E_TYPE (finding #641).
		c.errorf(m.Member.Span, "E_TYPE",
			"%s has no field %q", c.bindTypeName(ot), m.Member.Name)
		return
	}
	if ot != nil && !ref && (isScalarValueKind(ot.Kind) || IsText(ot)) && !c.isTypeNameExpr(m.Object) {
		// A scalar value declares no fields: `k.image`, `k.first` outside
		// a call name nothing. Its queries are functions (`image(k)`,
		// `k.image()`) and its type attributes use `'` (R-02-ATTR-2), so
		// the bare member is the undeclared-field E_TYPE (finding #858).
		c.errorf(m.Member.Span, "E_TYPE",
			"%s has no field %q", c.bindTypeName(ot), m.Member.Name)
		return
	}
	if ot != nil && !ref && (ot.Kind == TkUnion || isResultShape(ot)) {
		// a Result is a union of variants too (Ok, Err): its `value` and
		// `error` are its variants' fields, read under the `when` that
		// narrows to the variant, as any union's (R-05-NARROW-2,
		// finding #2310)
		c.ruleUnionProjection(m, ot)
		return
	}
	if ot == nil || (ot.Kind != TkGroup && ot.Kind != TkClass) || len(ot.Fields) == 0 {
		return
	}
	found := false
	for _, f := range ot.Fields {
		if f.Name == m.Member.Name {
			found = true
			break
		}
	}
	if !found {
		c.errorf(m.Member.Span, "E_TYPE",
			"%s has no field %q", c.bindTypeName(ot), m.Member.Name)
		return
	}
	if ref && !c.isGuarded(m.Object) && !c.rawRecordPlace(m.Object) {
		// (a runtime record's raw address is read like a raw `@Byte`,
		// unguarded: R-16-INTR-17)
		c.errorf(parse.NodeSpan(m), "E_REF_UNCHECKED",
			"field %q read through an `@%s` reference; guard it with `?` first (R-08-CHECK-2)",
			m.Member.Name, c.bindTypeName(ot))
	}
}

// isScalarValueKind reports whether k is a fieldless scalar kind.
func isScalarValueKind(k TypeKind) bool {
	switch k {
	case TkBoolean, TkIntegral, TkCountable, TkReal, TkChar,
		TkByte, TkRange, TkEnum, TkDecimal:
		return true
	}
	return false
}

// isTypeNameExpr reports whether e names a type or package rather than
// a value (`Color.Red`, `Io.x`), so a member on it is not a field read.
// A qualified name (`Pkg.Type`) is judged by its last part.
func (c *checker) isTypeNameExpr(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		return sym == nil || sym.Kind == SymType || sym.Kind == SymPackage
	case *parse.MemberExpr:
		return c.isTypeNameExpr(x.Object)
	}
	return false
}
