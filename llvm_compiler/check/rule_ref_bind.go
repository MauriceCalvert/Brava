package check

import (
	"fmt"

	"bravac/parse"
	"bravac/scan"
)

// R-08-CHECK-2 (finding #536): the compiler rejects any access to an `@`
// value not guarded by a `?` check. Binding an `@T` where a plain `T` is
// expected — an initialiser, an assignment, a return value, a call
// argument, a constructor field, an operand — is such an access: the
// unsafe direction `@T` → `T` requires the guard (R-08-PROMOTE-2). The
// rule walk carries the narrowing of `?` guards, so the check lives here;
// the main pass's bindCompatible judges only that the element binds.

// unguardedRef reports whether e is an `@T` value that no `?` guard
// narrows at this point of the rule walk.
func (c *checker) unguardedRef(e parse.Expr) bool {
	if e == nil || isNoneLit(e) {
		return false
	}
	switch e.(type) {
	case *parse.BinaryExpr, *parse.UnaryExpr, *parse.ConcatExpr:
		// An operator's result: its operands are checked themselves
		// (ruleRefOperand); the main pass may type `ref + 1` as `@T`.
		return false
	}
	return isRefType(c.narrowedExprType(e)) && !c.isGuarded(e)
}

// expectsPlain reports whether a slot of type to takes a plain value: a
// concrete type that is not itself a reference. Type parameters and
// contracts accept an `@T` as their argument, and an unresolved slot is
// left to the other checks.
func expectsPlain(to *TypeInfo) bool {
	if to == nil {
		return false
	}
	switch to.Kind {
	case TkBad, TkRef, TkTypeParam, TkContract, TkPackage, TkUnit:
		return false
	}
	return true
}

// ruleRefBind reports E_REF_UNCHECKED when the unguarded `@T` value e is
// bound to a slot of the plain type to. what names the slot.
func (c *checker) ruleRefBind(e parse.Expr, to *TypeInfo, what string) {
	if !expectsPlain(to) {
		return
	}
	if call, ok := e.(*parse.CallExpr); ok {
		// A yield call is its stream (R-11-YIELD-1), which the checker
		// types by its element: a stream of `@T` bound to a sequence slot
		// is no unguarded reference (FX8).
		if fd := c.calleeDecl(call); fd != nil && fd.Yields {
			if v := LibraryCollectionView(to); v != nil && (v.Kind == TkSequence || v.Kind == TkSet || IsIterableContract(c.cr, to)) {
				return
			}
		}
	}
	if !c.unguardedRef(e) {
		c.markNarrowedMember(e)
		return
	}
	c.errorf(parse.NodeSpan(e), "E_REF_UNCHECKED",
		"%s expects %s, got an unguarded %s; guard it with `?` first (R-08-CHECK-2)",
		what, c.bindTypeName(to), c.bindTypeName(c.narrowedExprType(e)))
}

// markNarrowedMember records a guarded `@T` field path used as a plain
// T (finding #585) so the lowerer reads the field's payload.
func (c *checker) markNarrowedMember(e parse.Expr) {
	m, ok := e.(*parse.MemberExpr)
	if !ok {
		return
	}
	t := c.cr.TypeOf[m]
	if t == nil || t.Kind != TkRef || t.Elem == nil || t.RawAddress || !c.isGuarded(m) {
		return
	}
	if c.cr.NarrowedMembers == nil {
		c.cr.NarrowedMembers = map[*parse.MemberExpr]*TypeInfo{}
	}
	c.cr.NarrowedMembers[m] = t.Elem
}

// ruleRefOperand reports E_REF_UNCHECKED when an operand of an operator
// is an unguarded `@T` value: every operator works on the value itself.
func (c *checker) ruleRefOperand(e parse.Expr, op string) {
	if !c.unguardedRef(e) {
		c.markNarrowedMember(e)
		return
	}
	c.errorf(parse.NodeSpan(e), "E_REF_UNCHECKED",
		"operand of %s is an unguarded %s; guard it with `?` first (R-08-CHECK-2)",
		op, c.bindTypeName(c.narrowedExprType(e)))
}

// ruleRefCallArgs applies ruleRefBind to each argument of a call to a
// statically known function (the chosen overload), and to the fields of
// a group or class constructor.
func (c *checker) ruleRefCallArgs(call *parse.CallExpr) {
	if c.isFunctionValueCall(call) {
		return
	}
	sym := c.cr.Overload[call]
	if sym == nil {
		if s := c.callTargetSym(call); s != nil && s.Kind == SymFunction && len(s.Overloads) == 0 {
			sym = s
		}
	}
	if sym != nil && sym.Kind == SymFunction && sym.Type != nil && sym.Type.Kind == TkFunc {
		fd, ok := sym.Decl.(*parse.FunctionDecl)
		if !ok {
			return
		}
		for i := range fd.Params {
			if i >= len(sym.Type.Params) {
				break
			}
			if a := c.argForParam(call, fd, i); a != nil {
				c.ruleRefBind(a, sym.Type.Params[i],
					fmt.Sprintf("argument %s of %q", fd.Params[i].Name.Name, fd.Name.Name))
			}
		}
		return
	}
	// A group or class constructor binds each named argument to its field.
	ti := c.cr.TypeOf[call]
	if ti == nil || (ti.Kind != TkGroup && ti.Kind != TkClass) || len(ti.Fields) == 0 {
		return
	}
	if !c.isTypeCallee(call.Func) {
		return
	}
	for _, a := range call.Args {
		if a.Name.Name == "" {
			continue
		}
		for _, f := range ti.Fields {
			if f.Name == a.Name.Name {
				c.ruleRefBind(a.Value, f.Type, fmt.Sprintf("field %q", f.Name))
				break
			}
		}
	}
}

// isTypeCallee reports whether f names a type (a constructor call).
func (c *checker) isTypeCallee(f parse.Expr) bool {
	var sym *Symbol
	switch x := f.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[x]
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			if pkg := c.cr.Refs[id]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
				sym = pkg.Members.Lookup(x.Member.Name)
			}
		}
	case *parse.CallExpr:
		return c.isTypeCallee(x.Func) // a generic instance `Pair(K, V)(...)`
	}
	return sym != nil && sym.Kind == SymType
}

// ruleRefBinaryOperands applies ruleRefOperand to both operands of a
// binary operator other than `and` / `or` (whose guards narrow, and whose
// operands are conditions checked as such). A comparison against NONE is
// ruleRefNoneCompare's.
func (c *checker) ruleRefBinaryOperands(bin *parse.BinaryExpr) {
	if bin == nil || isNoneLit(bin.Left) || isNoneLit(bin.Right) {
		return
	}
	switch bin.Op {
	case scan.KW_AND, scan.KW_OR:
		c.ruleRefOperand(bin.Left, refOpSpelling(bin.Op))
		return
	}
	c.ruleRefOperand(bin.Left, refOpSpelling(bin.Op))
	c.ruleRefOperand(bin.Right, refOpSpelling(bin.Op))
}

// ruleRefReturn binds each value of a return statement to the enclosing
// function's declared return type.
func (c *checker) ruleRefReturn(st *parse.ReturnStmt) {
	fd := c.currentFn
	if fd == nil || fd.Yields {
		return
	}
	sym := c.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != len(st.Values) {
		return
	}
	for i, v := range st.Values {
		c.ruleRefBind(v, sym.Type.Returns[i], fmt.Sprintf("return value of %q", fd.Name.Name))
	}
}

// refOpSpelling renders an operator token as written in source.
func refOpSpelling(k scan.TokenKind) string {
	switch k {
	case scan.PLUS:
		return "`+`"
	case scan.MINUS:
		return "`-`"
	case scan.STAR:
		return "`*`"
	case scan.SLASH:
		return "`/`"
	case scan.STARSTAR:
		return "`**`"
	case scan.EQEQ:
		return "`==`"
	case scan.SLASHEQ:
		return "`<>`"
	case scan.LT:
		return "`<`"
	case scan.GT:
		return "`>`"
	case scan.LTEQ:
		return "`<=`"
	case scan.GTEQ:
		return "`>=`"
	case scan.KW_MOD:
		return "`mod`"
	case scan.KW_IN:
		return "`in`"
	}
	return "`" + tokenSymbol(k) + "`"
}
