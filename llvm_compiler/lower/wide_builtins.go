package lower

import "bravac/parse"

// The exact wide-word primitives of Bits (R-17-BITS-3) are compiler
// built-ins: `multiply_wide`, `add_with_carry` and `subtract_with_borrow`
// are lowered inline at a destructuring whose right-hand side calls
// one, as the rule's implementation note gives them (an i128 product
// split into halves; a sum and difference with their carries), instead
// of a call returning a heap tuple. The Brava bodies in bits.brava
// define the same values and serve every other use.

// wideBuiltinCall returns the primitive a destructuring's right-hand
// side calls ("" when it is none of them) and the call.
func (l *lowerer) wideBuiltinCall(rhs parse.Expr) (string, *parse.CallExpr) {
	x, ok := rhs.(*parse.CallExpr)
	if !ok {
		return "", nil
	}
	sym := l.calleeSym(x)
	if sym == nil {
		return "", nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || len(fd.Params) != len(x.Args) || !l.declaredInBits(fd) {
		return "", nil
	}
	for _, a := range x.Args {
		if a.Mutable || a.From || a.Name.Name != "" {
			return "", nil
		}
	}
	switch sym.Name {
	case "multiply_wide":
		if len(x.Args) == 2 {
			return sym.Name, x
		}
	case "add_with_carry", "subtract_with_borrow":
		if len(x.Args) == 3 {
			return sym.Name, x
		}
	}
	return "", nil
}

// wideBuiltinRegs emits the primitive name over its i64 arguments and
// returns its two i64 results (shared by the old path and the OIR
// emitter).
func (l *lowerer) wideBuiltinRegs(name string, args []string) []string {
	wide := func(reg string) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = zext i64 %s to i128", r, reg)
		return r
	}
	halves := func(v string) (string, string) {
		lo := l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to i64", lo, v)
		sh := l.b.FreshReg()
		l.b.Emit("%s = lshr i128 %s, 64", sh, v)
		hi := l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to i64", hi, sh)
		return hi, lo
	}
	switch name {
	case "multiply_wide":
		// high * 2**64 + low = a * b; results (high, low).
		p := l.b.FreshReg()
		l.b.Emit("%s = mul "+pNuwWide+" i128 %s, %s", p, wide(args[0]), wide(args[1]))
		hi, lo := halves(p)
		return []string{hi, lo}
	case "add_with_carry":
		// carry * 2**64 + sum = a + b + carry_in; results (sum, carry).
		s := l.b.FreshReg()
		l.b.Emit("%s = add "+pNuwWide+" i128 %s, %s", s, wide(args[0]), wide(args[1]))
		t := l.b.FreshReg()
		l.b.Emit("%s = add "+pNuwWide+" i128 %s, %s", t, s, wide(args[2]))
		hi, lo := halves(t)
		return []string{lo, hi}
	default: // subtract_with_borrow
		// difference - borrow * 2**64 = a - b - borrow_in; results
		// (difference, borrow): the borrow is the sign of the exact
		// difference, which lies in -2**64..2**64 - 1.
		d := l.b.FreshReg()
		l.b.Emit("%s = sub i128 %s, %s", d, wide(args[0]), wide(args[1]))
		e := l.b.FreshReg()
		l.b.Emit("%s = sub i128 %s, %s", e, d, wide(args[2]))
		lo := l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to i64", lo, e)
		neg := l.b.FreshReg()
		l.b.Emit("%s = icmp slt i128 %s, 0", neg, e)
		br := l.b.FreshReg()
		l.b.Emit("%s = zext i1 %s to i64", br, neg)
		return []string{lo, br}
	}
}

// declaredInBits reports whether fd is a function of the standard
// library's Bits package (package names are unique across the build's
// roots, §12.6, so the package named Bits is that one).
func (l *lowerer) declaredInBits(fd *parse.FunctionDecl) bool {
	for _, ext := range l.externs {
		if ext.Pkg != nil && ext.Pkg.Name == "Bits" && ext.CR != nil && ext.CR.Symbols[fd] != nil {
			return true
		}
	}
	return false
}
