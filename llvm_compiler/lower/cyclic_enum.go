package lower

import (
	"bravac/check"
	"bravac/parse"
)

// Cyclic enumerations (R-02-CYCLIC-1, R-17-DISC-5; finding #2635 item 5).
//
// A cyclic enumeration is stored as its members' 0-based ordinals, as any
// enumeration is; its period is the member count n, read from the
// enumeration, not from a modular scale (the enumeration has none). The
// steps between two members are a wrapped index:
//
//	ahead(a, to = b)    (b - a + n) mod n                  0 .. n-1
//	nearest(a, to = b)  ahead, less n when past n div 2     the centred residues
//	within(p, a, to=b)  ahead(a, p) <= ahead(a, b)          both ends included
//	advance(v, k)       (v + k mod n + n) mod n             k either way
//
// The same wrapped index serves Discrete.advance on an integer type on a
// modular scale, whose residues are the contiguous run Low..High.
// Discrete.arc is a library function with a body (Discrete.brava) built on
// the wrapping succ (succPredV), so it needs no lowering of its own.

// cyclicCallOperand recognises `ahead(a, to = b)`, `nearest(...)`,
// `within(p, a, to = b)` on a cyclic enumeration (the checker marks the
// call in CheckResult.ModularOps with its enumeration) and
// `Discrete.advance(v, k)` / `advance(v, k)` on a type that wraps. It
// returns the operation name and the type that supplies the period.
func (l *lowerer) cyclicCallOperand(x *parse.CallExpr) (string, *check.TypeInfo, bool) {
	if op := l.cr.ModularOps[x]; op != nil && op.Enum != nil {
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			switch id.Name.Name {
			case "ahead", "nearest", "within":
				return id.Name.Name, op.Enum, true
			}
		}
		return "", nil, false
	}
	if len(x.Args) != 2 || x.Args[0].Name.Name != "" || x.Args[1].Name.Name != "" {
		return "", nil, false
	}
	switch f := x.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Discrete" || f.Member.Name != "advance" {
			return "", nil, false
		}
	case *parse.IdentExpr:
		if f.Name.Name != "advance" {
			return "", nil, false
		}
		if sym := l.cr.Refs[f]; sym != nil {
			if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd != nil && fd.Body != nil {
				return "", nil, false // the program's own `advance`
			}
		}
	default:
		return "", nil, false
	}
	ti := l.stepTypeOf(x.Args[0].Value)
	if ti == nil || !check.WrapsAtEnds(ti) {
		return "", nil, false
	}
	return "advance", ti, true
}

// stepTypeOf is the discrete type of the operand arg: its recorded type,
// or for a bare identifier the declared type of the bound symbol (TypeOf is
// patchy for those, as succPredOperand notes).
func (l *lowerer) stepTypeOf(arg parse.Expr) *check.TypeInfo {
	ti := l.cr.TypeOf[arg]
	if id, ok := arg.(*parse.IdentExpr); ok && (ti == nil || ti.Kind != check.TkEnum) {
		if sym, ok := l.cr.Refs[id]; ok && sym != nil && sym.Type != nil {
			ti = sym.Type
		}
	}
	return ti
}

// cyclicBase is the lowest storage value and the period of a type that
// wraps: 0 and the member count of an enumeration, Low and the residue
// count of an integer type on a modular scale.
func cyclicBase(ti *check.TypeInfo) (low, n int64, ok bool) {
	switch ti.Kind {
	case check.TkEnum:
		return 0, int64(len(ti.EnumNames)), len(ti.EnumNames) > 0
	case check.TkRange:
		n = ti.High - ti.Low + 1
		return ti.Low, n, n > 0
	}
	return 0, 0, false
}

// lowerCyclicCall lowers the calls cyclicCallOperand recognises (the old
// path; the OIR emitter reads the operands from the call's own values and
// shares cyclicV).
func (l *lowerer) lowerCyclicCall(x *parse.CallExpr) (value, bool) {
	name, ti, ok := l.cyclicCallOperand(x)
	if !ok {
		return value{}, false
	}
	ops := make([]value, len(x.Args))
	for i, a := range x.Args {
		ops[i] = l.lowerExprV(a.Value)
	}
	return l.cyclicV(name, ti, ops)
}

// cyclicV is the operation name on the operand values ops, of the type ti
// that supplies the period.
func (l *lowerer) cyclicV(name string, ti *check.TypeInfo, ops []value) (value, bool) {
	low, n, ok := cyclicBase(ti)
	if !ok {
		return value{}, false
	}
	idx := func(v value) string { // the 0-based position on the circle
		r64 := coerce(l.b, v, "i64")
		if low == 0 {
			return r64
		}
		r := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, %d", r, r64, low)
		return r
	}
	switch name {
	case "advance":
		pos := idx(ops[0])
		steps := coerce(l.b, ops[1], "i64")
		rem, sum, shifted, wrapped := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
		l.b.Emit("%s = srem i64 %s, %d", rem, steps, n) // -(n-1) .. n-1
		l.b.Emit("%s = add i64 %s, %s", sum, pos, rem)
		l.b.Emit("%s = add i64 %s, %d", shifted, sum, n) // 1 .. 2n-1 for a position in 0..n-1
		l.b.Emit("%s = urem i64 %s, %d", wrapped, shifted, n)
		if low != 0 {
			back := l.b.FreshReg()
			l.b.Emit("%s = add i64 %s, %d", back, wrapped, low)
			wrapped = back
		}
		if ti.Kind == check.TkEnum {
			return l.memberValue(wrapped, ti), true
		}
		return value{reg: wrapped, ty: "i64"}, true
	case "within":
		p, a, b := idx(ops[0]), idx(ops[1]), idx(ops[2])
		toP, toB := l.cyclicAhead(a, p, n), l.cyclicAhead(a, b, n)
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp ule i64 %s, %s", r, toP, toB)
		return value{reg: r, ty: "i1"}, true
	}
	a, b := idx(ops[0]), idx(ops[1])
	steps := l.cyclicAhead(a, b, n)
	if name == "ahead" {
		return value{reg: steps, ty: "i64"}, true
	}
	// nearest: the centred residues, -(n - 1 - n div 2) .. n div 2
	past, shifted, r := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = icmp sgt i64 %s, %d", past, steps, n/2)
	l.b.Emit("%s = sub i64 %s, %d", shifted, steps, n)
	l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", r, past, shifted, steps)
	return value{reg: r, ty: "i64"}, true
}

// cyclicAhead is the steps forward from position a to position b on a
// circle of n positions, 0 .. n-1 (both are 0-based i64 registers).
func (l *lowerer) cyclicAhead(a, b string, n int64) string {
	diff, shifted, r := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, %s", diff, b, a)
	l.b.Emit("%s = add i64 %s, %d", shifted, diff, n)
	l.b.Emit("%s = urem i64 %s, %d", r, shifted, n)
	return r
}
