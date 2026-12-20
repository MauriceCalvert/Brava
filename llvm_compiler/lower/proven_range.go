package lower

import (
	"math"
	"math/big"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// Proven ranges (R-02-ARITH-4): a range check whose value is proven
// inside the target's bounds is emitted as no code. A binding, a result
// and a conversion are checked by their value; when the worst-case
// interval of the bound expression lies inside the target, the check
// can never fail and the branch it would add is dead code. Leaving it
// out keeps every check that can fire, and it keeps the machine code of
// a constant-time kernel (NetMontgomery, NetP256) free of branches on
// secret limbs: a dead range branch still compares the secret value.
//
// provenInterval is the sound worst-case interval of an integer
// expression, an extension of check.IntIntervalOf:
//   - a literal, `-a`, `a + b`, `a - b`, `a * b` by interval arithmetic,
//     a static power `a ** n` by its value (not on a Hardware fixed-width
//     type, whose arithmetic wraps);
//   - a conversion T(x): x's interval within T's bounds (a conversion is
//     checked, so its value is in T);
//   - the Bits operations on non-negative operands, by their `ensure`
//     clauses: shift_right(a, k) of a static k is a / 2 ** k rounded
//     down, bit_and is at most either non-negative operand, bit_or and
//     bit_xor stay under the next power of two of the larger operand;
//   - a read of a value that a check already bounded: a variable, a
//     parameter, a field, a collection element, a function's result,
//     the payload of an optional, each inside its declared type;
//   - a constant, and a local that is declared with a value and never
//     assigned again, by the interval of its initialiser within its type.
// Any other expression has no proven interval, and its check stays.

const provenDepth = 24

// provenWithinType reports whether the value of e is proven inside the
// bounds of ti.
func (l *lowerer) provenWithinType(e parse.Expr, ti *check.TypeInfo) bool {
	lo, hi, ok := provenTypeBounds(ti)
	if !ok {
		return false
	}
	return l.provenWithin(e, lo, hi)
}

// provenWithin reports whether the value of e is proven inside lo..hi.
// provenNoOverflow reports whether the 64-bit arithmetic of x is proven
// free of overflow (and, for a Count result, non-negative), so its
// overflow-checked form can be emitted as the plain operation.
func (l *lowerer) provenNoOverflow(x *parse.BinaryExpr, countable bool) bool {
	lo := big.NewInt(math.MinInt64)
	if countable {
		lo = big.NewInt(0)
	}
	return l.provenWithin(x, lo, big.NewInt(math.MaxInt64))
}

func (l *lowerer) provenWithin(e parse.Expr, lo, hi *big.Int) bool {
	if l.debugMode || e == nil || lo == nil || hi == nil {
		return false
	}
	elo, ehi, ok := l.provenInterval(e, 0)
	return ok && elo.Cmp(lo) >= 0 && ehi.Cmp(hi) <= 0
}

// provenTypeBounds is the bounds every value of the bounded integer type
// ti lies in: a range, Byte, a word or wide range.
func provenTypeBounds(ti *check.TypeInfo) (lo, hi *big.Int, ok bool) {
	if ti == nil {
		return nil, nil, false
	}
	if lo, hi, ok := check.ExactBounds(ti); ok {
		return lo, hi, true
	}
	if ti.HwBits != 0 {
		return nil, nil, false
	}
	switch ti.Kind {
	case check.TkRange:
		if ti.BoundsUnresolved() {
			return nil, nil, false
		}
		return big.NewInt(ti.Low), big.NewInt(ti.High), true
	case check.TkByte:
		return big.NewInt(0), big.NewInt(255), true
	}
	return nil, nil, false
}

// provenLeaf is the interval of a read whose value a check bounded: its
// declared type's bounds, an optional's payload by its element type.
func provenLeaf(ti *check.TypeInfo) (lo, hi *big.Int, ok bool) {
	if ti != nil && ti.Kind == check.TkRef && ti.Elem != nil {
		ti = ti.Elem
	}
	return provenTypeBounds(ti)
}

func intersect(lo, hi, tlo, thi *big.Int, tok bool) (*big.Int, *big.Int, bool) {
	if tok {
		if tlo.Cmp(lo) > 0 {
			lo = tlo
		}
		if thi.Cmp(hi) < 0 {
			hi = thi
		}
	}
	return lo, hi, lo.Cmp(hi) <= 0
}

// wrapsArith reports whether arithmetic of type ti is modular or not an
// integer's (a Hardware fixed-width integer, a decimal, a real).
func wrapsArith(ti *check.TypeInfo) bool {
	return ti == nil || (ti.HwBits != 0 && !check.IsWord(ti) && !check.IsWide(ti)) ||
		ti.Kind == check.TkDecimal || ti.Kind == check.TkReal
}

func (l *lowerer) provenInterval(e parse.Expr, depth int) (lo, hi *big.Int, ok bool) {
	if depth > provenDepth || e == nil {
		return nil, nil, false
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		iv, ok := check.IntIntervalOf(l.cr, x)
		return iv.Lo, iv.Hi, ok
	case *parse.UnaryExpr:
		if x.Op != scan.MINUS || wrapsArith(l.cr.TypeOf[x]) {
			return nil, nil, false
		}
		a, b, ok := l.provenInterval(x.X, depth+1)
		if !ok {
			return nil, nil, false
		}
		return new(big.Int).Neg(b), new(big.Int).Neg(a), true
	case *parse.BinaryExpr:
		if x.Op != scan.PLUS && x.Op != scan.MINUS && x.Op != scan.STAR && x.Op != scan.STARSTAR {
			return nil, nil, false
		}
		if wrapsArith(l.cr.TypeOf[x]) {
			return nil, nil, false
		}
		alo, ahi, ok := l.provenInterval(x.Left, depth+1)
		if !ok {
			return nil, nil, false
		}
		blo, bhi, ok := l.provenInterval(x.Right, depth+1)
		if !ok {
			return nil, nil, false
		}
		switch x.Op {
		case scan.STARSTAR:
			// a static power (`2 ** LIMB_BITS`): its exact value
			if alo.Cmp(ahi) != 0 || blo.Cmp(bhi) != 0 || blo.Sign() < 0 || blo.Cmp(big.NewInt(256)) > 0 {
				return nil, nil, false
			}
			p := new(big.Int).Exp(alo, blo, nil)
			return p, new(big.Int).Set(p), true
		case scan.PLUS:
			return new(big.Int).Add(alo, blo), new(big.Int).Add(ahi, bhi), true
		case scan.MINUS:
			return new(big.Int).Sub(alo, bhi), new(big.Int).Sub(ahi, blo), true
		default:
			lo, hi := minMaxBig(new(big.Int).Mul(alo, blo), new(big.Int).Mul(alo, bhi),
				new(big.Int).Mul(ahi, blo), new(big.Int).Mul(ahi, bhi))
			return lo, hi, true
		}
	case *parse.CallExpr:
		return l.provenCall(x, depth)
	case *parse.IdentExpr:
		return l.provenIdent(x, depth)
	case *parse.IndexExpr:
		if _, isRange := x.Index.(*parse.RangeExpr); isRange || x.Via != "" {
			return nil, nil, false
		}
		return provenLeaf(l.cr.TypeOf[x])
	case *parse.MemberExpr:
		if obj, isIdent := x.Object.(*parse.IdentExpr); isIdent {
			if ps := l.cr.Refs[obj]; ps != nil && ps.Kind == check.SymPackage && ps.Members != nil {
				if syms := ps.Members.Symbols[x.Member.Name]; len(syms) == 1 && syms[0].Kind == check.SymConstant {
					return l.provenConstant(syms[0], depth)
				}
				return nil, nil, false
			}
		}
		return provenLeaf(l.cr.TypeOf[x])
	}
	return nil, nil, false
}

func minMaxBig(vals ...*big.Int) (*big.Int, *big.Int) {
	lo, hi := vals[0], vals[0]
	for _, v := range vals[1:] {
		if v.Cmp(lo) < 0 {
			lo = v
		}
		if v.Cmp(hi) > 0 {
			hi = v
		}
	}
	return lo, hi
}

// provenCall: a conversion, a Bits operation, a function's result.
func (l *lowerer) provenCall(x *parse.CallExpr, depth int) (lo, hi *big.Int, ok bool) {
	sym := l.calleeSymOf(x)
	if sym == nil {
		return nil, nil, false
	}
	switch sym.Kind {
	case check.SymType:
		if len(x.Args) != 1 || sym.Type == nil || sym.Type.HwBits != 0 && !check.IsWord(sym.Type) && !check.IsWide(sym.Type) {
			return nil, nil, false
		}
		tlo, thi, tok := provenTypeBounds(sym.Type)
		alo, ahi, aok := l.provenInterval(x.Args[0].Value, depth+1)
		if !aok {
			return tlo, thi, tok
		}
		return intersect(alo, ahi, tlo, thi, tok)
	case check.SymFunction:
	default:
		return nil, nil, false
	}
	fd, _ := sym.Decl.(*parse.FunctionDecl)
	if fd == nil {
		return nil, nil, false
	}
	switch fd.IntrinsicName {
	case "":
		if fd.Body == nil || fd.IsExternal {
			return nil, nil, false
		}
		// a result is a binding, checked against the declared type
		return provenLeaf(l.cr.TypeOf[x])
	case "brava.shift_right":
		if len(x.Args) != 2 || wrapsArith(l.cr.TypeOf[x]) {
			return nil, nil, false
		}
		alo, ahi, ok := l.provenInterval(x.Args[0].Value, depth+1)
		if !ok || alo.Sign() < 0 {
			return nil, nil, false
		}
		klo, khi, ok := l.provenInterval(x.Args[1].Value, depth+1)
		if !ok || klo.Cmp(khi) != 0 || klo.Sign() < 0 || klo.Cmp(big.NewInt(128)) > 0 {
			return nil, nil, false
		}
		k := uint(klo.Int64())
		return new(big.Int).Rsh(alo, k), new(big.Int).Rsh(ahi, k), true
	case "brava.bit_and", "brava.bit_or", "brava.bit_xor":
		if len(x.Args) != 2 || wrapsArith(l.cr.TypeOf[x]) {
			return nil, nil, false
		}
		alo, ahi, aok := l.provenInterval(x.Args[0].Value, depth+1)
		blo, bhi, bok := l.provenInterval(x.Args[1].Value, depth+1)
		aNat := aok && alo.Sign() >= 0
		bNat := bok && blo.Sign() >= 0
		if fd.IntrinsicName == "brava.bit_and" {
			switch {
			case aNat && bNat:
				m := ahi
				if bhi.Cmp(m) < 0 {
					m = bhi
				}
				return big.NewInt(0), m, true
			case aNat:
				return big.NewInt(0), ahi, true
			case bNat:
				return big.NewInt(0), bhi, true
			}
			return nil, nil, false
		}
		if !aNat || !bNat {
			return nil, nil, false
		}
		m := ahi
		if bhi.Cmp(m) > 0 {
			m = bhi
		}
		top := new(big.Int).Lsh(big.NewInt(1), uint(m.BitLen()))
		return big.NewInt(0), top.Sub(top, big.NewInt(1)), true
	}
	return nil, nil, false
}

// provenIdent: a constant or a local never assigned again by its
// initialiser, any other variable by its type.
func (l *lowerer) provenIdent(x *parse.IdentExpr, depth int) (lo, hi *big.Int, ok bool) {
	sym := l.cr.Refs[x]
	if sym == nil {
		return nil, nil, false
	}
	switch sym.Kind {
	case check.SymConstant:
		return l.provenConstant(sym, depth)
	case check.SymVariable:
		tlo, thi, tok := provenLeaf(l.cr.TypeOf[x])
		if d, isDecl := sym.Decl.(*parse.TypedVarDecl); isDecl && d.Init != nil && l.singleAssignment(d) {
			if alo, ahi, aok := l.provenInterval(d.Init, depth+1); aok {
				return intersect(alo, ahi, tlo, thi, tok)
			}
		}
		return tlo, thi, tok
	case check.SymParameter, check.SymField:
		return provenLeaf(l.cr.TypeOf[x])
	}
	return nil, nil, false
}

// provenConstant is a constant's interval: its initialiser's, within its
// declared type when it has one.
func (l *lowerer) provenConstant(sym *check.Symbol, depth int) (lo, hi *big.Int, ok bool) {
	tlo, thi, tok := provenLeaf(sym.Type)
	if d, isConst := sym.Decl.(*parse.ConstDecl); isConst && d.Init != nil {
		if alo, ahi, aok := l.provenInterval(d.Init, depth+1); aok {
			return intersect(alo, ahi, tlo, thi, tok)
		}
	}
	return tlo, thi, tok
}

// singleAssignment reports whether the local d of the function being
// lowered keeps its initial value: no statement of the function (nested
// functions included) assigns a name spelled as d's, none passes it as a
// `mutable` argument, and no loop or destructuring binds that name.
func (l *lowerer) singleAssignment(d *parse.TypedVarDecl) bool {
	if d.CtorField {
		return false
	}
	fd := l.curFd
	if fd == nil || fd.Body == nil {
		return false
	}
	if l.provenAssigned == nil {
		l.provenAssigned = map[*parse.FunctionDecl]provenScan{}
	}
	sc, done := l.provenAssigned[fd]
	if !done {
		sc = provenScan{decls: map[*parse.TypedVarDecl]bool{}, assigned: map[string]bool{}}
		mark := func(e parse.Expr) {
			for e != nil {
				switch t := e.(type) {
				case *parse.IdentExpr:
					sc.assigned[t.Name.Name] = true
					return
				case *parse.IndexExpr:
					e = t.Array
				case *parse.MemberExpr:
					e = t.Object
				default:
					return
				}
			}
		}
		parse.Walk(fd, func(n parse.Node) {
			switch s := n.(type) {
			case *parse.TypedVarDecl:
				sc.decls[s] = true
			case *parse.MutableVarDecl:
				sc.assigned[s.Name.Name] = true
			case *parse.NameBindStmt:
				mark(s.LHS)
			case *parse.CompoundAssignStmt:
				mark(s.LHS)
			case *parse.DestructureStmt:
				for _, nm := range s.Names {
					sc.assigned[nm.Name] = true
				}
			case *parse.CallExpr:
				for _, a := range s.Args {
					if a.Mutable {
						mark(a.Value)
					}
				}
			case *parse.ForStmt:
				for _, v := range s.Vars() {
					sc.assigned[v.Name] = true
				}
			}
		})
		l.provenAssigned[fd] = sc
	}
	return sc.decls[d] && !sc.assigned[d.Name.Name]
}

type provenScan struct {
	decls    map[*parse.TypedVarDecl]bool
	assigned map[string]bool
}

// bindValueExpr is the value a binding statement binds: a declaration's
// initialiser, a plain assignment's right-hand side; nil for any other
// source (a compound assignment binds `x op e`, not e).
func bindValueExpr(src parse.Node) parse.Expr {
	switch s := src.(type) {
	case *parse.TypedVarDecl:
		return s.Init
	case *parse.MutableVarDecl:
		return s.Init
	case *parse.NameBindStmt:
		return s.RHS
	}
	return nil
}

// returnValueExpr is the i-th value of a `return` of n values, or nil.
func returnValueExpr(src parse.Node, i, n int) parse.Expr {
	if r, ok := src.(*parse.ReturnStmt); ok && len(r.Values) == n && i < n {
		return r.Values[i]
	}
	return nil
}
