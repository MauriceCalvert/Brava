package check

import (
	"math/big"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// Static range bindings (finding #785). R-00-VERIFY-4 item 1 and
// R-02-ARITH-4: every binding of a value to a range type is an
// obligation, and a program whose obligation is not discharged is
// rejected with E_UNPROVEN. Proof is a language rule (R-00-VERIFY-3), so
// a binding whose value is known at compile time — a literal, a named
// number, a constant, `T'first` / `T'last`, and `+ - * **` over those —
// and lies outside the target's range is rejected by the checker on
// every build, with or without --prove. The binding sites are those
// R-02-ARITH-4 lists: declaration, assignment, return, argument,
// constructor field, element, union member, the `T -> @T` promotion,
// compound assignment (desugared to its long form by the parser) and the explicit `T(x)` conversion.

// staticIntValue evaluates e exactly when it is compile-time known.
func (c *checker) staticIntValue(e parse.Expr, depth int) (*big.Int, bool) {
	if e == nil || depth > 32 {
		return nil, false
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		return new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0)
	case *parse.UnaryExpr:
		v, ok := c.staticIntValue(x.X, depth+1)
		if !ok {
			return nil, false
		}
		switch x.Op {
		case scan.MINUS:
			return v.Neg(v), true
		case scan.PLUS:
			return v, true
		}
	case *parse.BinaryExpr:
		l, lok := c.staticIntValue(x.Left, depth+1)
		if !lok {
			return nil, false
		}
		r, rok := c.staticIntValue(x.Right, depth+1)
		if !rok {
			return nil, false
		}
		switch x.Op {
		case scan.PLUS:
			return l.Add(l, r), true
		case scan.MINUS:
			return l.Sub(l, r), true
		case scan.STAR:
			return l.Mul(l, r), true
		case scan.STARSTAR:
			if r.Sign() >= 0 && r.IsInt64() && int64(l.BitLen())*r.Int64() <= rangeBoundCapBits {
				return l.Exp(l, r, nil), true
			}
		}
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym == nil || sym.Kind != SymConstant {
			return nil, false
		}
		if cd, ok := sym.Decl.(*parse.ConstDecl); ok && cd.Init != nil {
			return c.staticIntValue(cd.Init, depth+1)
		}
	case *parse.AttrExpr:
		id, ok := x.X.(*parse.IdentExpr)
		if !ok {
			return nil, false
		}
		sym := c.cr.Refs[id]
		if sym == nil || sym.Kind != SymType {
			return nil, false
		}
		lo, hi, ok := staticBounds(sym.Type)
		if !ok {
			return nil, false
		}
		switch x.Attr.Name {
		case "first":
			return lo, true
		case "last":
			return hi, true
		}
	case *parse.CallExpr:
		// T(x): the value of x, itself checked at the conversion.
		if t := c.conversionTarget(x); t != nil && isIntegerTarget(t) {
			return c.staticIntValue(x.Args[0].Value, depth+1)
		}
	}
	return nil, false
}

// staticBounds returns the exact declared bounds of a bounded integer
// type: a named range, a word or wide range, or Byte.
func staticBounds(ti *TypeInfo) (lo, hi *big.Int, ok bool) {
	if ti == nil {
		return nil, nil, false
	}
	if lo, hi, ok := ExactBounds(ti); ok {
		return lo, hi, true
	}
	switch {
	case ti.Kind == TkRange && ti.Named && ti.BoundsExact:
		return big.NewInt(ti.Low), big.NewInt(ti.High), true
	case ti.Kind == TkByte:
		return big.NewInt(0), big.NewInt(255), true
	}
	return nil, nil, false
}

// checkStaticRange reports E_UNPROVEN when the compile-time-known value
// of e lies outside the range of the slot type to. what names the slot.
func (c *checker) checkStaticRange(e parse.Expr, to *TypeInfo, what string) {
	if e == nil || to == nil {
		return
	}
	if op := c.cr.ModularOps[e]; op != nil && modularReduces(op.Kind) {
		return // `n * S`, `p + d`: reduced into the residues, whatever the plain sum is (R-02-MOD-3)
	}
	if to.Kind == TkRef && to.Elem != nil {
		to = to.Elem // the T -> @T promotion binds the value to T
	}
	if IsRangeValue(to) {
		c.checkStaticRangeValue(e, to, what) // finding #1075
		return
	}
	c.recordWordArithBind(e, to) // finding #953
	if IsApproximate(to) {
		c.checkStaticFloat(e, to, what) // R-02-FLOAT-INF/-NAN/-CEILING
		return
	}
	if to.Kind == TkSequence || to.Kind == TkSet {
		// A range's elements fill the collection: its static bounds
		// bind to the element type as a Range(T) slot's do (finding
		// #1217's survey).
		if _, isRange := e.(*parse.RangeExpr); isRange {
			if el := seqElementType(to); el != nil {
				c.checkStaticRangeValue(e, &TypeInfo{Kind: TkRange, Elem: el}, what)
			}
			return
		}
		// A List / Set literal binds each element (R-02-ARITH-4).
		call, ok := e.(*parse.CallExpr)
		el := seqElementType(to)
		if !ok || el == nil {
			return
		}
		if sym := c.callTargetSym(call); sym == nil || sym.Kind != SymType {
			return
		}
		for _, a := range call.Args {
			if a.KeyExpr == nil && a.Name.Name == "" && !a.From {
				c.checkStaticRange(a.Value, el, "element of "+what)
			}
		}
		return
	}
	if to.IsMemberUnion() {
		path := c.cr.UnionInjections[e]
		if len(path) == 0 {
			return
		}
		last := path[len(path)-1]
		if last.Union == nil || last.Tag < 0 || last.Tag >= len(last.Union.Cases) {
			return
		}
		to = last.Union.Cases[last.Tag].Type
	}
	lo, hi, ok := staticBounds(to)
	if !ok {
		return
	}
	if v, ok := c.staticIntValue(e, 0); ok {
		if v.Cmp(lo) < 0 || v.Cmp(hi) > 0 {
			c.reportStaticRange(e, v, lo, hi, to, what)
		}
		return
	}
	if _, bin := e.(*parse.BinaryExpr); !bin {
		return
	}
	if il, ih, ok := c.staticInterval(e, 0); ok && (ih.Cmp(lo) < 0 || il.Cmp(hi) > 0) {
		name := c.typeName(to)
		if name == "" {
			name = "the target type"
		}
		c.errorf(parse.NodeSpan(e), "E_UNPROVEN",
			"%s binds a value in %s..%s to %s (%s..%s): every value is outside the range and would panic RangeOverflow (R-02-ARITH-4, R-00-VERIFY-4)",
			what, il.String(), ih.String(), name, lo.String(), hi.String())
	}
}

func (c *checker) reportStaticRange(e parse.Expr, v, lo, hi *big.Int, to *TypeInfo, what string) {
	name := c.typeName(to)
	if name == "" {
		name = "the target type"
	}
	c.errorf(parse.NodeSpan(e), "E_UNPROVEN",
		"%s binds the static value %s to %s (%s..%s): it is outside the range and would panic RangeOverflow (R-02-ARITH-4, R-00-VERIFY-4)",
		what, v.String(), name, lo.String(), hi.String())
}

// staticInterval bounds e by interval arithmetic over static values and
// the declared ranges of bounded operands. It covers the long form of a
// compound assignment, `x = x + (k)` (R-01-OP_COMPOUND-6): when the whole
// interval lies outside the target, the binding fails on every execution
// that reaches it.
func (c *checker) staticInterval(e parse.Expr, depth int) (lo, hi *big.Int, ok bool) {
	if depth > 32 || e == nil {
		return nil, nil, false
	}
	if v, ok := c.staticIntValue(e, 0); ok {
		return v, new(big.Int).Set(v), true
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		if t := c.cr.TypeOf[x]; t != nil && t.Kind != TkRef && !IsWord(t) && !IsWide(t) {
			return staticBounds(t)
		}
	case *parse.BinaryExpr:
		al, ah, aok := c.staticInterval(x.Left, depth+1)
		if !aok {
			return nil, nil, false
		}
		bl, bh, bok := c.staticInterval(x.Right, depth+1)
		if !bok {
			return nil, nil, false
		}
		switch x.Op {
		case scan.PLUS:
			return new(big.Int).Add(al, bl), new(big.Int).Add(ah, bh), true
		case scan.MINUS:
			return new(big.Int).Sub(al, bh), new(big.Int).Sub(ah, bl), true
		case scan.STAR:
			ps := []*big.Int{new(big.Int).Mul(al, bl), new(big.Int).Mul(al, bh), new(big.Int).Mul(ah, bl), new(big.Int).Mul(ah, bh)}
			lo, hi = ps[0], ps[0]
			for _, p := range ps[1:] {
				if p.Cmp(lo) < 0 {
					lo = p
				}
				if p.Cmp(hi) > 0 {
					hi = p
				}
			}
			return lo, hi, true
		}
	}
	return nil, nil, false
}
