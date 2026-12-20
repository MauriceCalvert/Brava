package check

import (
	"math/big"
	"strconv"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// The delta (exact decimal) arm of the compile-time evaluator (finding
// #1090, R-02-DELTA-1, R-12-CONST-6). A delta value is a scaled integer
// dec / 10**dscale with dscale the type's DecScale; every operation the
// evaluator performs on one is exact: a literal read in a delta context,
// `+` and `-` of equal scale, negation, comparison, the conversion `T(x)`
// of an integer or of a delta of no greater scale (R-02-DELTA-CONV-PROMOTE,
// R-02-DELTA-CONV-INT-2) and the range check of a binding. A product,
// quotient or power names a rounding mode (R-02-DELTA-3) and the
// evaluator does not model `round`: such an expression, and a delta of
// another scale where the checker would insert a conversion, is
// unsupported, and the constant keeps its evaluation at the read.

// decimalTypeOf is the delta type the checker gave the literal x, nil
// when it is not a delta context.
func (e *cteEnv) decimalTypeOf(x parse.Expr) *TypeInfo {
	if e == nil || e.cr == nil {
		return nil
	}
	if ti := e.cr.TypeOf[x]; ti != nil && ti.Kind == TkDecimal {
		return ti
	}
	return nil
}

func pow10Big(k int) *big.Int {
	return new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(k)), nil)
}

func cteDec(n *big.Int, scale int) cteValue {
	return cteValue{kind: cvDec, dec: n, dscale: scale}
}

// cteDecFromInt is the integer v as a delta of the scale: v * 10**scale.
func cteDecFromInt(v cteValue, scale int) cteValue {
	return cteDec(new(big.Int).Mul(v.bigVal(), pow10Big(scale)), scale)
}

// cteDecFromReal parses a real literal's text exactly as a delta of the
// scale; a literal with more digits than the scale is unsupported (the
// checker rejects it).
func cteDecFromReal(text string, scale int) (cteValue, *cteError) {
	r, ok := new(big.Rat).SetString(strings.ReplaceAll(text, "_", ""))
	if !ok {
		return cteValue{}, cteErr(cteUnsupported, "cte: real literal %q", text)
	}
	r.Mul(r, new(big.Rat).SetInt(pow10Big(scale)))
	if !r.IsInt() {
		return cteValue{}, cteErr(cteUnsupported, "cte: literal %q is not exact at scale %d", text, scale)
	}
	return cteDec(new(big.Int).Set(r.Num()), scale), nil
}

// cteDecOperand reads the literal operand v (an integer or a real the
// checker typed as the delta of the other operand) at the scale.
func cteDecOperand(v cteValue, scale int) cteValue {
	switch v.kind {
	case cvInt:
		return cteDecFromInt(v, scale)
	case cvReal:
		if d, err := cteDecFromReal(strconv.FormatFloat(v.f, 'f', -1, 64), scale); err == nil {
			return d
		}
	}
	return v
}

func cteDecArith(op scan.TokenKind, l, r cteValue) (cteValue, *cteError) {
	// delta ** n and delta * n of an integer n: exact when the result has
	// no digit past the scale
	if l.kind == cvDec && r.kind == cvInt && r.n == nil && r.i >= 0 && r.i < 4096 {
		switch op {
		case scan.STAR:
			return cteDec(new(big.Int).Mul(l.dec, big.NewInt(r.i)), l.dscale), nil
		case scan.STARSTAR:
			num := new(big.Int).Exp(l.dec, big.NewInt(r.i), nil)
			if r.i == 0 {
				return cteDec(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(l.dscale)), nil), l.dscale), nil
			}
			den := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(l.dscale)*(r.i-1)), nil)
			q, m := new(big.Int).QuoRem(num, den, new(big.Int))
			if m.Sign() == 0 {
				return cteDec(q, l.dscale), nil
			}
		}
	}
	if l.kind == cvDec && r.kind != cvDec && op != scan.STAR && op != scan.STARSTAR {
		r = cteDecOperand(r, l.dscale)
	} else if r.kind == cvDec && l.kind != cvDec {
		l = cteDecOperand(l, r.dscale)
	}
	if l.kind != cvDec || r.kind != cvDec || l.dscale != r.dscale {
		return cteValue{}, cteErr(cteUnsupported, "cte: delta arithmetic on operands of different shape")
	}
	switch op {
	case scan.PLUS:
		return cteDec(new(big.Int).Add(l.dec, r.dec), l.dscale), nil
	case scan.MINUS:
		return cteDec(new(big.Int).Sub(l.dec, r.dec), l.dscale), nil
	}
	return cteValue{}, cteErr(cteUnsupported, "cte: delta product, quotient or power names a rounding (R-02-DELTA-3)")
}

// cteDecConvert is `T(x)` to the delta type ti.
func cteDecConvert(env *cteEnv, x *parse.CallExpr, sym *Symbol, ti *TypeInfo) (cteValue, *cteError, bool) {
	if len(x.Args) != 1 || x.Args[0].Name.Name != "" {
		return cteValue{}, nil, false
	}
	v, err := cteInterpret(env, x.Args[0].Value)
	if err != nil {
		return cteValue{}, err, true
	}
	var out cteValue
	switch {
	case v.kind == cvInt:
		out = cteDecFromInt(v, ti.DecScale)
	case v.kind == cvReal:
		// a real literal read as its decimal text (`Concentration(9.00)`)
		lit, ok := x.Args[0].Value.(*parse.RealLiteral)
		if !ok {
			return cteValue{}, cteErr(cteUnsupported, "cte: conversion of a computed real to %q not folded", sym.Name), true
		}
		d, derr := cteDecFromReal(lit.Text, ti.DecScale)
		if derr != nil {
			return cteValue{}, derr, true
		}
		out = d
	case v.kind == cvDec && v.dscale <= ti.DecScale:
		out = cteDec(new(big.Int).Mul(v.dec, pow10Big(ti.DecScale-v.dscale)), ti.DecScale)
	default:
		return cteValue{}, cteErr(cteUnsupported, "cte: conversion to %q not folded", sym.Name), true
	}
	out, err = cteDecBindCheck(out, ti)
	return out, err, true
}

// noteLocalType records the declared type of the local declaration n in
// this block, for the binding checks of its initialiser and of every later
// assignment (R-12-CONST-6): the function scope's symbols name only the
// locals of the body's outermost block.
func (e *cteEnv) noteLocalType(n parse.Node) {
	if e == nil || e.cr == nil {
		return
	}
	var name string
	var ti *TypeInfo
	switch d := n.(type) {
	case *parse.TypedVarDecl:
		name, ti = d.Name.Name, e.cr.LocalTypes[d]
		if ti == nil {
			if s := e.cr.Symbols[d]; s != nil {
				ti = s.Type
			}
		}
	case *parse.MutableVarDecl:
		name = d.Name.Name
		if s := e.cr.Symbols[d]; s != nil {
			ti = s.Type
		}
	default:
		return
	}
	if ti == nil || ti.Kind == TkBad {
		return
	}
	if e.types == nil {
		e.types = map[string]*TypeInfo{}
	}
	e.types[name] = ti
}

// cteDecBindCheck binds v to the delta type ti: the scale agrees and the
// value lies in the declared range (RangeOverflow otherwise). A real
// (float) value is never a delta: it is unsupported.
func cteDecBindCheck(v cteValue, ti *TypeInfo) (cteValue, *cteError) {
	if v.kind == cvReal {
		return v, cteErr(cteUnsupported, "cte: an approximate real bound to a delta type")
	}
	if v.kind != cvDec {
		return v, nil
	}
	if v.dscale != ti.DecScale {
		return v, cteErr(cteUnsupported, "cte: delta of scale %d bound to scale %d", v.dscale, ti.DecScale)
	}
	if ti.HasRealBounds {
		lo, hi := ti.DecimalUnits()
		if v.dec.Cmp(lo) < 0 || v.dec.Cmp(hi) > 0 {
			return v, ctePanicErr("RangeOverflow", "delta value outside the type's range")
		}
	}
	return v, nil
}
