package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// Units of measure: the exact conversions `x to U` of an integer or
// `delta` operand (R-02-UNIT-10; check/unit_convert.go), as exact decimal
// arithmetic of the core: the operand as a decimal (an integer at zero
// places), times a decimal constant, the product brought to the target's
// places, plus a decimal constant between scales (R-02-SCALE-4). The
// prover sees a multiplication by a constant and proves the
// binding of its result as any other (R-02-ARITH-4); nothing here is new
// arithmetic of the core.

func pow10Int(k int) *big.Int {
	return new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(k)), nil)
}

// exactOperand is the operand of cv as a decimal term and its places.
func (t *translator) exactOperand(cv *check.ExactConversion, at parse.Node) (T, int, bool) {
	if cv.Src.Kind == check.TkDecimal {
		return t.expr(cv.X), cv.Src.DecScale, true
	}
	v, ok := t.wholeDecimalFactor(cv.X, cv.Src)
	if !ok {
		t.unsupported(at, "a unit conversion of an operand of type %s", t.nameOf(cv.Src))
		return bad, 0, false
	}
	return v, 0, true
}

func placesOf(ti *check.TypeInfo) int {
	if ti != nil && ti.Kind == check.TkDecimal {
		return ti.DecScale
	}
	return 0
}

// scaledProduct is the operand times a/1 in the target's units scaled by
// 10^-pt: X·a·10^(ps-pt) as a decimal of max(ps, pt) places.
func scaledProduct(x T, ps, pt int, a *big.Int) (T, int) {
	if pt >= ps {
		return ePrim("mul", x, eVal(valDec(a, pt-ps))), pt
	}
	return ePrim("mul", x, eVal(valDec(new(big.Int).Mul(a, pow10Int(ps-pt)), 0))), ps
}

// withOffset is prod, a decimal of pp places, plus the conversion's offset
// C in units of 10^-pt (pp ≥ pt), at pp places: the affine map between
// scales (R-02-SCALE-4).
func withOffset(prod T, pp, pt int, cv *check.ExactConversion) T {
	c := cv.Offset()
	if c.Sign() == 0 {
		return prod
	}
	return ePrim("add", prod, eVal(valDec(new(big.Int).Mul(c, pow10Int(pp-pt)), pp)))
}

func roundDivTerm(pa, pb, places int, mode string, a, b T) T {
	return ctor("prim", map[string]T{
		"op": ctor("roundDiv", map[string]T{"dividendPlaces": num64(int64(pa)), "divisorPlaces": num64(int64(pb)),
			"places": num64(int64(places)), "mode": mode}),
		"args": list([]T{a, b})})
}

func decIntTerm(places int, mode string, a T) T {
	return ctor("prim", map[string]T{
		"op":   ctor("decInt", map[string]T{"places": num64(int64(places)), "m": mode}),
		"args": list([]T{a})})
}

// exactConversion is the term of a conversion node: the converted value
// for ExactBind, the operand inside `round` and `try`.
func (t *translator) exactConversion(x *parse.BinaryExpr, cv *check.ExactConversion) T {
	if cv.Kind != check.ExactBind {
		return t.expr(cv.X)
	}
	op, ps, ok := t.exactOperand(cv, x)
	if !ok {
		return bad
	}
	pt := placesOf(cv.Target)
	prod, pp := scaledProduct(op, ps, pt, cv.K)
	prod = withOffset(prod, pp, pt, cv)
	if cv.Target.Kind != check.TkDecimal {
		return decIntTerm(pp, "towardZero", prod) // a whole number: exact
	}
	if pp > pt {
		return roundDivTerm(pp, 0, pt, "halfEven", prod, eVal(valDec(big.NewInt(1), 0))) // on the grid: exact
	}
	return prod
}

// exactRound is `round(x to U, mode)` / `round(x to U, to = T, mode = m)`:
// N·A / B rounded once in the mode, in T's places.
func (t *translator) exactRound(c *parse.CallExpr, cv *check.ExactConversion, modeE parse.Expr) T {
	m, ok := t.roundMode(modeE)
	if !ok {
		t.unsupported(c, "a rounding whose mode is not a named `Rounding` member")
		return bad
	}
	op, ps, ok := t.exactOperand(cv, c)
	if !ok {
		return bad
	}
	pt := placesOf(cv.Target)
	prod, pp := scaledProduct(op, ps, pt, cv.A)
	prod = withOffset(prod, pp, pt, cv)
	r := roundDivTerm(pp, 0, pt, m, prod, eVal(valDec(cv.B, 0)))
	if cv.Target == nil || cv.Target.Kind != check.TkDecimal {
		return decIntTerm(pt, "towardZero", r)
	}
	return r
}

// exactTry is `T'try(x to U)`: a generated function of x, NONE unless B
// divides N·A and the quotient lies in T's range, else that quotient as a
// value of T.
func (t *translator) exactTry(c *parse.CallExpr, cv *check.ExactConversion) T {
	dst := cv.Target
	var lo, hi *big.Int
	if dst.Kind == check.TkDecimal {
		lo, hi = dst.DecimalUnits()
	} else {
		var bounded bool
		lo, hi, bounded = intTypeBounds(dst)
		if !bounded {
			t.unsupported(c, "`%s'try` of a unit conversion to an unbounded type", t.nameOf(dst))
			return bad
		}
	}
	name := fmt.Sprintf("try'conv'%s'%s'%s'%s'%s", t.nameOf(cv.Src), t.nameOf(dst), cv.A, cv.B, cv.Offset())
	if !t.genDone[name] {
		t.genDone[name] = true
		zero := eVal(valInt(big.NewInt(0)))
		none := []T{sRet(eVal(valNone))}
		var stored T = eVar("x")
		if cv.Src.Kind == check.TkDecimal {
			stored = decimalUnitsExpr(eVar("x"), cv.Src.DecScale)
		}
		var result T = eVar("q")
		if dst.Kind == check.TkDecimal {
			var units T
			if t.proof {
				units = eConv(tyDecimal("", 0, lo, hi), eVar("q"), 0)
			} else {
				m := new(big.Int).Abs(lo)
				if h := new(big.Int).Abs(hi); h.Cmp(m) > 0 {
					m = h
				}
				units = eCall(t.intToDecimalBoundFn(m, 0, "", nil), []T{eVar("q")})
			}
			result = ePrim("mul", units, eVal(valDec(big.NewInt(1), dst.DecScale)))
		}
		body := []T{
			sDecl("m", tyIntegral, ePrim("add", ePrim("mul", stored, eVal(valInt(cv.A))), eVal(valInt(cv.Offset())))),
			sDecl("r", tyIntegral, ePrim("rem", eVar("m"), eVal(valInt(cv.B)))),
			sCond(ePrim("lt", eVar("r"), zero), none, nil),
			sCond(ePrim("lt", zero, eVar("r")), none, nil),
			sDecl("q", tyIntegral, ePrim("quot", eVar("m"), eVal(valInt(cv.B)))),
			sCond(ePrim("lt", eVar("q"), eVal(valInt(lo))), none, nil),
			sCond(ePrim("lt", eVal(valInt(hi)), eVar("q")), none, nil),
			sRet(promoted(result)),
		}
		t.gen = append(t.gen, fn(name, []T{param("x", t.ty(cv.Src, c), false)}, tyOpt(t.ty(dst, c)), nil, nil, body))
	}
	return eCall(name, []T{t.expr(cv.X)})
}

// exactRoundCall is `round`'s exact conversion operand and its mode.
func exactRoundCall(cr *check.CheckResult, c *parse.CallExpr) (*check.ExactConversion, parse.Expr) {
	var val, mode parse.Expr
	pos := 0
	for _, a := range c.Args {
		switch a.Name.Name {
		case "x":
			val = a.Value
		case "mode":
			mode = a.Value
		case "":
			if pos == 0 {
				val = a.Value
			} else if pos == 1 {
				mode = a.Value
			}
			pos++
		}
	}
	cv := check.ExactConversionOf(cr, val)
	if cv == nil || cv.Kind != check.ExactRound || mode == nil {
		return nil, nil
	}
	return cv, mode
}
