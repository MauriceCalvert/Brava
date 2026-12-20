package core

import (
	"fmt"
	"math"
	"math/big"
	"strings"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// Run-mode translation of the real types (finding #1391): `digits` floats and
// `delta` decimals, their literals, `+ - * /`, negation, comparison, `**` and
// the roundings `round(x, to = T, mode = m)`. Every term is one Lean's
// evaluator computes (Eval.lean `Prim` on `Val.flt` / `Val.dec`): none is
// opaque. A construct the evaluator has no primitive for (a conversion of a
// run-time integer to a real, a real to an integer) is rejected with a
// diagnostic, never approximated.

// runNumLit: a numeric literal (possibly negated) of float or decimal type.
func (t *translator) runNumLit(e parse.Expr, ti *check.TypeInfo) (T, bool) {
	if kindOf(ti) == nkNone || !isNumLit(e) {
		return nil, false
	}
	v, ok := numLit(e, ti)
	if !ok {
		return nil, false
	}
	return eVal(v), true
}

// runNumOperand: an operand of float or decimal arithmetic; a numeric literal
// takes the type of its context (R-02-NAMEDNUM-*), anything else is its own term.
func (t *translator) runNumOperand(e parse.Expr, ctx *check.TypeInfo) T {
	if kindOf(ctx) != nkNone {
		if t.litLike(e) {
			if r, ok := t.numRat(e, 0); ok {
				if v, ok := numLitRat(r, ctx); ok {
					return eVal(v)
				}
			}
		}
	}
	return t.expr(e)
}

// numRat: the exact value of a compile-time numeric expression: a literal
// (possibly negated), a named number, and `+ - *`, `/` (a non-zero divisor)
// and `** n` of such (R-02-NAMEDNUM-*, R-12-CONST-1: a named number is an exact
// real until it is bound to a type).
func (t *translator) numRat(e parse.Expr, depth int) (*big.Rat, bool) {
	if depth > 16 {
		return nil, false
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		return ratOfText(x.Text, false)
	case *parse.RealLiteral:
		return ratOfText(x.Text, false)
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS {
			if r, ok := t.numRat(x.X, depth+1); ok {
				return new(big.Rat).Neg(r), true
			}
		}
	case *parse.IdentExpr:
		if init := t.constInit(x); init != nil {
			return t.numRat(init, depth+1)
		}
	case *parse.BinaryExpr:
		l, okl := t.numRat(x.Left, depth+1)
		r, okr := t.numRat(x.Right, depth+1)
		if !okl || !okr {
			return nil, false
		}
		switch x.Op {
		case scan.PLUS:
			return new(big.Rat).Add(l, r), true
		case scan.MINUS:
			return new(big.Rat).Sub(l, r), true
		case scan.STAR:
			return new(big.Rat).Mul(l, r), true
		case scan.SLASH:
			if r.Sign() != 0 {
				return new(big.Rat).Quo(l, r), true
			}
		case scan.STARSTAR:
			if r.IsInt() && r.Num().Sign() >= 0 && r.Num().IsInt64() && r.Num().Int64() <= 1024 {
				out := big.NewRat(1, 1)
				for i := int64(0); i < r.Num().Int64(); i++ {
					out.Mul(out, l)
				}
				return out, true
			}
		}
	}
	return nil, false
}

func ratOfText(text string, neg bool) (*big.Rat, bool) {
	text = strings.ReplaceAll(text, "_", "")
	if strings.HasPrefix(text, "0x") || strings.HasPrefix(text, "0b") || strings.HasPrefix(text, "0o") {
		n, ok := new(big.Int).SetString(text, 0)
		if !ok {
			return nil, false
		}
		return new(big.Rat).SetInt(n), true
	}
	r, ok := new(big.Rat).SetString(text)
	return r, ok
}

// constInit: the initialiser of a named number (a constant without a type).
func (t *translator) constInit(id *parse.IdentExpr) parse.Expr {
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymConstant {
		return nil
	}
	cd, ok := sym.Decl.(*parse.ConstDecl)
	if !ok || cd.Typ != nil {
		// a typed constant is a value of its type, not an exact real
		return nil
	}
	return cd.Init
}

// numLitRat: the value r of a numeric literal or named number in the float or
// decimal type ti; a decimal takes only a value its places hold exactly.
func numLitRat(r *big.Rat, ti *check.TypeInfo) (T, bool) {
	switch kindOf(ti) {
	case nkDec:
		u := new(big.Rat).Mul(r, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(ti.DecScale)), nil)))
		if !u.IsInt() {
			return nil, false
		}
		return valDec(new(big.Int).Set(u.Num()), ti.DecScale), true
	case nkFloat:
		single := digitsOf(ti) <= 6
		var f float64
		if single {
			f32, _ := r.Float32()
			f = float64(f32)
		} else {
			f, _ = r.Float64()
		}
		if f == 0 {
			f = 0 // never -0.0
		}
		return valFlt(single, math.Float64bits(f)), true
	}
	return nil, false
}

// numConstInit: the numeric literal a named number's initialiser is
// (`NEAR_PI = 3.140_625`, R-02-NAMEDNUM-*), which takes the type of the place
// it is read at; nil when e is not such a name.
func (t *translator) numConstInit(e parse.Expr) parse.Expr {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymConstant {
		return nil
	}
	cd, ok := sym.Decl.(*parse.ConstDecl)
	if !ok || cd.Init == nil {
		return nil
	}
	if _, ok := t.numRat(id, 0); !ok {
		return nil
	}
	return cd.Init
}

// litLike: a numeric literal, or the name of one.
func (t *translator) litLike(e parse.Expr) bool {
	if isNumLit(e) || t.numConstInit(e) != nil {
		return true
	}
	// a compile-time expression of literals and named numbers (`2.0 ** 3`)
	if b, ok := e.(*parse.BinaryExpr); ok && t.litLike(b.Left) && t.litLike(b.Right) {
		_, ok := t.numRat(e, 0)
		return ok
	}
	return false
}

// storedDecimalTy is the full signed storage domain for a decimal scale.
func storedDecimalTy(places int) T {
	limit := new(big.Int).Lsh(big.NewInt(1), 127)
	return tyDecimal("", places, new(big.Int).Neg(limit), new(big.Int).Sub(limit, big.NewInt(1)))
}

// realInLiteralRange evaluates the tested value and both bounds once, then
// performs the two inclusive comparisons in a common representation.
func (t *translator) realInLiteralRange(x *parse.BinaryExpr) (T, bool) {
	rng, ok := x.Right.(*parse.RangeExpr)
	if !ok || x.Op != scan.KW_IN {
		return nil, false
	}
	subject, low, high := t.typeOf(x.Left), t.typeOf(rng.Low), t.typeOf(rng.High)
	var name string
	var wide T
	var args []T
	switch {
	case kindOf(subject) == nkFloat && kindOf(low) == nkFloat && kindOf(high) == nkFloat:
		name = "in'float"
		wide = tyFloat("", 15, maxF64|1<<63, maxF64)
		operand := func(e parse.Expr, ti *check.TypeInfo) T {
			v := t.expr(e)
			if check.IsSingle(ti) {
				return t.fconv(v, nil)
			}
			return v
		}
		args = []T{operand(x.Left, subject), operand(rng.Low, low), operand(rng.High, high)}
	case check.IsExact(subject):
		places := subject.DecScale
		name = fmt.Sprintf("in'decimal'%d", places)
		wide = storedDecimalTy(places)
		if lo, hi, ok := check.DecimalLiteralMembershipUnits(rng, subject); ok {
			args = []T{t.expr(x.Left), eVal(valDec(lo, places)), eVal(valDec(hi, places))}
		} else if check.IsExact(low) && check.IsExact(high) && low.DecScale == places && high.DecScale == places {
			args = []T{t.expr(x.Left), t.expr(rng.Low), t.expr(rng.High)}
		} else {
			return nil, false
		}
	default:
		return nil, false
	}
	if !t.genDone[name] {
		t.genDone[name] = true
		params := []T{param("value", wide, false), param("lo", wide, false), param("hi", wide, false)}
		within := ePrim("and", ePrim("le", eVar("lo"), eVar("value")), ePrim("le", eVar("value"), eVar("hi")))
		t.gen = append(t.gen, fn(name, params, tyBoolean, nil, nil, []T{sRet(within)}))
	}
	return eCall(name, args), true
}

// deltaLiteralProduct represents an exact whole-number literal factor at
// zero places so the product keeps the delta operand's scale.
func (t *translator) deltaLiteralProduct(x *parse.BinaryExpr, lk, rk numKind) (T, bool) {
	if x.Op != scan.STAR || lk == rk || lk != nkDec && rk != nkDec {
		return nil, false
	}
	delta, factor := x.Left, x.Right
	if rk == nkDec {
		delta, factor = x.Right, x.Left
	}
	if !t.litLike(factor) {
		return nil, false
	}
	n, ok := t.numRat(factor, 0)
	if !ok || !n.IsInt() {
		return nil, false
	}
	constFactor := eVal(valDec(n.Num(), 0))
	if lk == nkDec {
		return ePrim("mul", t.expr(delta), constFactor), true
	}
	return ePrim("mul", constFactor, t.expr(delta)), true
}

// deltaWholeQuotient divides a delta by an unscaled integer and rounds at the
// result's scale, matching native half-even division of the decimal units.
func (t *translator) deltaWholeQuotient(x *parse.BinaryExpr, left, right *check.TypeInfo) (T, bool) {
	if x.Op != scan.SLASH || kindOf(left) != nkDec || !isIntLike(right) || t.litLike(x.Right) {
		return nil, false
	}
	result := t.typeOf(x)
	places, ok := t.decPlaces(x.Left)
	if !ok || kindOf(result) != nkDec {
		return nil, false
	}
	divisor, ok := t.wholeDecimalFactor(x.Right, right)
	if !ok {
		return nil, false
	}
	var numerator T
	if t.proof {
		numerator = t.numOperand(x.Left, left)
	} else {
		numerator = t.runNumOperand(x.Left, left)
	}
	return ctor("prim", map[string]T{
		"op": ctor("roundDiv", map[string]T{
			"dividendPlaces": num64(int64(places)), "divisorPlaces": num64(0),
			"places": num64(int64(result.DecScale)), "mode": "halfEven",
		}),
		"args": list([]T{numerator, divisor}),
	}), true
}

// runNumBinary translates a binary operation with a float or decimal operand.
func (t *translator) runNumBinary(x *parse.BinaryExpr) (T, bool) {
	if t.litLike(x) {
		// a compile-time expression of literals and named numbers: its exact
		// value, in the type it is bound to
		if ti := t.typeOf(x); kindOf(ti) != nkNone {
			if r, ok := t.numRat(x, 0); ok {
				if v, ok := numLitRat(r, ti); ok {
					return eVal(v), true
				}
			}
		}
	}
	lt, rt := t.typeOf(x.Left), t.typeOf(x.Right)
	lk, rk := kindOf(lt), kindOf(rt)
	k := lk
	if k == nkNone {
		k = rk
	}
	if k == nkNone {
		return nil, false
	}
	if x.Op == scan.STARSTAR {
		return t.realPow(x, t.typeOf(x))
	}
	ctx := lt
	if lk == nkNone || (t.litLike(x.Left) && !t.litLike(x.Right) && rk != nkNone) {
		ctx = rt
	}
	if product, ok := t.deltaLiteralProduct(x, lk, rk); ok {
		return product, true
	}
	if lk != nkNone && rk != nkNone && !t.litLike(x.Left) && !t.litLike(x.Right) && (lk != rk || lk == nkDec && lt.DecScale != rt.DecScale) {
		t.unsupported(x, "arithmetic on operands of two numeric kinds")
		return bad, true
	}
	if quotient, ok := t.deltaWholeQuotient(x, lt, rt); ok {
		return quotient, true
	}
	// A delta times a bounded whole number keeps the delta's scale.
	// A zero-place decimal factor represents the integer exactly.
	if x.Op == scan.STAR {
		switch {
		case lk == nkDec && isIntLike(rt) && !t.litLike(x.Right):
			if factor, ok := t.wholeDecimalFactor(x.Right, rt); ok {
				return ePrim("mul", t.runNumOperand(x.Left, ctx), factor), true
			}
		case rk == nkDec && isIntLike(lt) && !t.litLike(x.Left):
			if factor, ok := t.wholeDecimalFactor(x.Left, lt); ok {
				return ePrim("mul", factor, t.runNumOperand(x.Right, ctx)), true
			}
		}
	}
	if !(lk != nkNone || t.litLike(x.Left)) || !(rk != nkNone || t.litLike(x.Right)) {
		// Mixed arithmetic requires a supported exact lowering.
		t.unsupported(x, "arithmetic mixing an integer with a real value")
		return bad, true
	}
	l, r := t.runNumOperand(x.Left, ctx), t.runNumOperand(x.Right, ctx)
	switch x.Op {
	case scan.PLUS:
		return ePrim("add", l, r), true
	case scan.MINUS:
		return ePrim("sub", l, r), true
	case scan.STAR:
		if k == nkFloat {
			return ePrim("mul", l, r), true
		}
		if lk == nkDec && rk == nkDec {
			// the exact product has the places of both operands; only a
			// named rounding takes it (R-02-DELTA-3, roundCall)
			return ePrim("mul", l, r), true
		}
		t.unsupported(x, "a decimal times a run-time integer")
		return bad, true
	case scan.SLASH:
		if k == nkFloat {
			return ePrim("quot", l, r), true
		}
		if rt := t.typeOf(x); k == nkDec && rt != nil && rt.Kind == check.TkDecimal && ctx != nil && ctx.Kind == check.TkDecimal {
			// the quotient of a decimal by a decimal literal, the one `/` between decimals
			// outside `round` (R-02-DELTA-3 names the other): the exact quotient rounded half-even
			// to the places of its type, as the lowering does (`emitDeltaMulDiv`)
			places := func(e parse.Expr) (int, bool) {
				if t.litLike(e) {
					return ctx.DecScale, true // a literal is a decimal of the context's places
				}
				return t.decPlaces(e)
			}
			pl, okl := places(x.Left)
			pr, okr := places(x.Right)
			if okl && okr {
				return ctor("prim", map[string]T{
					"op": ctor("roundDiv", map[string]T{"dividendPlaces": num64(int64(pl)), "divisorPlaces": num64(int64(pr)),
						"places": num64(int64(rt.DecScale)), "mode": "halfEven"}),
					"args": list([]T{l, r})}), true
			}
		}
		t.unsupported(x, "a decimal quotient outside `round(a / b, to = T, mode = m)` (R-02-DELTA-3)")
		return bad, true
	case scan.EQEQ:
		return ePrim("eq", l, r), true
	case scan.SLASHEQ:
		return ePrim("ne", l, r), true
	case scan.LT:
		return ePrim("lt", l, r), true
	case scan.LTEQ:
		return ePrim("le", l, r), true
	case scan.GT:
		return ePrim("not", ePrim("le", l, r)), true
	case scan.GTEQ:
		return ePrim("not", ePrim("lt", l, r)), true
	}
	return nil, false
}

// roundModes: Math.Rounding's members in declaration order (math.brava) to the
// core's `RoundMode` constructors.
var roundModes = map[string]string{
	"HalfEven": "halfEven", "HalfUp": "halfUp", "HalfDown": "halfDown", "Floor": "floor",
	"Ceiling": "ceiling", "TowardZero": "towardZero", "AwayFromZero": "awayFromZero",
}

// roundMode reads the rounding mode argument: a member of `Math.Rounding` named
// in the call, the one thing the core's `roundDiv` takes as a parameter.
func (t *translator) roundMode(e parse.Expr) (string, bool) {
	switch m := e.(type) {
	case *parse.IdentExpr:
		s, ok := roundModes[m.Name.Name]
		return s, ok
	case *parse.MemberExpr:
		s, ok := roundModes[m.Member.Name]
		return s, ok
	}
	return "", false
}

// roundStepCall keeps the named step and dividend in written argument order.
func (t *translator) roundStepCall(c *parse.CallExpr) (T, bool) {
	if len(c.Args) != 3 {
		return nil, false
	}
	formals := []parse.Parameter{
		{Name: parse.Ident{Name: "x"}},
		{Name: parse.Ident{Name: "step"}},
		{Name: parse.Ident{Name: "mode"}},
	}
	bound, ok := t.orderArgsQuiet(c, formals)
	if !ok || bound[0].Value == nil || bound[1].Value == nil || bound[2].Value == nil {
		return nil, false
	}
	input, step, modeExpr := bound[0].Value, bound[1].Value, bound[2].Value
	mode, staticMode := t.roundMode(modeExpr)
	var modeType *check.TypeInfo
	if !staticMode {
		modeType = t.typeOf(modeExpr)
		if modeType == nil || modeType.Kind != check.TkEnum || modeType.EnumSubset || len(modeType.EnumNames) == 0 {
			return nil, false
		}
		for _, member := range modeType.EnumNames {
			if _, ok := roundModes[member]; !ok {
				return nil, false
			}
		}
	}
	ti, st := t.typeOf(input), t.typeOf(step)
	if kindOf(ti) != nkDec {
		return nil, false
	}
	var stepLiteral T
	if t.litLike(step) {
		n, ok := t.numRat(step, 0)
		if !ok {
			return nil, false
		}
		literal, ok := numLitRat(n, ti)
		if !ok {
			return nil, false
		}
		stepLiteral = eVal(literal)
	} else if kindOf(st) != nkDec || ti.DecScale != st.DecScale {
		return nil, false
	}
	places := ti.DecScale
	ty := storedDecimalTy(places)
	var params, args []T
	for _, index := range t.sourcePerm(c) {
		arg := c.Args[index]
		if arg.Mutable || arg.From || arg.KeyExpr != nil {
			return nil, false
		}
		switch arg.Value {
		case input:
			params = append(params, param("value", ty, false))
			args = append(args, t.runNumOperand(input, ti))
		case step:
			params = append(params, param("step", ty, false))
			if stepLiteral != nil {
				args = append(args, stepLiteral)
			} else {
				args = append(args, t.expr(step))
			}
		case modeExpr:
			if !staticMode {
				params = append(params, param("mode", t.ty(modeType, c), false))
				args = append(args, t.expr(modeExpr))
			}
		}
	}
	key, _ := Encode(params)
	name := fmt.Sprintf("roundstep'%s'%x", mode, hashOf(string(key)))
	if !t.genDone[name] {
		t.genDone[name] = true
		zero := eVal(valDec(big.NewInt(0), places))
		badStep := sCond(ePrim("le", eVar("step"), zero), []T{sRaise("assertError")}, nil)
		round := func(m string) T {
			multiple := ctor("prim", map[string]T{
				"op": ctor("roundDiv", map[string]T{
					"dividendPlaces": num64(int64(places)), "divisorPlaces": num64(int64(places)),
					"places": num64(0), "mode": m,
				}),
				"args": list([]T{eVar("value"), eVar("step")}),
			})
			return sRet(ePrim("mul", multiple, eVar("step")))
		}
		var result T
		if staticMode {
			result = round(mode)
		} else {
			patterns := make([]T, 0, len(modeType.EnumNames))
			arms := make([][]T, 0, len(modeType.EnumNames))
			for i, member := range modeType.EnumNames {
				patterns = append(patterns, patLit(t.nameOf(modeType), i))
				arms = append(arms, []T{round(roundModes[member])})
			}
			result = sCase(eVar("mode"), patterns, arms)
		}
		t.gen = append(t.gen, fn(name, params, ty, nil, nil, []T{badStep, result}))
	}
	return eCall(name, args), true
}

// roundDigitsHalfEven shares the checked operands between the executable
// nearest-even conversion and its proof binding.
func (t *translator) roundDigitsHalfEven(c *parse.CallExpr) (T, bool) {
	if len(c.Args) != 3 {
		return nil, false
	}
	formals := []parse.Parameter{
		{Name: parse.Ident{Name: "x"}},
		{Name: parse.Ident{Name: "to"}},
		{Name: parse.Ident{Name: "mode"}},
	}
	args, ok := t.orderArgsQuiet(c, formals)
	if !ok || args[0].Value == nil || args[1].Value == nil || args[2].Value == nil {
		return nil, false
	}
	arg := args[0].Value
	src := t.typeOf(arg)
	dest := t.typeSymOf(args[1].Value)
	mode, _, static := t.enumAttrMember(args[2].Value)
	if !check.IsApproximate(src) || src.HardwareName != "" || dest == nil ||
		!check.IsApproximate(dest.Type) || dest.Type.HardwareName != "" || !static || mode != "HalfEven" {
		return nil, false
	}
	if t.proof {
		return eConv(t.ty(dest.Type, c), t.expr(arg), 0), true
	}
	// The typed result checks the rounded value and normalizes signed zero.
	return eCall(t.fconvFn(src, dest.Type, c), []T{t.expr(arg)}), true
}

// roundCall translates the supported Math.round forms. A delta destination
// uses roundDiv (R-02-CONV-8, R-02-DELTA-3). An ordinary digits destination
// with a known HalfEven mode uses the nearest-even format conversion.
func (t *translator) roundCall(c *parse.CallExpr) (T, bool) {
	if rounded, ok := t.roundDigitsHalfEven(c); ok {
		return rounded, true
	}
	if rounded, ok := t.roundStepCall(c); ok {
		return rounded, true
	}
	if rounded, ok := t.roundDynamicDecimal(c); ok {
		return rounded, true
	}
	var arg, mode parse.Expr
	var to *check.TypeInfo
	pos := 0
	for _, a := range c.Args {
		switch a.Name.Name {
		case "to":
			to = t.typeOf(a.Value)
			if id, ok := a.Value.(*parse.IdentExpr); ok {
				if s := t.cr.Refs[id]; s != nil && s.Kind == check.SymType {
					to = s.Type
				}
			}
		case "mode":
			mode = a.Value
		case "":
			if pos == 0 {
				arg = a.Value
			} else if pos == 1 {
				mode = a.Value
			}
			pos++
		default:
			return nil, false
		}
	}
	if arg != nil && mode != nil && to == nil {
		if kindOf(t.typeOf(arg)) == nkFloat {
			if m, ok := t.roundMode(mode); ok {
				return t.floatWholeRound(arg, m), true
			}
		}
		// `round(x, mode)` of a decimal to an Integral (R-17-MATH-8): the primitive `decInt`
		if at := t.typeOf(arg); kindOf(at) == nkDec {
			m, ok := t.roundMode(mode)
			if !ok {
				// a mode held in a value: one arm per member of the enumeration
				if mt := t.typeOf(mode); mt != nil && mt.Kind == check.TkEnum && !mt.EnumSubset {
					name := fmt.Sprintf("rounddec'%d'%s", at.DecScale, t.nameOf(mt))
					if !t.genDone[name] {
						t.genDone[name] = true
						var pats []T
						var bodies [][]T
						for k, n := range mt.EnumNames {
							cm, known := roundModes[n]
							if !known {
								t.unsupported(c, "a rounding mode named %s", n)
								return bad, true
							}
							pats = append(pats, patLit(t.nameOf(mt), k))
							bodies = append(bodies, []T{sRet(ctor("prim", map[string]T{
								"op":   ctor("decInt", map[string]T{"places": num64(int64(at.DecScale)), "m": cm}),
								"args": list([]T{eVar("x")})}))})
						}
						t.gen = append(t.gen, fn(name, []T{param("x", t.ty(at, c), false), param("m", t.ty(mt, c), false)},
							tyIntegral, nil, nil, []T{sCase(eVar("m"), pats, bodies)}))
					}
					return eCall(name, []T{t.exprDec(arg), t.expr(mode)}), true
				}
				t.unsupported(c, "a rounding whose mode is not a named `Rounding` member")
				return bad, true
			}
			return ctor("prim", map[string]T{
				"op":   ctor("decInt", map[string]T{"places": num64(int64(at.DecScale)), "m": m}),
				"args": list([]T{t.exprDec(arg)})}), true
		}
	}
	if arg == nil || mode == nil || to == nil || to.Kind != check.TkDecimal {
		return nil, false
	}
	m, ok := t.roundMode(mode)
	if !ok {
		t.unsupported(c, "a rounding whose mode is not a named `Rounding` member")
		return bad, true
	}
	r := to.DecScale
	one := eVal(valDec(big.NewInt(1), 0))
	node := arg
	roundDiv := func(pa, pb int, a, b T) T {
		return ctor("prim", map[string]T{
			"op": ctor("roundDiv", map[string]T{"dividendPlaces": num64(int64(pa)), "divisorPlaces": num64(int64(pb)),
				"places": num64(int64(r)), "mode": m}),
			"args": list([]T{a, b})})
	}
	if bx, ok := node.(*parse.BinaryExpr); ok && bx.Op == scan.SLASH {
		lt, rt := t.typeOf(bx.Left), t.typeOf(bx.Right)
		if kindOf(lt) == nkDec && kindOf(rt) == nkDec {
			pl, okl := t.decPlaces(bx.Left)
			pr, okr := t.decPlaces(bx.Right)
			if okl && okr {
				return roundDiv(pl, pr, t.expr(bx.Left), t.expr(bx.Right)), true
			}
		}
	}
	if p, ok := t.decPlaces(node); ok {
		return roundDiv(p, 0, t.exprDec(node), one), true
	}
	return nil, false
}

// decPlaces: the number of decimal places the exact value of a decimal
// expression has in the core (Check.lean `mulKind`, `powKind`): a sum or
// difference keeps its operands' places, a product adds them, `a ** n`
// multiplies them by n; any other expression has its type's places.
func (t *translator) decPlaces(e parse.Expr) (int, bool) {
	ti := t.typeOf(e)
	if kindOf(ti) != nkDec {
		return 0, false
	}
	if b, ok := e.(*parse.BinaryExpr); ok {
		switch b.Op {
		case scan.STAR:
			pl, okl := t.decPlaces(b.Left)
			pr, okr := t.decPlaces(b.Right)
			if okl && okr {
				return pl + pr, true
			}
			if okl && (isIntLit(b.Right) || isIntLike(t.typeOf(b.Right))) {
				return pl, true
			}
			if okr && (isIntLit(b.Left) || isIntLike(t.typeOf(b.Left))) {
				return pr, true
			}
			return 0, false
		case scan.STARSTAR:
			p, ok := t.decPlaces(b.Left)
			if n, isLit := intLit(b.Right); ok && isLit && n.Sign() >= 0 && n.IsInt64() && n.Int64() <= 4096 {
				if n.Int64() <= 1 {
					// `x ** 0` is 1 and `x ** 1` is x, both at x's places (realPow)
					return p, true
				}
				return p * int(n.Int64()), true
			}
			return 0, false
		case scan.PLUS, scan.MINUS:
			pl, okl := t.decPlaces(b.Left)
			pr, okr := t.decPlaces(b.Right)
			if okl && okr && pl == pr {
				return pl, true
			}
			return 0, false
		case scan.SLASH:
			if !isIntLike(t.typeOf(b.Right)) || t.litLike(b.Right) {
				return 0, false
			}
		}
	}
	return ti.DecScale, true
}

func isIntLit(e parse.Expr) bool {
	_, ok := intLit(e)
	return ok
}

// exprDec translates a decimal expression at its exact places: a power with an
// exponent of two or more and a product are the core's `pow n` and `mul`,
// whose places `decPlaces` counts.
func (t *translator) exprDec(e parse.Expr) T {
	return t.expr(e)
}

// numConversion: `T(x)` for a float or decimal T.
func (t *translator) numConversion(c *parse.CallExpr, target *check.TypeInfo) (T, bool) {
	if len(c.Args) != 1 || c.Args[0].Name.Name != "" || c.Args[0].Mutable {
		return nil, false
	}
	arg := c.Args[0].Value
	if v, ok := t.runNumLit(arg, target); ok {
		return v, true
	}
	at := t.typeOf(arg)
	sameFormat := target.Kind == check.TkReal && at != nil && at.Kind == check.TkReal && digitsOf(at) == digitsOf(target) ||
		target.Kind == check.TkDecimal && at != nil && at.Kind == check.TkDecimal && at.DecScale == target.DecScale
	switch {
	case sameFormat:
		if at == target || t.numAncestor(target, at) {
			// a value of the target's own type, or of a subtype of it, widens implicitly
			return t.expr(arg), true
		}
		// another type of the same format (a wider subtype, a sibling): the
		// conversion is the binding of the result of a generated function whose
		// parameter is the format's intermediate, so its range check is the conversion's
		if target.Kind != check.TkDecimal {
			// the conversion of the format to itself (`fconv`), then the target's range check at
			// the return of the generated function
			return eCall(t.fconvFn(at, target, c), []T{t.expr(arg)}), true
		}
		return eCall(t.convNumFn(at, target, c), []T{t.expr(arg)}), true
	case target.Kind == check.TkReal && at != nil && at.Kind == check.TkReal:
		// a float of the other binary format (R-02-FLOAT-1): `fconv`, whose result the binding
		// of the target type range-checks
		return eCall(t.fconvFn(at, target, c), []T{t.expr(arg)}), true
	case target.Kind == check.TkReal && at != nil && isIntLike(at):
		return t.intToFloat(c, arg, target)
	case target.Kind == check.TkDecimal && at != nil && isIntLike(at):
		return t.intToDecimal(c, arg, target)
	case target.Kind == check.TkDecimal && at != nil && at.Kind == check.TkDecimal && at.DecScale < target.DecScale:
		// a widening conversion is exact (R-02-DELTA-CONV-PROMOTE): the units
		// scaled by the ratio, `roundDiv` by one with no digits lost
		return ctor("prim", map[string]T{
			"op": ctor("roundDiv", map[string]T{"dividendPlaces": num64(int64(at.DecScale)), "divisorPlaces": num64(0),
				"places": num64(int64(target.DecScale)), "mode": "halfEven"}),
			"args": list([]T{t.expr(arg), eVal(valDec(big.NewInt(1), 0))})}), true
	}
	return nil, false
}

// numNeg: `-x` of a float or decimal operand.
func (t *translator) numNeg(x *parse.UnaryExpr) (T, bool) {
	ti := t.typeOf(x.X)
	if kindOf(ti) == nkNone {
		if isNumLit(x) {
			if lt := t.typeOf(x); kindOf(lt) != nkNone {
				return t.runNumLit(x, lt)
			}
		}
		return nil, false
	}
	if isNumLit(x.X) {
		return t.runNumLit(x, ti)
	}
	return ePrim("neg", t.expr(x.X)), true
}

// realLiteral: a real literal in its checked type.
func (t *translator) realLiteral(x *parse.RealLiteral) T {
	ti := t.typeOf(x)
	if v, ok := t.runNumLit(x, ti); ok {
		return v
	}
	t.unsupported(x, "a real literal whose type the checker left open")
	return bad
}

var _ = strings.TrimSpace

// withSup records the declared ancestors of a `digits` or `delta` subtype
// (`type Penny is Currency 0.0..1.0`, R-02-SUBTYPE_ASSIGN-5), nearest first, as
// a range type lists its own (`ty0`).
func (t *translator) withSup(ty T, ti *check.TypeInfo) T {
	var sup []T
	for a := ti.Parent; a != nil && a.Kind == ti.Kind; a = a.Parent {
		sup = append(sup, t.nameOf(a))
	}
	if len(sup) == 0 {
		return ty
	}
	for _, v := range ty.(map[string]T) {
		v.(map[string]T)["sup"] = sup
	}
	return ty
}

// fconv: the float v as a float of the binary format of the type ti (the core's `fconv`).
func (t *translator) fconv(v T, ti *check.TypeInfo) T {
	to := "double"
	if digitsOf(ti) <= 6 {
		to = "single"
	}
	return ctor("prim", map[string]T{"op": ctor("fconv", map[string]T{"to": to}), "args": list([]T{v})})
}

// fconvFn: `conv'S'T(x: S) return T is return fconv(x)`, the conversion of a float type S to a float
// type T of the other binary format; the return binding is the conversion's range check
// (R-02-CONV-2).
func (t *translator) fconvFn(src, target *check.TypeInfo, at parse.Node) string {
	name := "fconv'" + t.nameOf(src) + "'" + t.nameOf(target)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	t.gen = append(t.gen, fn(name, []T{param("x", t.ty(src, at), false)}, t.ty(target, at), nil, nil,
		[]T{sRet(t.fconv(eVar("x"), target))}))
	return name
}

// libLiteralFloatWhole folds the proof of Math.floor, ceil and truncate
// on a checked digits literal construction using the existing CTE operation.
func (t *translator) libLiteralFloatWhole(c *parse.CallExpr, short string, fd *parse.FunctionDecl, local bool) (T, bool) {
	if local || fd == nil || t.px.libPkg[fd] != "Math" || len(c.Args) != 1 || !positionalArgs(c) {
		return nil, false
	}
	op := short
	switch short {
	case "floor", "ceil":
	case "truncate":
		op = "trunc"
	default:
		return nil, false
	}
	conversion, ok := c.Args[0].Value.(*parse.CallExpr)
	if !ok || len(conversion.Args) != 1 || !positionalArgs(conversion) {
		return nil, false
	}
	target := t.typeSymOf(conversion.Func)
	if target == nil || !check.IsApproximate(target.Type) || target.Type.HardwareName != "" {
		return nil, false
	}
	literal := conversion.Args[0].Value
	base := literal
	if unary, ok := literal.(*parse.UnaryExpr); ok && unary.Op == scan.MINUS {
		base = unary.X
	}
	if _, ok := base.(*parse.RealLiteral); !ok {
		return nil, false
	}
	n, ok := t.numRat(literal, 0)
	if !ok {
		return nil, false
	}
	single := check.IsSingle(target.Type)
	var value float64
	if single {
		f, _ := n.Float32()
		value = float64(f)
	} else {
		value, _ = n.Float64()
	}
	lo, hi := floatBounds(target.Type)
	if math.IsInf(value, 0) || value < math.Float64frombits(lo) || value > math.Float64frombits(hi) {
		return nil, false
	}
	if value == 0 {
		value = 0 // A checked digits construction normalizes zero.
	}
	rounded, ok := check.RoundIntegralFloat(op, value)
	if !ok {
		return nil, false
	}
	return fltConst(single, rounded), true
}

// libRealResult (run mode): a library function written over the library's `Real` (R-02-FLOAT-REAL-1)
// and called on a `digits` type T is the instance at T: its arguments are widened to the
// parameter (exact, exprAs) and the Real64 result is rounded once to binary32 (R-17-MATH-1; for the
// correctly rounded sqrt and the exact operations the two roundings agree), which the binding to T
// range-checks.
func (t *translator) libRealResult(c *parse.CallExpr, r T) T {
	at := t.typeOf(c)
	if at == nil || !check.IsApproximate(at) {
		return r
	}
	sym, _ := t.calleeSym(c)
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Returns) != 1 {
		return r
	}
	if rt := sym.Type.Returns[0]; rt == nil || rt.Kind != check.TkReal || check.IsApproximate(rt) {
		return r
	}
	return t.fconv(r, at)
}

// fixedCall translates `fixed(value, places, mode)` with literal places and a named
// rounding mode (R-17-FORMAT-1). Decimals round once with `roundDiv`, integers
// need only zero padding, and digits round from their exact binary value.
func (t *translator) fixedCall(c *parse.CallExpr) (T, bool) {
	var val, places, mode parse.Expr
	pos := 0
	for _, a := range c.Args {
		switch a.Name.Name {
		case "value":
			val = a.Value
		case "places":
			places = a.Value
		case "mode":
			mode = a.Value
		case "":
			switch pos {
			case 0:
				val = a.Value
			case 1:
				places = a.Value
			case 2:
				mode = a.Value
			}
			pos++
		default:
			return nil, false
		}
	}
	if val == nil || places == nil || mode == nil {
		return nil, false
	}
	n, staticPlaces := intLit(places)
	m, staticMode := t.roundMode(mode)
	if !staticPlaces || !staticMode {
		return t.fixedDynamic(c, val, places, mode)
	}
	if !n.IsInt64() || n.Sign() < 0 || n.Int64() > 38 {
		return nil, false
	}
	if t.intOperand(val) {
		whole := eCall(t.textFn("int", nil, c), []T{t.expr(val)})
		if n.Sign() == 0 {
			return whole, true
		}
		return ePrim("concat", whole, t.textLit("."+strings.Repeat("0", int(n.Int64())))), true
	}
	vt := t.typeOf(val)
	if kindOf(vt) == nkFloat {
		return t.floatFixed(c, val, n.Int64(), m), true
	}
	if kindOf(vt) != nkDec {
		return nil, false
	}
	if n.Sign() == 0 {
		// no decimal point: the rounded integer's digits
		whole := ctor("prim", map[string]T{
			"op":   ctor("decInt", map[string]T{"places": num64(int64(vt.DecScale)), "m": m}),
			"args": list([]T{t.expr(val)})})
		return eCall(t.textFn("int", nil, c), []T{whole}), true
	}
	one := eVal(valDec(big.NewInt(1), 0))
	rounded := ctor("prim", map[string]T{
		"op": ctor("roundDiv", map[string]T{"dividendPlaces": num64(int64(vt.DecScale)), "divisorPlaces": num64(0),
			"places": num64(n.Int64()), "mode": m}),
		"args": list([]T{t.expr(val), one})})
	return ePrim("text", rounded), true
}

// roundDynamicDecimal selects an existing scaled quotient for a runtime mode.
func (t *translator) roundDynamicDecimal(c *parse.CallExpr) (T, bool) {
	if len(c.Args) != 3 {
		return nil, false
	}
	formals := []parse.Parameter{
		{Name: parse.Ident{Name: "x"}},
		{Name: parse.Ident{Name: "to"}},
		{Name: parse.Ident{Name: "mode"}},
	}
	bound, ok := t.orderArgsQuiet(c, formals)
	if !ok || bound[0].Value == nil || bound[1].Value == nil || bound[2].Value == nil {
		return nil, false
	}
	value, target, mode := bound[0].Value, bound[1].Value, bound[2].Value
	if _, staticMode := t.roundMode(mode); staticMode {
		return nil, false
	}
	// The operand has already been bound to its decimal format. Intermediate
	// products and quotients need their own lowering before choosing a mode.
	switch value.(type) {
	case *parse.BinaryExpr, *parse.UnaryExpr:
		return nil, false
	}
	input, result, modeType := t.typeOf(value), t.typeOf(target), t.typeOf(mode)
	if id, ok := target.(*parse.IdentExpr); ok {
		if sym := t.cr.Refs[id]; sym != nil && sym.Kind == check.SymType {
			result = sym.Type
		}
	}
	if kindOf(input) != nkDec || kindOf(result) != nkDec || modeType == nil ||
		modeType.Kind != check.TkEnum || modeType.EnumSubset || len(modeType.EnumNames) == 0 {
		return nil, false
	}
	for _, member := range modeType.EnumNames {
		if _, ok := roundModes[member]; !ok {
			return nil, false
		}
	}
	var params, args []T
	for _, i := range t.sourcePerm(c) {
		arg := c.Args[i]
		if arg.Mutable || arg.From || arg.KeyExpr != nil {
			return nil, false
		}
		switch arg.Value {
		case value:
			params = append(params, param("value", t.ty(input, c), false))
			args = append(args, t.expr(value))
		case mode:
			params = append(params, param("mode", t.ty(modeType, c), false))
			args = append(args, t.expr(mode))
		}
	}
	resultTy := t.ty(result, c)
	key, _ := Encode([]T{params, resultTy})
	name := fmt.Sprintf("round_to_decimal'%x", hashOf(string(key)))
	if !t.genDone[name] {
		t.genDone[name] = true
		pats := make([]T, 0, len(modeType.EnumNames))
		arms := make([][]T, 0, len(modeType.EnumNames))
		one := eVal(valDec(big.NewInt(1), 0))
		for i, member := range modeType.EnumNames {
			pats = append(pats, patLit(t.nameOf(modeType), i))
			rounded := ctor("prim", map[string]T{
				"op": ctor("roundDiv", map[string]T{"dividendPlaces": num64(int64(input.DecScale)),
					"divisorPlaces": num64(0), "places": num64(int64(result.DecScale)), "mode": roundModes[member]}),
				"args": list([]T{eVar("value"), one}),
			})
			arms = append(arms, []T{sRet(rounded)})
		}
		t.gen = append(t.gen, fn(name, params, resultTy, nil, nil, []T{sCase(eVar("mode"), pats, arms)}))
	}
	return eCall(name, args), true
}
