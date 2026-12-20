package check

import (
	"math/big"

	"bravac/parse"
	"bravac/scan"
)

// The named rounding of a delta (finding #1090, R-02-CONV-8, R-02-DELTA-3,
// R-17-MATH-8/-9): `round(a * b | a / b | a ** n, to = T, mode = m)`,
// `round(x, to = T, mode = m)`, `round(x, step = s, mode = m)` and
// `round(x, mode)` of a delta. The exact result is the rational N / D
// (the product, quotient, power or value in the destination's units), made
// an integer once in mode m, then bound to T (RangeOverflow outside its
// range). Operands that are not deltas of one scale, a divisor of zero, a
// step that is not positive are unsupported: the constant keeps its read.
// The rounding is exact at any width (R-02-DELTA-1: a delta is exact, its
// values reaching the signed 128-bit word); the run-time rounding forms its
// quotient in a 64-bit word and panics RangeOverflow beyond it, finding
// #1671, so a constant whose rounded result passes that word is the spec's
// value where its run-time evaluation is not.

var cteRoundingModes = []string{"HalfEven", "HalfUp", "HalfDown", "Floor", "Ceiling", "TowardZero", "AwayFromZero"}

// cteIsMathRound reports whether x calls Math's `round`.
func cteIsMathRound(env *cteEnv, x *parse.CallExpr) bool {
	if env.cr == nil {
		return false
	}
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		if fn.Name.Name != "round" {
			return false
		}
		sym := env.cr.Refs[fn]
		if sym == nil || sym.Kind != SymFunction {
			return false
		}
		if IsPackageMember(sym, "Math") {
			return true
		}
		for _, o := range sym.Overloads {
			if IsPackageMember(o, "Math") {
				return true
			}
		}
	case *parse.MemberExpr:
		if fn.Member.Name != "round" {
			return false
		}
		obj, ok := fn.Object.(*parse.IdentExpr)
		if !ok {
			return false
		}
		sym := env.cr.Refs[obj]
		return sym != nil && sym.Kind == SymPackage && (sym.Name == "Math" || obj.Name.Name == "Math")
	}
	return false
}

// cteRoundMode is the ordinal of the Math.Rounding member the expression
// names, -1 for any other expression.
func cteRoundMode(env *cteEnv, e parse.Expr) int {
	var name string
	switch m := e.(type) {
	case *parse.IdentExpr:
		name = m.Name.Name
	case *parse.MemberExpr:
		name = m.Member.Name
	default:
		return -1
	}
	ti := env.cr.TypeOf[e]
	if m, ok := e.(*parse.MemberExpr); ok && cteNamesRounding(m.Object) && (ti == nil || ti.Kind != TkEnum) {
		// a qualified member (`Math.Rounding.HalfEven`, `Rounding.HalfEven`):
		// the checker records no enumeration type for it, the Math
		// package's enumeration is named by its qualifier
		for i, n := range cteRoundingModes {
			if n == name {
				return i
			}
		}
		return -1
	}
	if ti == nil || ti.Kind != TkEnum || len(ti.EnumNames) != len(cteRoundingModes) {
		return -1
	}
	for i, n := range cteRoundingModes {
		if ti.EnumNames[i] != n {
			return -1
		}
		if n == name {
			return i
		}
	}
	return -1
}

// cteNamesRounding reports whether x names Math's `Rounding` enumeration
// (`Rounding` or `Math.Rounding`).
func cteNamesRounding(x parse.Expr) bool {
	switch o := x.(type) {
	case *parse.IdentExpr:
		return o.Name.Name == "Rounding"
	case *parse.MemberExpr:
		id, ok := o.Object.(*parse.IdentExpr)
		return ok && id.Name.Name == "Math" && o.Member.Name == "Rounding"
	}
	return false
}

// cteRoundQuotient is N / D (D > 0) made an integer in mode m (the
// Math.Rounding ordinal).
func cteRoundQuotient(n, d *big.Int, mode int) *big.Int {
	q, r := new(big.Int).QuoRem(n, d, new(big.Int))
	if r.Sign() == 0 {
		return q
	}
	away := func() *big.Int { // one step away from zero
		if n.Sign() < 0 {
			return q.Sub(q, big.NewInt(1))
		}
		return q.Add(q, big.NewInt(1))
	}
	switch mode {
	case 3: // Floor
		if r.Sign() < 0 {
			return q.Sub(q, big.NewInt(1))
		}
		return q
	case 4: // Ceiling
		if r.Sign() > 0 {
			return q.Add(q, big.NewInt(1))
		}
		return q
	case 5: // TowardZero
		return q
	case 6: // AwayFromZero
		return away()
	}
	twice := new(big.Int).Lsh(new(big.Int).Abs(r), 1)
	switch c := twice.Cmp(d); {
	case c < 0:
		return q
	case c > 0:
		return away()
	}
	switch mode {
	case 0: // HalfEven
		if q.Bit(0) == 0 {
			return q
		}
		return away()
	case 1: // HalfUp: ties away from zero
		return away()
	}
	return q // HalfDown: ties toward zero
}

// cteMathRound evaluates a call of Math.round on deltas; handled is false
// for any other call.
func cteMathRound(env *cteEnv, x *parse.CallExpr) (v cteValue, err *cteError, handled bool) {
	if !cteIsMathRound(env, x) {
		return cteValue{}, nil, false
	}
	var valE, toE, stepE, modeE parse.Expr
	pos := 0
	for _, a := range x.Args {
		if a.Mutable || a.From || a.KeyExpr != nil {
			return cteValue{}, cteErr(cteUnsupported, "cte: round with a non-plain argument"), true
		}
		switch a.Name.Name {
		case "to":
			toE = a.Value
		case "mode":
			modeE = a.Value
		case "step":
			stepE = a.Value
		case "x":
			valE = a.Value
		case "":
			switch pos {
			case 0:
				valE = a.Value
			case 1:
				if len(x.Args) == 3 {
					stepE = a.Value // round(x, step, mode)
				} else {
					modeE = a.Value
				}
			default:
				modeE = a.Value
			}
			pos++
		default:
			return cteValue{}, cteErr(cteUnsupported, "cte: round with argument %q", a.Name.Name), true
		}
	}
	unsupported := func(why string) (cteValue, *cteError, bool) {		return cteValue{}, cteErr(cteUnsupported, "cte: round not folded: %s", why), true
	}
	if valE == nil || modeE == nil {
		return unsupported("shape")
	}
	mode := cteRoundMode(env, modeE)
	if mode < 0 {
		return unsupported("mode")
	}
	switch {
	case toE != nil:
		dst := env.cr.TypeOf[x]
		if dst == nil || dst.Kind != TkDecimal || stepE != nil {
			return unsupported("destination")
		}
		n, d, err := cteRoundOperand(env, valE, dst.DecScale)
		if err != nil {
			return cteValue{}, err, true
		}
		if n == nil {
			return unsupported("operand")
		}
		out := cteRoundQuotient(n, d, mode)
		res, perr := cteDecBindCheck(cteDec(out, dst.DecScale), dst)
		if perr != nil {
			return cteValue{}, perr, true
		}
		return res, nil, true
	case stepE != nil:
		v, err := cteInterpret(env, valE)
		if err != nil {
			return cteValue{}, err, true
		}
		s, err := cteInterpret(env, stepE)
		if err != nil {
			return cteValue{}, err, true
		}
		if v.kind != cvDec || s.kind != cvDec || v.dscale != s.dscale || s.dec.Sign() <= 0 {
			return unsupported("step operands")
		}
		out := cteRoundQuotient(v.dec, s.dec, mode)
		out.Mul(out, s.dec)
		return cteDec(out, v.dscale), nil, true
	}
	v, err = cteInterpret(env, valE)
	if err != nil {
		return cteValue{}, err, true
	}
	if v.kind != cvDec {
		return unsupported("operand")
	}
	return cteBigInt(cteRoundQuotient(v.dec, pow10Big(v.dscale), mode)), nil, true
}

// cteRoundOperand is the exact value of x in the units of scale kt as the
// rational n / d (d > 0): the product, quotient or power of deltas of one
// scale, or a delta or integer value. n is nil for an operand the
// evaluator does not model.
func cteRoundOperand(env *cteEnv, x parse.Expr, kt int) (n, d *big.Int, err *cteError) {
	one := big.NewInt(1)
	bin, isBin := x.(*parse.BinaryExpr)
	switch {
	case isBin && (bin.Op == scan.STAR || bin.Op == scan.SLASH):
		l, err := cteInterpret(env, bin.Left)
		if err != nil {
			return nil, nil, err
		}
		r, err := cteInterpret(env, bin.Right)
		if err != nil {
			return nil, nil, err
		}
		if l.kind != cvDec || r.kind != cvDec || l.dscale != r.dscale {
			return nil, nil, nil
		}
		k := l.dscale
		if bin.Op == scan.STAR {
			n = new(big.Int).Mul(l.dec, r.dec)
			if e := kt - 2*k; e >= 0 {
				return n.Mul(n, pow10Big(e)), one, nil
			} else {
				return n, pow10Big(-e), nil
			}
		}
		if r.dec.Sign() == 0 {
			return nil, nil, nil // the run-time DivisionByZero stays at run time
		}
		n = new(big.Int).Mul(l.dec, pow10Big(kt))
		d = new(big.Int).Set(r.dec)
		if d.Sign() < 0 {
			n.Neg(n)
			d.Neg(d)
		}
		return n, d, nil
	case isBin && bin.Op == scan.STARSTAR:
		lit, ok := bin.Right.(*parse.IntLiteral)
		if !ok {
			return nil, nil, nil
		}
		exp, ok := parseBigIntLiteral(lit.Text)
		if !ok || !exp.IsInt64() || exp.Int64() < 2 || exp.Int64() > 64 {
			return nil, nil, nil
		}
		b, err := cteInterpret(env, bin.Left)
		if err != nil {
			return nil, nil, err
		}
		if b.kind != cvDec {
			return nil, nil, nil
		}
		p := new(big.Int).Exp(b.dec, exp, nil)
		if e := int64(kt) - exp.Int64()*int64(b.dscale); e >= 0 {
			return p.Mul(p, pow10Big(int(e))), one, nil
		} else {
			return p, pow10Big(int(-e)), nil
		}
	}
	v, err := cteInterpret(env, x)
	if err != nil {
		return nil, nil, err
	}
	switch {
	case v.kind == cvInt:
		return new(big.Int).Mul(v.bigVal(), pow10Big(kt)), one, nil
	case v.kind == cvDec && v.dscale <= kt:
		return new(big.Int).Mul(v.dec, pow10Big(kt-v.dscale)), one, nil
	case v.kind == cvDec:
		return new(big.Int).Set(v.dec), pow10Big(v.dscale - kt), nil
	}
	return nil, nil, nil
}
