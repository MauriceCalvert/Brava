package check

import (
	"math"
	"math/big"
	"strconv"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// Static float bindings: the float counterpart of the static range check
// (finding #785). R-02-FLOAT-INF, R-02-FLOAT-NAN and R-02-FLOAT-CEILING
// are proof obligations (R-00-VERIFY-4 item 5) that the proof layer
// discharges; proof is a language rule (R-00-VERIFY-3), so an IEEE-float
// expression whose value is known at compile time — float and integer
// literals, constants, `T(x)` conversions to a digits type, and `+ - * /`
// over those — is evaluated here, in source order and in each operation's
// format (binary32 for `digits 1..6`, R-02-FLOAT-1), and a failure that
// happens on every execution is rejected on every build:
//
//   - a quotient by a static zero: `E_UNPROVEN` (R-09-DIV-7), and when
//     the dividend is zero too the NaN of R-02-FLOAT-NAN;
//   - an operation whose rounded result is ±∞ in its format:
//     `E_FLOAT_CEILING` (R-02-FLOAT-CEILING);
//   - a static value bound to a digits type outside its declared range:
//     `E_UNPROVEN` (R-02-FLOAT-INF).

// checkStaticFloat judges the binding of e to the digits type to.
func (c *checker) checkStaticFloat(e parse.Expr, to *TypeInfo, what string) {
	v, ok, reported := c.staticFloatValue(e, to, 0)
	if !ok || reported || !to.HasRealBounds {
		return
	}
	if call, isCall := e.(*parse.CallExpr); isCall && IsApproximate(c.conversionTarget(call)) {
		return // the conversion site checks the exact value (ruleConversionExact)
	}
	if v < to.RealLow || v > to.RealHigh {
		name := c.typeName(to)
		if name == "" {
			name = "the target type"
		}
		c.errorf(parse.NodeSpan(e), "E_UNPROVEN",
			"%s binds the static value %s to %s (%s..%s): it is outside the declared range and would panic RangeOverflow (R-02-FLOAT-INF, R-00-VERIFY-4)",
			what, fmtFloat(v), name, fmtFloat(to.RealLow), fmtFloat(to.RealHigh))
	}
}

func fmtFloat(v float64) string { return strconv.FormatFloat(v, 'g', -1, 64) }

// ParseRealLiteral parses the source spelling directly in its context's
// format. On binary32 overflow it retains the binary64 result for the
// existing range and overflow checks.
func ParseRealLiteral(text string, single bool) (float64, error) {
	text = strings.ReplaceAll(text, "_", "")
	if single {
		if f, err := strconv.ParseFloat(text, 32); err == nil {
			return f, nil
		}
	}
	return strconv.ParseFloat(text, 64)
}

// foldSingleLiteralArithmetic evaluates a literal-only expression before
// rounding it to binary32. A lone literal already rounds in its own path.
// Division by zero and overflow retain the existing diagnostics.
func (c *checker) foldSingleLiteralArithmetic(e parse.Expr) {
	x := e
	for {
		u, ok := x.(*parse.UnaryExpr)
		if !ok {
			break
		}
		x = u.X
	}
	if _, ok := x.(*parse.BinaryExpr); !ok {
		return
	}
	if _, ok := c.cr.SingleFolds[e]; ok {
		return
	}
	r, ok := c.staticRat(e, nil, 0)
	if !ok {
		return
	}
	f, _ := r.Float32()
	if math.IsInf(float64(f), 0) {
		return
	}
	if c.cr.SingleFolds == nil {
		c.cr.SingleFolds = make(map[parse.Expr]float64)
	}
	c.cr.SingleFolds[e] = float64(f)
}

// roundToFormat rounds v to the format of the digits type ft: binary32
// for a single-precision type, binary64 otherwise.
func roundToFormat(v float64, ft *TypeInfo) float64 {
	if IsSingle(ft) {
		return float64(float32(v))
	}
	return v
}

// staticFloatValue evaluates e when it is compile-time known. ft is the
// digits type the context gives e. reported is true when a failure was
// reported inside e (the binding is then not judged again).
func (c *checker) staticFloatValue(e parse.Expr, ft *TypeInfo, depth int) (v float64, ok, reported bool) {
	if e == nil || depth > 32 {
		return 0, false, false
	}
	if f, ok := c.cr.SingleFolds[e]; ok {
		return f, true, false
	}
	if t := c.cr.TypeOf[e]; IsApproximate(t) {
		ft = t
	}
	switch x := e.(type) {
	case *parse.RealLiteral:
		f, err := ParseRealLiteral(x.Text, IsSingle(ft))
		if err != nil || math.IsInf(f, 0) {
			return 0, false, false
		}
		return f, true, false
	case *parse.IntLiteral:
		n, okN := new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0)
		if !okN {
			return 0, false, false
		}
		f, _ := new(big.Float).SetInt(n).Float64()
		if math.IsInf(f, 0) {
			return 0, false, false
		}
		return f, true, false
	case *parse.UnaryExpr:
		v, ok, rep := c.staticFloatValue(x.X, ft, depth+1)
		if !ok || rep {
			return 0, false, rep
		}
		switch x.Op {
		case scan.MINUS:
			return -v, true, false
		case scan.PLUS:
			return v, true, false
		}
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym == nil || sym.Kind != SymConstant {
			return 0, false, false
		}
		if cd, okD := sym.Decl.(*parse.ConstDecl); okD && cd.Init != nil {
			v, ok, _ := c.staticFloatValue(cd.Init, ft, depth+1)
			return v, ok, false // the constant's own binding is judged at its declaration
		}
	case *parse.CallExpr:
		// T(x) to a digits type: x's value, which the conversion site
		// itself checks against T (ruleConversionExact).
		t := c.conversionTarget(x)
		if !IsApproximate(t) {
			return 0, false, false
		}
		v, ok, rep := c.staticFloatValue(x.Args[0].Value, t, depth+1)
		if !ok || rep || (t.HasRealBounds && (v < t.RealLow || v > t.RealHigh)) {
			return 0, false, rep
		}
		return roundToFormat(v, t), true, false
	case *parse.BinaryExpr:
		if !IsApproximate(ft) {
			return 0, false, false
		}
		l, lok, lrep := c.staticFloatValue(x.Left, ft, depth+1)
		if lrep {
			return 0, false, true
		}
		r, rok, rrep := c.staticFloatValue(x.Right, ft, depth+1)
		if rrep {
			return 0, false, true
		}
		if !lok || !rok {
			return 0, false, false
		}
		var res float64
		sym := map[scan.TokenKind]string{scan.PLUS: "+", scan.MINUS: "-", scan.STAR: "*", scan.SLASH: "/"}[x.Op]
		switch x.Op {
		case scan.PLUS:
			res = l + r
		case scan.MINUS:
			res = l - r
		case scan.STAR:
			res = l * r
		case scan.SLASH:
			if r == 0 {
				if l == 0 {
					c.errorf(parse.NodeSpan(x), "E_UNPROVEN",
						"0.0 / 0.0 on static operands is NaN: no IEEE-float operation may produce NaN (R-02-FLOAT-NAN, R-00-VERIFY-4)")
				} else {
					c.errorf(parse.NodeSpan(x), "E_UNPROVEN",
						"the divisor is the static value 0.0: a float divisor must be proven non-zero (R-09-DIV-7, R-00-VERIFY-4)")
				}
				return 0, false, true
			}
			res = l / r
		default:
			return 0, false, false
		}
		res = roundToFormat(res, ft)
		if math.IsInf(res, 0) {
			c.errorf(parse.NodeSpan(x), "E_FLOAT_CEILING",
				"%s %s %s on static operands overflows the format of %s to ±∞ (R-02-FLOAT-CEILING)",
				fmtFloat(l), sym, fmtFloat(r), c.floatTypeName(ft))
			return 0, false, true
		}
		return res, true, false
	}
	return 0, false, false
}

func (c *checker) floatTypeName(t *TypeInfo) string {
	if n := c.typeName(t); n != "" {
		return n
	}
	return "the float type"
}
