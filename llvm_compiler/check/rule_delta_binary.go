package check

import (
	"math/big"
	"strconv"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// ruleDeltaBinaryPrecision enforces R-02-DELTA-3: binary `*` and `/`
// between two delta operands name their destination precision and
// their rounding mode, so they appear only as the first argument of
// `round(..., to = T, mode = m)` (R-02-CONV-8). The rule fires on any
// other such BinaryExpr; a conversion `T(a / b)` names no mode and is
// rejected too (finding #692).
func (c *checker) ruleDeltaBinaryPrecision(bin *parse.BinaryExpr) {
	if bin == nil {
		return
	}
	if bin.Op == scan.STARSTAR {
		// R-00-REALPOW-1: a delta power with n >= 2 has n·K places, a
		// product of delta values; n = 0 and n = 1 are exact at K.
		if !IsExact(c.cr.TypeOf[bin.Left]) || c.deltaConvArg[bin] {
			return
		}
		if lit, ok := bin.Right.(*parse.IntLiteral); ok {
			if n, err := strconv.ParseInt(strings.ReplaceAll(lit.Text, "_", ""), 0, 64); err == nil && n >= 2 {
				if _, exact := DeltaLiteralPow(bin.Left, c.cr.TypeOf[bin.Left], n); exact {
					return // a static power, exact at the base's precision
				}
				c.errorf(bin.Span, "E_DELTA_BINARY_RESULT_PRECISION",
					"`a ** %d` on a `delta` base has %d times the base's places and names its precision and rounding mode: write `round(a ** %d, to = T, mode = m)` (R-00-REALPOW-1, R-02-DELTA-3)",
					n, n, n)
			}
		}
		return
	}
	if bin.Op != scan.STAR && bin.Op != scan.SLASH {
		return
	}
	lt := c.cr.TypeOf[bin.Left]
	rt := c.cr.TypeOf[bin.Right]
	if !IsExact(lt) || !IsExact(rt) {
		return
	}
	if c.deltaConvArg[bin] {
		return
	}
	c.errorf(bin.Span, "E_DELTA_BINARY_RESULT_PRECISION",
		"binary `%s` between two `delta` operands names its precision and rounding mode: write `round(a %s b, to = T, mode = m)` (R-02-DELTA-3)",
		opSymbol(bin.Op), opSymbol(bin.Op))
}

// recordDeltaConvArg notes that the first argument of
// `round(x, to = T, mode = m)` is exempt from R-02-DELTA-3. Run during
// the CallExpr arm of ruleExpr so that the BinaryExpr inside the call
// is excused before its own arm runs.
func (c *checker) recordDeltaConvArg(call *parse.CallExpr) {
	if call == nil || len(call.Args) < 2 {
		return
	}
	name := ""
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		name = fn.Name.Name
	case *parse.MemberExpr:
		if obj, ok := fn.Object.(*parse.IdentExpr); ok && obj.Name.Name == "Math" {
			name = fn.Member.Name
		}
	}
	if name != "round" {
		return
	}
	hasTo, hasMode := false, false
	var first parse.Expr
	for i, a := range call.Args {
		switch {
		case a.Name.Name == "to":
			hasTo = true
		case a.Name.Name == "mode":
			hasMode = true
		case a.Name.Name == "x" || (a.Name.Name == "" && i == 0):
			first = a.Value
		case a.Name.Name == "" && i > 0:
			hasMode = true
		}
	}
	if !hasTo || !hasMode || first == nil {
		return
	}
	if bin, ok := first.(*parse.BinaryExpr); ok {
		if c.deltaConvArg == nil {
			c.deltaConvArg = map[*parse.BinaryExpr]bool{}
		}
		c.deltaConvArg[bin] = true
	}
}

// opSymbol returns the source spelling of a binary operator token,
// used in the M3 B-strict diagnostic to render `*` / `/`.
func opSymbol(op scan.TokenKind) string {
	switch op {
	case scan.STAR:
		return "*"
	case scan.SLASH:
		return "/"
	}
	return "?"
}

// DeltaLiteralPow folds `lit ** n` for a literal base of the delta type bt:
// the exact power in bt's units, and whether it is exact at bt's precision
// (a static expression, R-02-NAMEDNUM-1; R-00-REALPOW-1).
func DeltaLiteralPow(base parse.Expr, bt *TypeInfo, n int64) (*big.Int, bool) {
	if bt == nil || n < 0 || n > 4096 {
		return nil, false
	}
	neg := false
	if u, ok := base.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
		neg, base = true, u.X
	}
	var text string
	switch x := base.(type) {
	case *parse.RealLiteral:
		text = x.Text
	case *parse.IntLiteral:
		text = x.Text
	default:
		return nil, false
	}
	r, ok := new(big.Rat).SetString(strings.ReplaceAll(text, "_", ""))
	if !ok {
		return nil, false
	}
	if neg {
		r.Neg(r)
	}
	p := new(big.Rat).SetInt64(1)
	for i := int64(0); i < n; i++ {
		p.Mul(p, r)
	}
	p.Mul(p, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(bt.DecScale)), nil)))
	if !p.IsInt() {
		return nil, false
	}
	return new(big.Int).Set(p.Num()), true
}
