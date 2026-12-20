package check

import (
	"math/big"

	"bravac/parse"
	"bravac/scan"
)

// checkIntRangeBounds enforces R-02-INT_RANGE-7 on the bounds of an
// integer range type (`type T is a..b`, `type T is Base a..b`, an
// anonymous `a..b` in a type position): each bound is static, and the
// range is not empty. lo / hi are the bounds resolveRangeBoundBig
// folded (lok / hok false when it could not).
//
// Finding #2255: a bound the folder could not evaluate used to leave the
// field at 0 silently — `type Total is 1..240 / 2` declared the empty
// range 1..0 and surfaced only as an E_UNPROVEN far from the cause.
//
// It reports at most once per range (rangeDeclReported) and returns
// false when the declaration is rejected.
func (r *resolver) checkIntRangeBounds(low, high parse.Expr, lo, hi *big.Int, lok, hok bool) bool {
	if low == nil || high == nil {
		return true
	}
	report := func(span parse.Span, code, format string, args ...any) bool {
		if r.rangeDeclReported == nil {
			r.rangeDeclReported = map[parse.Expr]bool{}
		}
		if !r.rangeDeclReported[low] {
			r.rangeDeclReported[low] = true
			r.errorf(span, code, format, args...)
		}
		return false
	}
	for _, b := range []struct {
		e  parse.Expr
		ok bool
	}{{low, lok}, {high, hok}} {
		if b.ok {
			continue
		}
		n, why := r.nonStaticBound(b.e)
		switch why {
		case "":
			// An unresolved name, a type declared later, Count'last
			// (reported by R-02-COUNT-9) and the like: left to the rules
			// that own them.
		case "div":
			bin := n.(*parse.BinaryExpr)
			hint := ""
			if l, lok := r.resolveRangeBoundBig(bin.Left); lok {
				if d, dok := r.resolveRangeBoundBig(bin.Right); dok && d.Sign() != 0 {
					q := new(big.Int).Div(l, d) // Euclidean, as Math.quotient (R-09-DIV-3)
					hint = "; write the bound's value, " + q.String()
				}
			}
			return report(bin.Span, "E_TYPE",
				"integer `/` is not defined (R-01-OP_ARITH-3): a range bound is a static integer expression, of integer literals and named numbers under unary -, +, -, * and ** (R-02-INT_RANGE-7)%s", hint)
		default:
			return report(parse.NodeSpan(n), "E_RANGE",
				"a bound of an integer range type must be static: integer literals and named numbers under unary -, +, -, * and **, or 'first / 'last / 'count of a bounded type declared before it; %s is not (R-02-INT_RANGE-7)", why)
		}
	}
	if lok && hok && lo.Cmp(hi) > 0 {
		return report(parse.NodeSpan(low), "E_RANGE",
			"the range %s..%s is empty: its lower bound exceeds its upper bound, so the type would have no values and no binding to it could ever be proven (R-02-INT_RANGE-7)",
			lo.String(), hi.String())
	}
	return true
}

// nonStaticBound finds the part of a range bound that keeps it from being
// static: integer `/` ("div"), a call, another operator, or a variable.
// It returns "" when the bound has no such part.
func (r *resolver) nonStaticBound(e parse.Expr) (parse.Node, string) {
	switch x := e.(type) {
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS || x.Op == scan.PLUS {
			return r.nonStaticBound(x.X)
		}
		return x, "this operator"
	case *parse.BinaryExpr:
		switch x.Op {
		case scan.SLASH:
			if n, why := r.nonStaticBound(x.Left); why != "" {
				return n, why
			}
			if n, why := r.nonStaticBound(x.Right); why != "" {
				return n, why
			}
			return x, "div"
		case scan.PLUS, scan.MINUS, scan.STAR, scan.STARSTAR:
			if n, why := r.nonStaticBound(x.Left); why != "" {
				return n, why
			}
			return r.nonStaticBound(x.Right)
		}
		return x, "this operator"
	case *parse.CallExpr:
		return x, "a call"
	case *parse.IdentExpr:
		if r.scope != nil {
			if sym := r.scope.Lookup(x.Name.Name); sym != nil &&
				(sym.Kind == SymVariable || sym.Kind == SymParameter) {
				return x, "the variable " + x.Name.Name
			}
		}
	}
	return nil, ""
}
