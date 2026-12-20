package check

import (
	"fmt"
	"math/big"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// The storage of an `Integral` parameter (R-02-COUNT-1, R-02-COUNT-16,
// finding #563).
//
// `Integral` is every integer, exactly, and any integer range value
// passes to an `Integral` parameter. Every such value is a range value or
// an exact intermediate, so it lies within the 128-bit storage of
// R-02-INT_RANGE-3. Inside the callee the parameter's bounds are those
// its `require` clauses state (R-02-COUNT-16): a parameter whose
// `require` bounds lie within the signed 64-bit word is carried in that
// word, at full speed; any other `Integral` parameter is carried as the
// signed 128-bit word, typed wideIntegral, so wide arguments reach the
// callee exactly (Clock's `microseconds(n)` spans the full Timestamp
// range).

var (
	wideIntegralLow  = new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 127))
	wideIntegralHigh = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1))

	// wideIntegral is the type of an `Integral` parameter carried at 128
	// bits: a wide range over the whole signed 128-bit word that reads,
	// and is named, as `Integral`.
	wideIntegral = &TypeInfo{Kind: TkIntegral, HwBits: 128, HwSigned: true,
		WideLow: wideIntegralLow, WideHigh: wideIntegralHigh, Courier: true}
)

// IsIntegralCourier reports whether ti is an `Integral` parameter
// carried at 128 bits (wideIntegral).
func IsIntegralCourier(ti *TypeInfo) bool {
	return ti == wideIntegral
}

// integralParamStorage returns the type an `Integral` parameter named
// name of fd is carried in: typeIntegral (the signed 64-bit word) when
// fd's `require` clauses bound it within that word, else wideIntegral.
// It is called with the function's scope current, so named numbers in
// the bounds fold.
func (r *resolver) integralParamStorage(fd *parse.FunctionDecl, name string, bounded map[string]bool) *TypeInfo {
	var lo, hi *big.Int
	for _, req := range fd.Requires {
		r.integralBounds(req, name, bounded, &lo, &hi)
	}
	if lo != nil && hi != nil && lo.Cmp(minI64) >= 0 && hi.Cmp(maxI64) <= 0 {
		return typeIntegral
	}
	return wideIntegral
}

// integralResultStorage returns the type the n-th (1-based) of count
// `Integral` results of fd is carried in: the signed 64-bit word when
// fd's `ensure` clauses bound f'result (f'result(n)) within that word,
// else the 128-bit word, as for parameters (finding #660).
func (r *resolver) integralResultStorage(fd *parse.FunctionDecl, n, count int, bounded map[string]bool) *TypeInfo {
	var lo, hi *big.Int
	name := fmt.Sprintf("%s%s'%d'%d", resultMarker, fd.Name.Name, n, count)
	for _, ens := range fd.Ensures {
		r.integralBounds(ens, name, bounded, &lo, &hi)
	}
	if lo != nil && hi != nil && lo.Cmp(minI64) >= 0 && hi.Cmp(maxI64) <= 0 {
		return typeIntegral
	}
	return wideIntegral
}

// resultMarker prefixes the name integralBounds matches for a result:
// it cannot spell a parameter.
const resultMarker = "'result "

// integralBounds tightens lo / hi from the conjuncts of e that compare
// the parameter name with a bound within the signed 64-bit word or with
// a static integer.
func (r *resolver) integralBounds(e parse.Expr, name string, bounded map[string]bool, lo, hi **big.Int) {
	b, ok := e.(*parse.BinaryExpr)
	if !ok {
		return
	}
	if b.Op == scan.KW_AND {
		r.integralBounds(b.Left, name, bounded, lo, hi)
		r.integralBounds(b.Right, name, bounded, lo, hi)
		return
	}
	op := b.Op
	other := b.Right
	if !isParamIdent(b.Left, name) {
		if !isParamIdent(b.Right, name) {
			return
		}
		other = b.Left
		switch op { // mirror `k <= n` as `n >= k`
		case scan.LT:
			op = scan.GT
		case scan.GT:
			op = scan.LT
		case scan.LTEQ:
			op = scan.GTEQ
		case scan.GTEQ:
			op = scan.LTEQ
		}
	}
	v, static := r.resolveRangeBoundBig(other)
	if !static {
		if !r.boundWithinWord(other, bounded) {
			return
		}
		// A bound in the 64-bit word: its worst case.
		switch op {
		case scan.LT, scan.LTEQ:
			v = maxI64
		case scan.GT, scan.GTEQ:
			v = minI64
		default:
			v = maxI64
		}
	}
	switch op {
	case scan.LT:
		v = new(big.Int).Sub(v, big.NewInt(1))
		fallthrough
	case scan.LTEQ:
		if *hi == nil || v.Cmp(*hi) < 0 {
			*hi = v
		}
	case scan.GT:
		v = new(big.Int).Add(v, big.NewInt(1))
		fallthrough
	case scan.GTEQ:
		if *lo == nil || v.Cmp(*lo) > 0 {
			*lo = v
		}
	case scan.EQEQ:
		if !static {
			*lo, *hi = minI64, maxI64
			return
		}
		*lo, *hi = v, v
	}
}

// boundWithinWord reports whether e, a run-time bound in a `require`,
// is a value the signed 64-bit word holds: a call (an `Integral` result,
// a count or length, is that word), an attribute, or a parameter the
// clauses already bound within it. A conservative no is always safe.
func (r *resolver) boundWithinWord(e parse.Expr, bounded map[string]bool) bool {
	switch x := e.(type) {
	case *parse.CallExpr, *parse.AttrExpr:
		return true
	case *parse.IdentExpr:
		return bounded[x.Name.Name]
	}
	return false
}

func isParamIdent(e parse.Expr, name string) bool {
	if strings.HasPrefix(name, resultMarker) {
		return isResultAttr(e, strings.TrimPrefix(name, resultMarker))
	}
	id, ok := e.(*parse.IdentExpr)
	return ok && id.Name.Name == name
}

// isResultAttr reports whether e is `f'result` (a single result) or
// `f'result(n)`, for spec "f'n'count".
func isResultAttr(e parse.Expr, spec string) bool {
	parts := strings.Split(spec, "'")
	if len(parts) != 3 {
		return false
	}
	fn, n, count := parts[0], parts[1], parts[2]
	matches := func(x parse.Expr) bool {
		at, ok := x.(*parse.AttrExpr)
		if !ok || at.Attr.Name != "result" {
			return false
		}
		id, ok := at.X.(*parse.IdentExpr)
		return ok && id.Name.Name == fn
	}
	if call, ok := e.(*parse.CallExpr); ok {
		if !matches(call.Func) || len(call.Args) != 1 {
			return false
		}
		lit, ok := call.Args[0].Value.(*parse.IntLiteral)
		return ok && strings.ReplaceAll(lit.Text, "_", "") == n
	}
	return count == "1" && matches(e)
}
