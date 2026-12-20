package check

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// ruleIfChain enforces R-10-CASE-3 and R-10-IF-4/-5 (finding #437) on an
// `if` with one or more `elsif` arms (a plain `if` is a guard and needs
// neither, R-10-IF-3).
//
//   - When every condition compares one and the same subject (a local,
//     parameter or field path) with compile-time constants — by an
//     ordering or equality operator or by range membership, combined
//     with `and` / `or` / `xor` / `not` — and the subject is discrete
//     (integer range, enumeration, Byte, Boolean) or a union, the chain
//     is a `case` written longhand: E_USE_CASE, whether or not it has an
//     `else` (R-10-CASE-3; decision 3.3: integer threshold chains too).
//   - A chain without `else` must be proven to cover every value of its
//     subject (R-10-IF-4). The proof (R-10-IF-5) is decided only for a
//     real (`digits` / `delta`) subject with a declared range; any other
//     chain without `else` — mixed variables, calls, non-numeric
//     subjects — is E_IF_NOT_TOTAL.
//
// Coverage is exact: each condition is a Boolean formula over
// comparisons of the subject with finitely many constants, so its value
// is constant on each constant point and on each open gap between
// neighbouring points. Evaluating the chain at every point, every gap
// midpoint and the two domain ends inside the declared range decides
// whether some condition holds for every value. Real constants and
// bounds are read as the float64 the program stores.
func (c *checker) ruleIfChain(st *parse.IfStmt) {
	// The compiler-private runtime package is exempt, as for the other
	// form rules (R-11-NODEFAULT-1, R-12-MULTIFILE-12).
	if len(st.Elsifs) == 0 || c.inRuntimeUnit() {
		return
	}
	conds := make([]parse.Expr, 0, 1+len(st.Elsifs))
	conds = append(conds, st.Cond)
	for _, e := range st.Elsifs {
		conds = append(conds, e.Cond)
	}
	subject, forms := c.chainForms(conds)
	if subject != nil {
		ti := c.cr.TypeOf[subject]
		if ti != nil && isCaseSubjectKind(ti.Kind) {
			c.errorf(st.Span, "E_USE_CASE",
				"every condition of this if/elsif chain tests %s against constants; write a case, which is checked for exhaustiveness (R-10-CASE-3)",
				exprText(subject))
			return
		}
		if st.Else != nil {
			return
		}
		if ti != nil && (ti.Kind == TkReal || ti.Kind == TkDecimal) && ti.HasRealBounds {
			if gap, ok := chainCoverageGap(forms, ti); ok {
				if gap == "" {
					return
				}
				c.errorf(st.Span, "E_IF_NOT_TOTAL",
					"this if/elsif chain has no else and its conditions leave %s uncovered (%s); add an else or cover the range (R-10-IF-4)",
					exprText(subject), gap)
				return
			}
		}
	}
	if st.Else != nil {
		return
	}
	c.errorf(st.Span, "E_IF_NOT_TOTAL",
		"an if/elsif chain needs an else unless its conditions compare one variable with constants and cover its range (R-10-IF-4)")
}

func isCaseSubjectKind(k TypeKind) bool {
	switch k {
	case TkRange, TkEnum, TkByte, TkBoolean, TkIntegral, TkCountable, TkUnion:
		return true
	}
	return false
}

// chainForm is a condition read as a formula over one subject.
type chainForm struct {
	op    string // "atom", "and", "or", "xor", "not"
	cmp   scan.TokenKind
	value *big.Rat // numeric constant (nil for a non-numeric one)
	lo    *big.Rat // range membership bounds (cmp == KW_IN)
	hi    *big.Rat
	kids  []*chainForm
}

// chainForms reads every condition as a formula over one shared subject;
// it returns the subject (nil when the conditions don't qualify).
func (c *checker) chainForms(conds []parse.Expr) (parse.Expr, []*chainForm) {
	var subject parse.Expr
	key := ""
	forms := make([]*chainForm, 0, len(conds))
	for _, e := range conds {
		f, ok := c.condForm(e, &subject, &key)
		if !ok {
			return nil, nil
		}
		forms = append(forms, f)
	}
	return subject, forms
}

func (c *checker) condForm(e parse.Expr, subject *parse.Expr, key *string) (*chainForm, bool) {
	switch x := e.(type) {
	case *parse.UnaryExpr:
		if x.Op != scan.KW_NOT {
			return nil, false
		}
		k, ok := c.condForm(x.X, subject, key)
		if !ok {
			return nil, false
		}
		return &chainForm{op: "not", kids: []*chainForm{k}}, true
	case *parse.BinaryExpr:
		switch x.Op {
		case scan.KW_AND, scan.KW_OR, scan.KW_XOR:
			l, ok := c.condForm(x.Left, subject, key)
			if !ok {
				return nil, false
			}
			r, ok := c.condForm(x.Right, subject, key)
			if !ok {
				return nil, false
			}
			op := map[scan.TokenKind]string{scan.KW_AND: "and", scan.KW_OR: "or", scan.KW_XOR: "xor"}[x.Op]
			return &chainForm{op: op, kids: []*chainForm{l, r}}, true
		case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
			subj, other, op := x.Left, x.Right, x.Op
			if c.subjectKey(subj) == "" {
				subj, other, op = x.Right, x.Left, flipCompare(x.Op)
			}
			k := c.subjectKey(subj)
			if k == "" || !c.isChainConstant(other) {
				return nil, false
			}
			if !c.sameSubject(subj, k, subject, key) {
				return nil, false
			}
			return &chainForm{op: "atom", cmp: op, value: c.chainRat(other)}, true
		case scan.KW_IN:
			k := c.subjectKey(x.Left)
			rng, ok := x.Right.(*parse.RangeExpr)
			if k == "" || !ok || rng.Low == nil || rng.High == nil ||
				!c.isChainConstant(rng.Low) || !c.isChainConstant(rng.High) {
				return nil, false
			}
			if !c.sameSubject(x.Left, k, subject, key) {
				return nil, false
			}
			return &chainForm{op: "atom", cmp: scan.KW_IN, lo: c.chainRat(rng.Low), hi: c.chainRat(rng.High)}, true
		}
	}
	return nil, false
}

func (c *checker) sameSubject(e parse.Expr, k string, subject *parse.Expr, key *string) bool {
	if *subject == nil {
		*subject, *key = e, k
		return true
	}
	return *key == k
}

// subjectKey identifies a variable or field path (`t`, `p.position.x`)
// rooted at a local, parameter or field; "" for anything else.
func (c *checker) subjectKey(e parse.Expr) string {
	switch x := e.(type) {
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym == nil {
			return ""
		}
		switch sym.Kind {
		case SymVariable, SymParameter, SymField:
			return fmt.Sprintf("%p", sym)
		}
	case *parse.MemberExpr:
		if root := c.subjectKey(x.Object); root != "" {
			return root + "." + x.Member.Name
		}
	}
	return ""
}

// isChainConstant reports whether e is a compile-time constant a `case`
// choice could name: a literal, a named constant, an enumeration
// literal, or `T'first` / `T'last`.
func (c *checker) isChainConstant(e parse.Expr) bool {
	if a, ok := e.(*parse.AttrExpr); ok {
		if id, ok := a.X.(*parse.IdentExpr); ok {
			if sym := c.cr.Refs[id]; sym != nil && sym.Kind == SymType &&
				(a.Attr.Name == "first" || a.Attr.Name == "last") {
				return true
			}
		}
		return false
	}
	_, ok := c.constKey(e)
	return ok
}

// chainRat is e's numeric value as the stored float64 would read it, or
// nil when e is not numeric (an enumeration literal, a string).
func (c *checker) chainRat(e parse.Expr) *big.Rat {
	used := false
	v, ok := c.staticRat(e, &used, 0)
	if !ok {
		return nil
	}
	return storedRat(v)
}

func storedRat(v *big.Rat) *big.Rat {
	f, _ := v.Float64()
	r := new(big.Rat)
	if r.SetFloat64(f) == nil {
		return v
	}
	return r
}

func flipCompare(op scan.TokenKind) scan.TokenKind {
	switch op {
	case scan.LT:
		return scan.GT
	case scan.GT:
		return scan.LT
	case scan.LTEQ:
		return scan.GTEQ
	case scan.GTEQ:
		return scan.LTEQ
	}
	return op
}

// chainCoverageGap decides R-10-IF-5 over ti's declared real range: ""
// when the conditions cover it, else a description of an uncovered
// value. ok = false when a constant isn't numeric.
func chainCoverageGap(forms []*chainForm, ti *TypeInfo) (string, bool) {
	lo := new(big.Rat).SetFloat64(ti.RealLow)
	hi := new(big.Rat).SetFloat64(ti.RealHigh)
	if ti.ExactLow != nil && ti.ExactHigh != nil {
		lo, hi = new(big.Rat).Set(ti.ExactLow), new(big.Rat).Set(ti.ExactHigh)
	}
	if lo == nil || hi == nil {
		return "", false
	}
	points := []*big.Rat{lo, hi}
	var collect func(f *chainForm) bool
	collect = func(f *chainForm) bool {
		if f.op != "atom" {
			for _, k := range f.kids {
				if !collect(k) {
					return false
				}
			}
			return true
		}
		if f.cmp == scan.KW_IN {
			if f.lo == nil || f.hi == nil {
				return false
			}
			points = append(points, f.lo, f.hi)
			return true
		}
		if f.value == nil {
			return false
		}
		points = append(points, f.value)
		return true
	}
	for _, f := range forms {
		if !collect(f) {
			return "", false
		}
	}
	var in []*big.Rat
	for _, p := range points {
		if p.Cmp(lo) >= 0 && p.Cmp(hi) <= 0 {
			in = append(in, p)
		}
	}
	sort.Slice(in, func(i, j int) bool { return in[i].Cmp(in[j]) < 0 })
	uniq := in[:0]
	for _, p := range in {
		if len(uniq) == 0 || uniq[len(uniq)-1].Cmp(p) != 0 {
			uniq = append(uniq, p)
		}
	}
	covered := func(x *big.Rat) bool {
		for _, f := range forms {
			if evalChainForm(f, x) {
				return true
			}
		}
		return false
	}
	for i, p := range uniq {
		if !covered(p) {
			return "the value " + ratText(p), true
		}
		if i+1 < len(uniq) {
			mid := new(big.Rat).Add(p, uniq[i+1])
			mid.Quo(mid, big.NewRat(2, 1))
			if !covered(mid) {
				return "values between " + ratText(p) + " and " + ratText(uniq[i+1]), true
			}
		}
	}
	return "", true
}

func evalChainForm(f *chainForm, x *big.Rat) bool {
	switch f.op {
	case "not":
		return !evalChainForm(f.kids[0], x)
	case "and":
		return evalChainForm(f.kids[0], x) && evalChainForm(f.kids[1], x)
	case "or":
		return evalChainForm(f.kids[0], x) || evalChainForm(f.kids[1], x)
	case "xor":
		return evalChainForm(f.kids[0], x) != evalChainForm(f.kids[1], x)
	}
	if f.cmp == scan.KW_IN {
		return x.Cmp(f.lo) >= 0 && x.Cmp(f.hi) <= 0
	}
	d := x.Cmp(f.value)
	switch f.cmp {
	case scan.EQEQ:
		return d == 0
	case scan.SLASHEQ:
		return d != 0
	case scan.LT:
		return d < 0
	case scan.GT:
		return d > 0
	case scan.LTEQ:
		return d <= 0
	case scan.GTEQ:
		return d >= 0
	}
	return false
}

func ratText(r *big.Rat) string {
	f, _ := r.Float64()
	s := fmt.Sprintf("%g", f)
	if !strings.ContainsAny(s, ".e") {
		s += ".0"
	}
	return s
}

// exprText renders a subject path for a diagnostic.
func exprText(e parse.Expr) string {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return x.Name.Name
	case *parse.MemberExpr:
		return exprText(x.Object) + "." + x.Member.Name
	}
	return "the subject"
}
