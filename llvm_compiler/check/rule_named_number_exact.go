package check

import (
	"math"
	"math/big"
	"strconv"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// R-02-NAMEDNUM-4 (finding #418): no silent rounding. A static real
// built from at least one named number (`PI = 3.141_592`, `HALF = 0.5`)
// is committed to a `digits` or `delta` type at its use site and must be
// exactly representable there: `HALF` binds to any `digits` type or to
// `delta 0.1`, but `PI` binds neither to `digits 6` nor to `delta 0.01`.
// An inexact use is E_NAMED_NUMBER_INEXACT; the rounding is written with
// its mode (`round(PI, to = Coordinate, mode = HalfEven)`). Before this
// rule `p: Price = PI` reached the lowerer, which emitted
// `zext double … to i128` and `opt` rejected the IR.
//
// Real literals alone keep R-02-NAMEDNUM-5 (a literal rounds once to a
// float type); this rule fires only when a named number takes part.

// ruleNamedNumberExact checks `name: T = <init>` (and the other typed
// positions routed through ruleIntLitInTypedDecl).
func (c *checker) ruleNamedNumberExact(typExpr parse.TypeExpr, init parse.Expr) {
	if init == nil || typExpr == nil {
		return
	}
	declTI := c.lookupTypeExprName(typExpr)
	if declTI == nil || (declTI.Kind != TkDecimal && declTI.Kind != TkReal) {
		return
	}
	usesNamed := false
	v, ok := c.staticRat(init, &usesNamed, 0)
	if !ok || !usesNamed {
		return
	}
	exact := false
	switch declTI.Kind {
	case TkDecimal:
		scale := new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(declTI.DecScale)), nil))
		scaled := new(big.Rat).Mul(v, scale)
		exact = scaled.IsInt()
		if exact && c.cr.DeltaFold != nil {
			c.cr.DeltaFold[init] = scaled.Num().String()
			if c.cr.DeltaFoldType != nil {
				c.cr.DeltaFoldType[init] = declTI
			}
		}
	case TkReal:
		if c.realTypeDigits(typExpr) <= 6 {
			f, _ := v.Float32()
			exact = !math.IsInf(float64(f), 0) && new(big.Rat).SetFloat64(float64(f)).Cmp(v) == 0
		} else {
			f, _ := v.Float64()
			exact = !math.IsInf(f, 0) && new(big.Rat).SetFloat64(f).Cmp(v) == 0
		}
	}
	if exact {
		return
	}
	want := c.typeName(declTI)
	if want == "" {
		want = "the target type"
	}
	shown := v.FloatString(8)
	if f, _ := v.Float64(); f != 0 && math.Abs(f) < 1e-6 {
		// a constant of the SI (the Planck constant, 6.6e-34) is not 0.00000000
		shown = strconv.FormatFloat(f, 'e', -1, 64)
	}
	c.errorf(parse.NodeSpan(init), "E_NAMED_NUMBER_INEXACT",
		"named number value %s is not exactly representable in %s; write the rounding with its mode, e.g. round(<value>, to = %s, mode = HalfEven)",
		shown, want, want)
}

// staticRat folds a static numeric expression to an exact rational.
// Leaves are numeric literals and named numbers (typeless constants with
// a static initialiser); *usesNamed records whether any named number was
// read. With nil usesNamed, only literals are permitted and integers use
// their full literal precision. Returns ok=false for anything not static.
func (c *checker) staticRat(e parse.Expr, usesNamed *bool, depth int) (*big.Rat, bool) {
	if depth > 32 || e == nil {
		return nil, false
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		if usesNamed != nil {
			return new(big.Rat).SetInt64(parseIntLit(x.Text)), true
		}
		n, ok := parseBigIntLiteral(x.Text)
		if !ok {
			return nil, false
		}
		return new(big.Rat).SetInt(n), true
	case *parse.RealLiteral:
		r, ok := new(big.Rat).SetString(strings.ReplaceAll(x.Text, "_", ""))
		return r, ok
	case *parse.UnaryExpr:
		v, ok := c.staticRat(x.X, usesNamed, depth+1)
		if !ok {
			return nil, false
		}
		switch x.Op {
		case scan.MINUS:
			return new(big.Rat).Neg(v), true
		case scan.PLUS:
			return v, true
		}
	case *parse.BinaryExpr:
		a, ok := c.staticRat(x.Left, usesNamed, depth+1)
		if !ok {
			return nil, false
		}
		b, ok := c.staticRat(x.Right, usesNamed, depth+1)
		if !ok {
			return nil, false
		}
		switch x.Op {
		case scan.PLUS:
			return new(big.Rat).Add(a, b), true
		case scan.MINUS:
			return new(big.Rat).Sub(a, b), true
		case scan.STAR:
			return new(big.Rat).Mul(a, b), true
		case scan.SLASH:
			if b.Sign() == 0 {
				return nil, false
			}
			return new(big.Rat).Quo(a, b), true
		}
	case *parse.IdentExpr:
		if usesNamed == nil {
			return nil, false
		}
		sym := c.cr.Refs[x]
		if sym == nil || sym.Kind != SymConstant {
			return nil, false
		}
		cd, ok := sym.Decl.(*parse.ConstDecl)
		if !ok || cd.Typ != nil || cd.Init == nil {
			return nil, false
		}
		v, ok := c.staticRat(cd.Init, usesNamed, depth+1)
		if ok {
			*usesNamed = true
		}
		return v, ok
	}
	return nil, false
}

// realTypeDigits returns the declared `digits N` of a float type
// expression, following named subtypes; 15 when it cannot be recovered
// (binary64, the conservative wider check).
func (c *checker) realTypeDigits(t parse.TypeExpr) int64 {
	for i := 0; i < 16; i++ {
		nt, ok := t.(*parse.NamedType)
		if !ok || len(nt.Name) != 1 || c.scope == nil {
			return 15
		}
		sym := c.scope.Lookup(nt.Name[0].Name)
		if sym == nil {
			return 15
		}
		switch d := sym.Decl.(type) {
		case *parse.TypeDecl:
			switch b := d.Body.(type) {
			case *parse.ApproxType:
				if lit, ok := b.Digits.(*parse.IntLiteral); ok {
					return parseIntLit(lit.Text)
				}
				return 15
			case *parse.NamedType:
				t = b
				continue
			}
			return 15
		case *parse.SubtypeDecl:
			t = d.Parent
			continue
		}
		return 15
	}
	return 15
}
