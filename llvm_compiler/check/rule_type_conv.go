package check

import (
	"math/big"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// Finding #431: the stage-2 type and conversion rules of §2 and §6.4
// that the checker did not enforce.
//
//   - R-02-CONV-7 / R-02-FLOAT-CONV-2: a conversion `T(x)` never rounds.
//     Delta narrowing, delta or float to integer, float narrowing and an
//     integer-to-float conversion beyond the float's exact range are
//     E_CONVERSION_INEXACT; the rounding is written with `round`.
//   - R-02-FLOAT-DELTA-CONV-2: there is no direct delta <-> digits
//     conversion (E_CONVERSION); the crossing goes through a named
//     integer type.
//   - R-02-COUNT-15: `Integral` is never a range base (E_TYPE).
//   - R-02-ATTR-13: `'bits` only on integer range, word and Hardware
//     types (E_ATTR).
//   - R-02-CODE-4: enumerations have no arithmetic (E_TYPE).
//   - R-06-STD-3: a contract is not a declaration type (E_TYPE).
//   - R-02-NAMEDNUM-3: an integer named number is an integer; used where
//     a real is expected it is E_INT_LITERAL_IN_REAL_CONTEXT.

// conversionTarget returns the type a type-name call `T(x)` converts to,
// or nil when the call is not a one-argument conversion.
func (c *checker) conversionTarget(call *parse.CallExpr) *TypeInfo {
	if call == nil || len(call.Args) != 1 || call.Args[0].Name.Name != "" {
		return nil
	}
	var sym *Symbol
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[f]
	case *parse.MemberExpr:
		if obj, ok := f.Object.(*parse.IdentExpr); ok {
			if ps := c.cr.Refs[obj]; ps != nil && ps.Kind == SymPackage && ps.Members != nil {
				if syms := ps.Members.Symbols[f.Member.Name]; len(syms) > 0 {
					sym = syms[0]
				}
			}
		}
	}
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		return nil
	}
	return sym.Type
}

// isIntegerTarget reports whether ti is an integer type a conversion can
// name: a range type, Byte, Integral or a Hardware integer.
func isIntegerTarget(ti *TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case TkRange, TkByte, TkIntegral, TkCountable:
		return true
	}
	return false
}

// ruleConversionExact enforces R-02-CONV-7, R-02-FLOAT-CONV-2 and
// R-02-FLOAT-DELTA-CONV-2 on a type-name conversion call.
func (c *checker) ruleConversionExact(call *parse.CallExpr) {
	target := c.conversionTarget(call)
	if target == nil {
		return
	}
	arg := call.Args[0].Value
	c.checkStaticRange(arg, target, "conversion") // #785, R-00-VERIFY-4 item 1
	src := c.cr.TypeOf[arg]
	if src == nil {
		return
	}
	name := c.typeName(target)
	if name == "" {
		name = "the target type"
	}
	c.conversionInexact(call.Span, name, target, arg, src)
}

// conversionInexact reports, at span, a conversion name(arg) from src to
// target that could round or that crosses delta <-> digits, and returns
// whether it reported one. T(x) and T'try(x) (R-02-ATTR-12) share it.
func (c *checker) conversionInexact(span parse.Span, name string, target *TypeInfo, arg parse.Expr, src *TypeInfo) bool {
	reported := false
	inexact := func(what string) {
		reported = true
		c.errorf(span, "E_CONVERSION_INEXACT",
			"conversion %s(x) could lose precision (%s); a conversion never rounds: write round(x, to = %s, mode = m) or round(x, m) with a named mode (R-02-CONV-7)",
			name, what, name)
	}
	switch {
	case target.Kind == TkDecimal && IsApproximate(src),
		IsApproximate(target) && src.Kind == TkDecimal:
		reported = true
		c.errorf(span, "E_CONVERSION",
			"no direct conversion between a delta and a digits type: go through a named integer type that states the unit (round(price * 100, TowardZero), then %s(cents)) (R-02-FLOAT-DELTA-CONV-2)",
			name)
	case target.Kind == TkDecimal && src.Kind == TkDecimal:
		if src.DecScale > target.DecScale {
			inexact("delta narrowing")
		}
	case isIntegerTarget(target) && (src.Kind == TkDecimal || IsApproximate(src)):
		inexact("real to integer")
	case IsApproximate(target) && IsApproximate(src):
		if target.FloatDigits > 0 && target.FloatDigits <= 6 && src.FloatDigits > 6 {
			inexact("float narrowing")
		}
	case IsApproximate(target) && isIntegerTarget(src):
		c.checkIntToFloatExact(arg, src, target, inexact)
	}
	return reported
}

// checkIntToFloatExact applies R-02-FLOAT-CONV-2: an integer-to-float
// conversion is exact only when every value of the source's declared
// range is representable in the float format (2^24 for binary32, 2^53
// for binary64). A static argument is judged by its value. A source with
// no declared bounds (an `Integral` parameter or producer) has Integral's
// unbounded range, so its conversion is inexact.
func (c *checker) checkIntToFloatExact(arg parse.Expr, src, target *TypeInfo, inexact func(string)) {
	bits := uint(53)
	if target.FloatDigits > 0 && target.FloatDigits <= 6 {
		bits = 24
	}
	limit := new(big.Int).Lsh(big.NewInt(1), bits)
	usesNamed := false
	if v, ok := c.staticRat(arg, &usesNamed, 0); ok && v.IsInt() {
		if !exactInFloat(v.Num(), bits) {
			inexact("the value is not representable in the float format")
		}
		return
	}
	var lo, hi *big.Int
	switch {
	case src.Kind == TkByte:
		lo, hi = big.NewInt(0), big.NewInt(255)
	case src.Kind == TkRange && src.Named:
		lo, hi = big.NewInt(src.Low), big.NewInt(src.High)
	case IsWide(src):
		lo, hi = WideBounds(src)
	case src.HwBits == 64:
		inexact("the source range exceeds the float's exact integer range")
		return
	case (src.Kind == TkIntegral || src.Kind == TkCountable) && src.HwBits == 0:
		// An integer with no declared bounds (an `Integral` parameter or
		// result): its declared range is Integral's own, past 2^24 / 2^53,
		// so the conversion may round (R-02-FLOAT-CONV-2). A `require`
		// bound does not narrow the declared range.
		inexact("the source is an integer with no declared range, which exceeds the float's exact integer range; declare a bounded range type")
		return
	default:
		return
	}
	if new(big.Int).Abs(lo).Cmp(limit) > 0 || new(big.Int).Abs(hi).Cmp(limit) > 0 {
		inexact("the source range exceeds the float's exact integer range")
	}
}

// exactInFloat reports whether the integer n is exactly representable
// with a significand of the given bits (exponent range is ample for the
// integer magnitudes an i128 can hold).
func exactInFloat(n *big.Int, bits uint) bool {
	a := new(big.Int).Abs(n)
	if a.Sign() == 0 {
		return true
	}
	for a.Bit(0) == 0 {
		a.Rsh(a, 1)
	}
	return uint(a.BitLen()) <= bits
}

// ruleIntegralRangeBase enforces R-02-COUNT-15: `type X is Integral 1..10`
// is rejected; every integer range type derives from Integral implicitly.
func (c *checker) ruleIntegralRangeBase(d *parse.SubtypeDecl) {
	if d == nil {
		return
	}
	for _, n := range []string{"Integral", "UniversalInteger"} {
		if isNamedType(d.Parent, n) {
			c.errorf(parse.NodeSpan(d.Parent), "E_TYPE",
				"%s is never a range base: write `type %s is lo..hi`, which derives from Integral implicitly (R-02-COUNT-15)",
				n, d.Name.Name)
			return
		}
	}
}

// ruleBitsAttr enforces R-02-ATTR-13: `'bits` is defined on integer
// range types, word types and Hardware types only.
func (c *checker) ruleBitsAttr(e *parse.AttrExpr) {
	if e == nil || e.Attr.Name != "bits" {
		return
	}
	var sym *Symbol
	switch x := e.X.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[x]
		if sym == nil && x.Name.Name == "Integral" {
			c.errorf(e.Span, "E_ATTR", "'bits is not defined on Integral, which has no bounds (R-02-ATTR-13)")
			return
		}
	case *parse.MemberExpr:
		return // `Bits.Word64'bits`, `Hardware.Uint32'bits`
	}
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		return
	}
	ti := sym.Type
	bad := ""
	switch ti.Kind {
	case TkEnum:
		bad = "an enumeration"
	case TkBoolean:
		bad = "Boolean"
	case TkDecimal:
		bad = "a delta type"
	case TkReal:
		if ti.HardwareName == "" && (ti.FloatDigits > 0 || ti.HasRealBounds) {
			bad = "a digits type"
		}
	case TkIntegral:
		if ti == typeIntegral {
			bad = "Integral"
		}
	case TkGroup, TkClass, TkUnion, TkSequence, TkSet, TkCollection:
		bad = "a composite type"
	}
	if bad == "" {
		return
	}
	c.errorf(e.Span, "E_ATTR",
		"'bits is defined on integer range, word and Hardware types only, not on %s (R-02-ATTR-13)", bad)
}

// ruleEnumArithmetic enforces R-02-CODE-4: enumerations have no
// arithmetic. The next member is Discrete.succ(v).
func (c *checker) ruleEnumArithmetic(bin *parse.BinaryExpr) {
	if bin == nil {
		return
	}
	switch bin.Op {
	case scan.PLUS, scan.MINUS, scan.STAR, scan.SLASH, scan.STARSTAR:
	default:
		return
	}
	for _, side := range []parse.Expr{bin.Left, bin.Right} {
		if t := c.cr.TypeOf[side]; t != nil && t.Kind == TkBoolean {
			c.errorf(bin.Span, "E_TYPE",
				"Boolean has no arithmetic: TRUE and FALSE are no numbers (R-02-BOOL-1, R-02-ARITH-1)")
			return
		}
		if t := c.cr.TypeOf[side]; t != nil && (t.Kind == TkEnum || t.Kind == TkChar) {
			c.errorf(bin.Span, "E_TYPE",
				"enumerations have no arithmetic: the next member is Discrete.succ(v), a numeric offset T'code(Discrete.code(v) + n) on a code enumeration (R-02-CODE-4)")
			return
		}
	}
}

// contractNames are the built-in contracts, which are never types.
var contractNames = map[string]bool{
	"Numeric": true, "Approximate": true, "Exact": true, "Discrete": true,
	"Equatable": true, "Comparable": true, "Formattable": true,
	"Releasable": true,
}

// ruleContractAsType enforces R-06-STD-3: a contract constrains a type
// placeholder (`x: T: Approximate`) and is not itself a type; `x:
// Approximate` and `x: Comparable` as declarations are rejected. Type
// arguments of a collection or optional are checked too.
func (c *checker) ruleContractAsType(typ parse.TypeExpr, who string) {
	// `function f(T: Comparable, xs: List(T))`: a parameter spelled as a
	// Type_id is a type placeholder constrained by the contract.
	if n := strings.TrimPrefix(who, "parameter "); n != who && n != "" && n[0] >= 'A' && n[0] <= 'Z' {
		return
	}
	switch t := typ.(type) {
	case *parse.NamedType:
		if len(t.Name) != 1 {
			return
		}
		n := t.Name[0].Name
		isContract := false
		if sym := c.scope.Lookup(n); sym != nil {
			if sym.Kind == SymType || sym.Kind == SymContract {
				if _, ok := sym.Decl.(*parse.ContractDecl); ok {
					isContract = true
				} else if sym.Decl == nil && contractNames[n] {
					isContract = true
				}
			}
		} else if contractNames[n] {
			isContract = true
		}
		if isContract {
			c.errorf(parse.NodeSpan(typ), "E_TYPE",
				"%s: %s is a contract, not a type; contracts constrain type placeholders only (`x: T: %s`) (R-06-STD-3)",
				who, n, n)
		}
	case *parse.RefType:
		c.ruleContractAsType(t.Elem, who)
	case *parse.ParamType:
		if nt, ok := t.Base.(*parse.NamedType); ok && len(nt.Name) == 1 {
			switch nt.Name[0].Name {
			case "List", "Set", "Map":
				for _, a := range t.Args {
					c.ruleContractAsType(a, who)
				}
			}
		}
	}
}

// isIntNamedNumber reports whether e is a static integer expression that
// reads at least one integer named number (`LIMIT`, `KB * KB`, `-MAX`).
func (c *checker) isIntNamedNumber(e parse.Expr) bool {
	usesNamed := false
	if !c.staticIntOnly(e, &usesNamed, 0) {
		return false
	}
	return usesNamed
}

// staticIntOnly reports whether e is static and built only from integer
// literals and integer named numbers.
func (c *checker) staticIntOnly(e parse.Expr, usesNamed *bool, depth int) bool {
	if depth > 32 || e == nil {
		return false
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		return true
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS || x.Op == scan.PLUS {
			return c.staticIntOnly(x.X, usesNamed, depth+1)
		}
	case *parse.BinaryExpr:
		switch x.Op {
		case scan.PLUS, scan.MINUS, scan.STAR, scan.STARSTAR:
			return c.staticIntOnly(x.Left, usesNamed, depth+1) &&
				c.staticIntOnly(x.Right, usesNamed, depth+1)
		}
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym == nil || sym.Kind != SymConstant {
			return false
		}
		cd, ok := sym.Decl.(*parse.ConstDecl)
		if !ok || cd.Typ != nil || cd.Init == nil {
			return false
		}
		if c.staticIntOnly(cd.Init, usesNamed, depth+1) {
			*usesNamed = true
			return true
		}
	}
	return false
}

// emitIntNamedNumberInRealContext reports R-02-NAMEDNUM-3.
func (c *checker) emitIntNamedNumberInRealContext(e parse.Expr, declTI *TypeInfo, ctx string) {
	want := "a real type"
	if declTI != nil {
		if n := c.typeName(declTI); n != "" {
			want = n
		}
	}
	c.errorf(parse.NodeSpan(e), "E_INT_LITERAL_IN_REAL_CONTEXT",
		"integer named number in %s position, where %s is expected: an integer named number is an integer; declare the constant with a real literal (e.g. LIMIT = 2_000.0) or convert explicitly (R-02-NAMEDNUM-3)",
		ctx, want)
}
