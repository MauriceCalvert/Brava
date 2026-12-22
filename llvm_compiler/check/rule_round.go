package check

import (
	"fmt"
	"math"
	"math/big"

	"bravac/parse"
)

// ruleRoundStep (finding #468, §17.4): `round(x, step = s, mode = m)`
// rounds a delta value to a multiple of s ("Delta to a multiple of
// step"); on any other value it is E_TYPE — a float rounds to an integer
// with round(x, mode) or to a coarser real with round(x, to = T, ...).
func (c *checker) ruleRoundStep(x *parse.CallExpr) {
	c.ruleGenericCallArgs(x) // R-02-CONV-7 (#3496): each argument enters the type its callee requires
	if len(x.Args) != 3 || !c.isMathRound(x) {
		return
	}
	if roundToArg(x) != nil {
		return // round(x, to = T, mode = m): roundToTarget
	}
	val := x.Args[0].Value
	for _, a := range x.Args {
		if a.Name.Name == "x" {
			val = a.Value
		}
	}
	if t := c.cr.TypeOf[val]; t != nil && t.Kind != TkBad && t.Kind != TkDecimal {
		c.errorf(parse.NodeSpan(x), "E_TYPE",
			"round(x, step = s, mode = m) rounds a delta value to a multiple of s, and this value is not a delta value; use round(x, mode) for an integer result")
	}
}

// isMathRound reports a call of Math's round, bare or qualified.
func (c *checker) isMathRound(x *parse.CallExpr) bool {
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		if fn.Name.Name != "round" {
			return false
		}
		sym := c.cr.Refs[fn]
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
		obj, ok := fn.Object.(*parse.IdentExpr)
		if !ok || fn.Member.Name != "round" {
			return false
		}
		sym := c.cr.Refs[obj]
		return sym != nil && sym.Kind == SymPackage && obj.Name.Name == "Math"
	}
	return false
}

// roundToArg returns the `to = T` argument of a round call, or nil.
func roundToArg(x *parse.CallExpr) parse.Expr {
	for _, a := range x.Args {
		if a.Name.Name == "to" {
			return a.Value
		}
	}
	return nil
}

// roundToTarget types `round(x, to = T, mode = m)` (R-02-CONV-8, finding
// #431): the rounding to the precision of the real type T, the remedy
// for every inexact conversion (R-02-CONV-7). The result has type T. T
// must be a delta or digits type, and the crossing between a delta and
// a digits value goes through a named integer (R-02-FLOAT-DELTA-CONV-2).
// Returns nil when x is not this form.
func (c *checker) roundToTarget(x *parse.CallExpr) *TypeInfo {
	toE := roundToArg(x)
	if toE == nil || !c.isMathRound(x) {
		return nil
	}
	var sym *Symbol
	switch te := toE.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[te]
	case *parse.MemberExpr:
		// A package-qualified type: `to = Hardware.Float32`, `to = P.T`.
		if obj, ok := te.Object.(*parse.IdentExpr); ok {
			if pkg := c.cr.Refs[obj]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
				if ms := pkg.Members.Symbols[te.Member.Name]; len(ms) > 0 {
					sym = ms[0]
				}
			}
		}
	}
	if sym == nil || (sym.Kind != SymType && sym.Kind != SymTypeParam) || sym.Type == nil {
		c.errorf(parse.NodeSpan(toE), "E_TYPE",
			"round(x, to = T, mode = m): `to` names the destination type")
		return BadType
	}
	t := sym.Type
	if t.Kind == TkTypeParam {
		return c.roundToTypeParam(x, toE, t) // #3101
	}
	if t.Kind != TkDecimal && !IsApproximate(t) {
		c.errorf(parse.NodeSpan(x), "E_TYPE",
			"round(x, to = T, mode = m) rounds to the precision of a real (delta or digits) type, and %s is not one; use round(x, mode) for an integer result",
			c.typeName(t))
		return t
	}
	if len(x.Args) != 3 {
		c.errorf(parse.NodeSpan(x), "E_TYPE",
			"round(x, to = T, mode = m) takes the value, the destination type and a named mode")
		return t
	}
	var val parse.Expr
	for i, a := range x.Args {
		if a.Name.Name == "x" || (a.Name.Name == "" && i == 0) {
			val = a.Value
		}
	}
	if src := c.cr.TypeOf[val]; src != nil {
		if (src.Kind == TkDecimal && IsApproximate(t)) || (IsApproximate(src) && t.Kind == TkDecimal) {
			c.errorf(parse.NodeSpan(x), "E_CONVERSION",
				"no direct crossing between a delta and a digits value: round to a named integer type first (R-02-FLOAT-DELTA-CONV-2)")
		}
	}
	c.recordRoundFold(x, val, t)
	return t
}

// roundFoldMode is the ordinal (cteRoundingModes) of the mode of a round
// call, -1 for a mode that is not a named constant of Math.Rounding.
func (c *checker) roundFoldMode(x *parse.CallExpr) int {
	for i, a := range x.Args {
		if a.Name.Name == "mode" || (a.Name.Name == "" && i == len(x.Args)-1) {
			return cteRoundMode(&cteEnv{cr: c.cr}, a.Value)
		}
	}
	return -1
}

// recordRoundFold folds `round(S, to = T, mode = m)` for a digits type T and
// a static S (literals and named numbers under + - * /): S is an exact
// rational (R-02-NAMEDNUM-1), rounded once, in mode m, to the type's float
// (R-02-NAMEDNUM-4). The operand's own lowering would round every step in
// binary64 (finding #2925).
func (c *checker) recordRoundFold(x *parse.CallExpr, val parse.Expr, t *TypeInfo) {
	if val == nil || t == nil || t.Kind != TkReal || !IsApproximate(t) || t.HardwareName != "" {
		return
	}
	mode := c.roundFoldMode(x)
	if mode < 0 {
		return
	}
	used := false
	r, ok := c.staticRat(val, &used, 0)
	if !ok {
		return
	}
	f, ok := RoundRatToFloat(r, IsSingle(t), mode)
	if !ok {
		return
	}
	if c.cr.RoundFolds == nil {
		c.cr.RoundFolds = make(map[*parse.CallExpr]float64)
	}
	c.cr.RoundFolds[x] = f
}

// RoundRatToFloat is the binary64 (binary32 when single) value of the exact
// rational r rounded once in the Math.Rounding mode of the given ordinal
// (HalfEven, HalfUp, HalfDown, Floor, Ceiling, TowardZero, AwayFromZero).
// ok is false when the result is not finite.
func RoundRatToFloat(r *big.Rat, single bool, mode int) (float64, bool) {
	var near float64
	if single {
		f32, _ := r.Float32()
		near = float64(f32)
	} else {
		near, _ = r.Float64()
	}
	if math.IsInf(near, 0) || math.IsNaN(near) {
		return 0, false
	}
	next := func(f float64, up bool) float64 {
		dir := math.Inf(-1)
		if up {
			dir = math.Inf(1)
		}
		if single {
			return float64(math.Nextafter32(float32(f), float32(dir)))
		}
		return math.Nextafter(f, dir)
	}
	nr := new(big.Rat).SetFloat64(near)
	if nr == nil {
		return 0, false
	}
	cmp := nr.Cmp(r)
	if cmp == 0 {
		if near == 0 {
			near = 0
		}
		return near, true
	}
	lo, hi := near, near
	if cmp < 0 {
		hi = next(near, true)
	} else {
		lo = next(near, false)
	}
	if math.IsInf(lo, 0) || math.IsInf(hi, 0) {
		return 0, false
	}
	pos := r.Sign() > 0
	var out float64
	switch mode {
	case 3: // Floor
		out = lo
	case 4: // Ceiling
		out = hi
	case 5: // TowardZero
		out = hi
		if pos {
			out = lo
		}
	case 6: // AwayFromZero
		out = lo
		if pos {
			out = hi
		}
	default: // the three half modes: the nearer, a tie by the mode
		out = near
		lr, hr := new(big.Rat).SetFloat64(lo), new(big.Rat).SetFloat64(hi)
		mid := new(big.Rat).Add(lr, hr)
		mid.Quo(mid, big.NewRat(2, 1))
		if mid.Cmp(r) == 0 {
			switch mode {
			case 1: // HalfUp: ties away from zero
				out = lo
				if pos {
					out = hi
				}
			case 2: // HalfDown: ties toward zero
				out = hi
				if pos {
					out = lo
				}
			}
		}
	}
	if out == 0 {
		out = 0
	}
	return out, true
}

// roundToTypeParam types `round(x, to = U, mode = m)` with U a type
// parameter of the enclosing function (finding #3101, #3496): the rounding
// the body writes where it stores a real value in U. U's contract must be
// Approximate or Exact so the target is a digits or a delta type in every
// instance; the call is lowered per instance, like `U'first`.
func (c *checker) roundToTypeParam(x *parse.CallExpr, toE parse.Expr, t *TypeInfo) *TypeInfo {
	contract := c.typeParamContract(t.ParamName)
	if contract != "Approximate" && contract != "Exact" {
		c.errorf(parse.NodeSpan(toE), "E_TYPE",
			"round(x, to = %s, mode = m) rounds to a digits or a delta type: declare %s with the contract Approximate or Exact",
			t.ParamName, t.ParamName)
		return BadType
	}
	if len(x.Args) != 3 {
		c.errorf(parse.NodeSpan(x), "E_TYPE",
			"round(x, to = T, mode = m) takes the value, the destination type and a named mode")
		return t
	}
	for i, a := range x.Args {
		if a.Name.Name != "x" && !(a.Name.Name == "" && i == 0) {
			continue
		}
		src := c.cr.TypeOf[a.Value]
		if src != nil && ((src.Kind == TkDecimal && contract == "Approximate") || (IsApproximate(src) && contract == "Exact")) {
			c.errorf(parse.NodeSpan(x), "E_CONVERSION",
				"no direct crossing between a delta and a digits value: round to a named integer type first (R-02-FLOAT-DELTA-CONV-2)")
		}
	}
	return t
}

// typeParamContract is the contract the current function declares for the
// type parameter name ("" when none).
func (c *checker) typeParamContract(name string) string {
	if c.currentFn == nil {
		return ""
	}
	for _, p := range c.currentFn.Params {
		if p.TypeParam != nil && p.TypeParam.Name.Name == name {
			return builtinContract(c.scope, constraintName(p.TypeParam.Constraint))
		}
	}
	return builtinContract(c.scope, placeholderContracts(c.currentFn)[name])
}

// builtinContract is the name of the universe contract that name denotes
// from scope, resolved through the symbol: a contract a package declares under
// the same name (its own `Approximate`) is not the built-in one and is returned
// with its package, so no decision on the built-in applies to it.
func builtinContract(scope *Scope, name string) string {
	if name == "" || scope == nil {
		return name
	}
	sym := scope.Lookup(name)
	if sym == nil || sym.Scope == nil || sym.Scope.Kind == ScopeUniverse {
		return name
	}
	return fmt.Sprintf("%s#%p", name, sym)
}

// constraintName is the last name of a contract written as a type expression.
func constraintName(te parse.TypeExpr) string {
	if nt, ok := te.(*parse.NamedType); ok && len(nt.Name) > 0 {
		return nt.Name[len(nt.Name)-1].Name
	}
	return ""
}
