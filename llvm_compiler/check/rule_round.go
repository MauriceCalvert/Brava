package check

import "bravac/parse"

// ruleRoundStep (finding #468, §17.4): `round(x, step = s, mode = m)`
// rounds a delta value to a multiple of s ("Delta to a multiple of
// step"); on any other value it is E_TYPE — a float rounds to an integer
// with round(x, mode) or to a coarser real with round(x, to = T, ...).
func (c *checker) ruleRoundStep(x *parse.CallExpr) {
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
	if sym == nil || sym.Kind != SymType || sym.Type == nil {
		c.errorf(parse.NodeSpan(toE), "E_TYPE",
			"round(x, to = T, mode = m): `to` names the destination type")
		return BadType
	}
	t := sym.Type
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
	return t
}
