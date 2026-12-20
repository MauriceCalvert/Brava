package check

import "bravac/parse"

// ruleRangeDiscrete enforces R-09-RANGE-4: the element type of a
// range expression must be discrete. An approximate real type is not
// discrete, so `Coord(0.0)..Coord(1.0)` where `Coord` is declared as
// `approximate` is a compile error.
//
// The predicate fires on a RangeExpr. We try two paths to recover the
// element type of each bound: the recorded TypeOf, or — when the
// bound is a type-constructor call like `Coord(0.0)` — the symbol of
// the constructor name.
func (c *checker) ruleRangeDiscrete(r *parse.RangeExpr) {
	if r == nil {
		return
	}
	t := c.boundElemType(r.Low)
	if !IsApproximate(t) {
		t = c.boundElemType(r.High)
	}
	if !IsApproximate(t) {
		return
	}
	c.errorf(r.Span, "E_TYPE",
		"range element type must be discrete; %s is approximate",
		c.typeName(t))
}

// boundElemType recovers the user-visible type of a range bound. The
// type checker currently records BadType for `T(value)` calls when T
// is a named scalar type, so we fall back to the constructor name's
// symbol when present.
func (c *checker) boundElemType(e parse.Expr) *TypeInfo {
	if t := c.cr.TypeOf[e]; t != nil && t.Kind != TkBad {
		return t
	}
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return c.cr.TypeOf[e]
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return c.cr.TypeOf[e]
	}
	if sym, ok := c.cr.Refs[id]; ok && sym != nil && sym.Type != nil {
		return sym.Type
	}
	return c.cr.TypeOf[e]
}
