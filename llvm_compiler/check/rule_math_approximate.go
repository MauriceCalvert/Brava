package check

import "bravac/parse"

// approximateCallResult types a call of a Math function written over
// Real64 by its argument's own digits type. §17.4 (R-17-MATH-1) declares
// the approximate functions generic over the argument's type,
// `sqrt(x: T: Approximate) return T`, so each result keeps its
// argument's precision and range; the library writes the bodies over
// Real64, its spelling of "any digits value" (R-02-FLOAT-REAL-1), and a
// Real64 result would bind to any digits slot (finding #597). The
// result is T, the declared digits type of the Real64 arguments (untyped
// real literals and Real64 values adapt to it); two different declared
// types are E_TYPE, as for any `T` bound twice. A result type with
// declared bounds is recorded in ApproxResults, whose RangeOverflow /
// NanProduced checks the lowerer emits after the call (R-02-APPROX-INF,
// R-02-APPROX-NAN), as for an arithmetic result of T.
//
// Units (R-17-MATH-16): where the unit table gives the result a unit other
// than that of T (the root of an area, the sine of an angle in radians),
// T's range says nothing about the result, which is the unit-free
// approximate intermediate that binds to any digits slot, as the result
// of an arithmetic operator does (R-02-ARITH-5). Two argument types of
// different units are no "one type T": the unit diagnostic reports them
// (design §16.2, item 8), as it replaces R-07-PARAM-5's E_TYPE.
func (c *checker) approximateCallResult(e parse.Expr, t *TypeInfo) *TypeInfo {
	call, ok := e.(*parse.CallExpr)
	if !ok || t != typeReal {
		return t
	}
	fn := c.mathCallee(call)
	if fn == nil || fn.Type == nil || fn.Type.Kind != TkFunc {
		return t
	}
	var bound *TypeInfo
	mixed := false
	for i, a := range call.Args {
		if a.Name.Name != "" || i >= len(fn.Type.Params) || fn.Type.Params[i] != typeReal {
			continue
		}
		at := c.cr.TypeOf[a.Value]
		if !IsApproximate(at) {
			continue
		}
		if bound == nil {
			bound = at
			continue
		}
		if at != bound {
			if bu, au := c.unitOfValueType(bound), c.unitOfValueType(at); bu.known && au.known &&
				(bu.point != nil || au.point != nil || !bu.u.Same(au.u)) {
				mixed = true // the units differ: the call's unit rule reports it
				continue
			}
			c.errorf(parse.NodeSpan(a.Value), "E_TYPE",
				"Math.%s takes one approximate type T for all its real arguments, and they are %s and %s; convert one with T(x) (R-17-MATH-1)",
				fn.Name, c.typeName(bound), c.typeName(at))
			return bound
		}
	}
	if bound == nil || mixed {
		return t
	}
	if v, ok := c.unitOfMathCall(call); ok && v.known {
		if bu := c.unitOfValueType(bound); bu.known && !sameMeasure(v, bu) {
			return t // a unit of its own: an intermediate
		}
	}
	if bound.HasRealBounds {
		if c.cr.ApproxResults == nil {
			c.cr.ApproxResults = make(map[*parse.CallExpr]*TypeInfo)
		}
		c.cr.ApproxResults[call] = bound
	}
	return bound
}

// mathCallee returns the Math function symbol a call resolves to (bare
// after `use Math`, or qualified `Math.f`), or nil.
func (c *checker) mathCallee(call *parse.CallExpr) *Symbol {
	sym := c.cr.Overload[call]
	if sym == nil {
		switch f := call.Func.(type) {
		case *parse.IdentExpr:
			sym = c.cr.Refs[f]
		case *parse.MemberExpr:
			if obj, ok := f.Object.(*parse.IdentExpr); ok {
				if pkg := c.cr.Refs[obj]; pkg != nil && pkg.Kind == SymPackage && pkg.Members != nil {
					if ms := pkg.Members.Symbols[f.Member.Name]; len(ms) == 1 {
						sym = ms[0]
					}
				}
			}
		}
	}
	if sym == nil || sym.Kind != SymFunction || !IsPackageMember(sym, "Math") {
		return nil
	}
	return sym
}

// sameMeasure reports whether two values are in one unit, or are points of
// one scale.
func sameMeasure(a, b unitInfo) bool {
	if (a.point == nil) != (b.point == nil) {
		return false
	}
	if a.point != nil && !sameScale(a.point, b.point) {
		return false
	}
	return a.u.Same(b.u)
}
