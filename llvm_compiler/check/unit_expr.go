package check

import (
	"fmt"

	"bravac/parse"
	"bravac/scan"
)

// Units of measure: checking expressions (si_units_plan item 4;
// R-02-UNIT-5 to R-02-UNIT-8, R-02-NAMEDNUM-6, R-02-CONV-1).
//
// Every numeric expression has a unit (unitOf). The checker judges the
// program with its unit operands erased (unit_erase.go), so a unit is
// computed here from three sources: the unit of each value's type
// (UnitOfType), the factor erasure recorded on a node
// (CheckResult.UnitFactors), and the unit of a named quantity, read from
// its written initialiser (namedUnit). From them:
//
//   - `+`, `-`, the comparisons, `in` and the bounds of `a .. b` take one
//     unit (R-02-UNIT-6); a literal zero takes the other operand's;
//   - `*` and `/` multiply and divide units, `**` with a static integer
//     exponent powers one, and any other exponent of a quantity is
//     E_UNIT_EXPONENT (R-02-UNIT-7); `-a` and `+a` keep a's;
//   - a value bound to a slot is in the slot's unit (R-02-UNIT-8): every
//     binding site the type checker judges (checkBinding: initialisation,
//     assignment, return, field, element, constant) and every argument
//     of a call to a function whose parameter has a numeric type of its
//     own; a literal zero takes the slot's unit;
//   - `T(x)`, `T'try(x)` and `round(x, to = T, …)` never change a unit:
//     x is in T's unit (R-02-CONV-1).
//
// A type parameter's unit is fixed and unknown in the body that
// introduces it, a symbolic unit of its own, or its clause's
// (R-11-TYPEPARAM-5, unit_generic.go); a call to a generic function binds
// its type parameters to the arguments' units and is in its result's
// unit with them substituted. A unit the checker cannot know stops the
// judgement there: nothing is reported from it. Units do not take part in overload
// resolution: a call is resolved on its types as before, and its
// arguments' units are judged against the chosen candidate.
//
// A program that declares no unit has the unit one everywhere, so none of
// these checks can report in it.
//
// Points (R-02-SCALE-2, -3; si_units_plan item 6). A value of a type
// declared `scale S`, `n * S` and the sum of a point and an amount are
// points of S; their unit is S's, the unit of the steps. For points p, q
// of S and an amount d in S's unit: p - q is an amount, p + d, d + p and
// p - d are points, and p, q compare; any other arithmetic on a point is
// E_POINT_ARITHMETIC, points of two scales in one operation
// E_SCALE_MISMATCH, and a point where an amount is due, or the reverse,
// E_POINT_MISMATCH (the literal zero is an amount). `p / S` is the plain
// reading.

// unitInfo is the unit of an expression: u (nil, the unit one) when
// known; zero marks a literal zero, which is in every unit (R-02-UNIT-6);
// point is the scale of a point, whose unit u is the scale's
// (R-02-SCALE-2).
type unitInfo struct {
	u     *Unit
	known bool
	zero  bool
	point *Scale
}

var unitUnknown = unitInfo{}

func unitKnown(u *Unit) unitInfo { return unitInfo{u: u, known: true} }

// pointOn is the unit of a point of the scale sc.
func pointOn(sc *Scale) unitInfo {
	if sc == nil {
		return unitUnknown
	}
	return unitInfo{u: sc.Unit, known: true, point: sc}
}

// sameScale reports whether a and b are one scale.
func sameScale(a, b *Scale) bool { return a != nil && b != nil && a.Key == b.Key }

// scaleSpell is the name a program writes for sc.
func scaleSpell(sc *Scale) string { return sc.Name }

// unitOfValueType is the unit of a value of type ti: a type parameter's
// in the body that introduces it (R-11-TYPEPARAM-5), unknown elsewhere and
// where the type is not resolved.
func (c *checker) unitOfValueType(ti *TypeInfo) unitInfo {
	if ti == nil {
		return unitUnknown
	}
	if ti.Kind == TkRef && ti.Elem != nil {
		ti = ti.Elem
	}
	switch ti.Kind {
	case TkTypeParam:
		return c.typeParamUnit(ti.ParamName)
	case TkBad, TkContract:
		return unitUnknown
	}
	if ti.Scale != nil {
		return pointOn(ti.Scale)
	}
	return unitKnown(UnitOfType(ti))
}

// slotScale is the scale of a slot of type ti, nil for a slot of amounts
// or plain numbers.
func slotScale(ti *TypeInfo) *Scale {
	if ti = unwrapRef(ti); ti == nil {
		return nil
	}
	return ti.Scale
}

// slotUnit is the unit of a slot of type ti: ok only where ti is a
// numeric type of its own (not a collection), or a type parameter of the
// body being checked (R-11-TYPEPARAM-5).
func (c *checker) slotUnit(ti *TypeInfo) (*Unit, bool) {
	if ti == nil {
		return nil, false
	}
	if ti.Kind == TkRef && ti.Elem != nil {
		ti = ti.Elem
	}
	switch ti.Kind {
	case TkTypeParam:
		if v := c.typeParamUnit(ti.ParamName); v.known {
			return v.u, true
		}
		return nil, false
	case TkIntegral, TkCountable, TkRange, TkByte, TkReal, TkDecimal:
		return UnitOfType(ti), true
	}
	return nil, false
}

// unitOf is the unit of e, computed once; the operator rules report
// where they fail, and the failure is unknown to the expressions above.
func (c *checker) unitOf(e parse.Expr) unitInfo {
	if e == nil {
		return unitUnknown
	}
	if v, ok := c.unitMemo[e]; ok {
		return v
	}
	if c.unitMemo == nil {
		c.unitMemo = map[parse.Expr]unitInfo{}
	}
	c.unitMemo[e] = unitUnknown // a cycle reads unknown
	v := c.unitOf0(e)
	if f := c.cr.UnitFactors[e]; f != nil && v.known {
		v = c.applyFactor(f, v)
		if f.Kind == FactorPoint && f.Scale.Modular() && v.point != nil {
			// `n * S` on a circle is the residue of n (R-02-MOD-3)
			c.noteModular(e, ModReduce, f.Scale, f.Span)
		}
	}
	c.unitMemo[e] = v
	// a symbolic unit is no static unit: nothing prints it (R-17-FORMAT-6)
	if v.known && !v.u.IsOne() && !v.u.mentionsTypeParamUnit() {
		if c.cr.ExprUnits == nil {
			c.cr.ExprUnits = map[parse.Expr]*Unit{}
		}
		c.cr.ExprUnits[e] = v.u
	}
	return v
}

// applyFactor is the unit of a value of unit v under its erased factor f:
// a unit operand's product, or a point form (R-02-SCALE-2).
func (c *checker) applyFactor(f *UnitFactor, v unitInfo) unitInfo {
	switch f.Kind {
	case FactorPoint: // n * S
		if f.Scale == nil {
			return unitUnknown // the scale's declaration says why
		}
		switch {
		case v.point != nil:
			c.unitError(f.Span, "E_POINT_ARITHMETIC",
				"`* %s` reads a plain number on %s, and this is already a reading in %s: a point is not multiplied",
				scaleSpell(f.Scale), f.Scale.Text(), v.point.Text())
			return unitUnknown
		case !v.u.IsOne():
			c.unitError(f.Span, "E_POINT_MISMATCH",
				"`* %s` reads a plain number on %s, and this is an amount in %s: an amount moves a point, `p + …`, and its number is `… / %s`",
				scaleSpell(f.Scale), f.Scale.Text(), v.u.Text(), v.u.Spell())
			return unitUnknown
		}
		return pointOn(f.Scale)
	case FactorReading: // p / S
		if f.Scale == nil {
			return unitUnknown
		}
		switch {
		case v.point == nil:
			c.unitError(f.Span, "E_POINT_MISMATCH",
				"`/ %s` takes the reading of a point on %s, and this is %s; an amount's number is `… / %s`",
				scaleSpell(f.Scale), f.Scale.Text(), amountText(v), f.Scale.Unit.orOne().Spell())
			return unitUnknown
		case !sameScale(v.point, f.Scale):
			c.unitError(f.Span, "E_SCALE_MISMATCH",
				"`/ %s` takes the reading of a point on %s, and this is a reading in %s; %s",
				scaleSpell(f.Scale), f.Scale.Text(), v.point.Text(), readOnText(v.point, f.Scale))
			return unitUnknown
		}
		return unitKnown(nil)
	}
	if v.point != nil {
		c.unitError(f.Span, "E_POINT_ARITHMETIC",
			"a point is not multiplied or divided: this is a reading in %s; its reading is `… / %s`, and a difference of two points is an amount in %s",
			v.point.Text(), scaleSpell(v.point), v.point.Unit.orOne().Text())
		return unitUnknown
	}
	return unitKnown(v.u.Mul(f.Unit))
}

// amountText describes a value that is not a point.
func amountText(v unitInfo) string {
	switch {
	case v.zero:
		return "the literal zero, an amount"
	case v.u.IsOne():
		return "a plain number"
	}
	return "an amount in " + v.u.Text()
}

// readOnText is the fix for a point of from where one of to is due: the
// conversion where the scales are related, else that none exists.
func readOnText(from, to *Scale) string {
	if from.Related(to) {
		return fmt.Sprintf("read it on %s first: `… to %s`", to.Text(), scaleSpell(to))
	}
	if from.Modular() != to.Modular() {
		// R-02-MOD-6: a circle and a line are never related
		return fmt.Sprintf("%s is %s and %s is %s, and a circle is not related to a line: a point crosses between them through its reading, `p / %s`, and a number placed on the other, `n * %s`",
			from.Text(), modularWord(from), to.Text(), modularWord(to), scaleSpell(from), scaleSpell(to))
	}
	return fmt.Sprintf("the scales %s and %s are unrelated, and no conversion relates them", from.Text(), to.Text())
}

func (c *checker) unitOf0(e parse.Expr) unitInfo {
	switch x := e.(type) {
	case *parse.IntLiteral:
		if x.UnitOne {
			return unitKnown(nil)
		}
		n, ok := parseBigIntLiteral(x.Text)
		return unitInfo{known: true, zero: ok && n.Sign() == 0 && c.cr.UnitFactors[e] == nil}
	case *parse.RealLiteral:
		q, ok := unitLiteralRat(x.Text, true)
		return unitInfo{known: true, zero: ok && q.Sign() == 0 && c.cr.UnitFactors[e] == nil}
	case *parse.BoolLit, *parse.StringLiteral, *parse.CharLiteral, *parse.ConcatExpr:
		return unitKnown(nil)
	case *parse.UnaryExpr:
		switch x.Op {
		case scan.MINUS, scan.PLUS:
			v := c.unitOf(x.X)
			if v.point != nil && x.Op == scan.MINUS {
				c.unitError(parse.NodeSpan(x), "E_POINT_ARITHMETIC",
					"a point is not negated: -p reads nothing on %s; subtract it from a point, `q - p`, to get an amount in %s",
					v.point.Text(), v.point.Unit.orOne().Text())
				return unitUnknown
			}
			if c.cr.UnitFactors[e] != nil {
				v.zero = false
			}
			return v
		}
		return unitKnown(nil)
	case *parse.BinaryExpr:
		if cv := c.cr.UnitConversions[e]; cv != nil && !cv.Static {
			return c.unitOfConversion(x, cv) // R-02-UNIT-9, R-02-SCALE-4
		}
		if zero, ok := x.Right.(*parse.IntLiteral); ok && x.Op == scan.PLUS && zero.UnitShift {
			return c.unitOf(x.Left) // a conversion between scales: its offset (R-02-SCALE-4)
		}
		if n, ok := ErasedQuantity(x); ok {
			return c.unitOf(n) // `n * U`, `n * S`: the factor is n's
		}
		return c.unitOfBinary(x)
	case *parse.RangeExpr:
		v := c.unitSame("..", parse.NodeSpan(x), x.Low, x.High)
		if v.point.Modular() {
			c.modularOrder(parse.NodeSpan(x), "a range `p..q` of points", v.point)
			return unitUnknown
		}
		return v
	case *parse.IdentExpr:
		if sym := c.cr.Refs[x]; isNamedNumberSym(sym) {
			return c.namedUnit(sym)
		}
		return c.unitOfValueType(c.cr.TypeOf[x])
	case *parse.MemberExpr:
		if sym := c.packageMember(x); isNamedNumberSym(sym) {
			return c.namedUnit(sym)
		}
		return c.unitOfValueType(c.cr.TypeOf[x])
	case *parse.CallExpr:
		return c.unitOfCall(x)
	}
	return c.unitOfValueType(c.cr.TypeOf[e])
}

// packageMember is the symbol `P.name` names in a package P, or nil.
func (c *checker) packageMember(x *parse.MemberExpr) *Symbol {
	obj, ok := x.Object.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	pkg := c.cr.Refs[obj]
	if pkg == nil || pkg.Kind != SymPackage || pkg.Members == nil {
		return nil
	}
	if syms := pkg.Members.Symbols[x.Member.Name]; len(syms) > 0 {
		return syms[0]
	}
	return nil
}

// namedUnit is the unit of the named number or named quantity sym
// (R-02-NAMEDNUM-1, R-02-NAMEDNUM-6), from its written initialiser.
func (c *checker) namedUnit(sym *Symbol) unitInfo {
	init := namedNumberInit(sym)
	if init == nil {
		return unitUnknown
	}
	if sc, ok := staticScaleOf(init, homeOf(sym), 0); ok {
		return pointOn(sc) // a named point (R-02-SCALE-2)
	}
	u, ok := staticUnitOf(init, homeOf(sym), 0)
	if !ok {
		return unitUnknown // the declaration reports why
	}
	return unitKnown(u)
}

// staticScaleOf is the scale of a static initialiser that is a point,
// written as it was (`-273.15 * Celsius`, a named point, a point plus or
// minus an amount); ok is false where it is not a point.
func staticScaleOf(e parse.Expr, scope *Scope, depth int) (*Scale, bool) {
	if e == nil || depth > maxUnitDepth {
		return nil, false
	}
	scaleName := func(e parse.Expr) *Scale {
		switch x := e.(type) {
		case *parse.IdentExpr:
			return ScaleOfSymbol(scope.Lookup(x.Name.Name))
		case *parse.MemberExpr:
			if id, ok := x.Object.(*parse.IdentExpr); ok {
				return ScaleOfSymbol(lookupUnitPath(scope, []parse.Ident{id.Name, x.Member}))
			}
		}
		return nil
	}
	named := func(sym *Symbol) (*Scale, bool) {
		if namedNumberDecl(sym) == nil {
			return nil, false
		}
		return staticScaleOf(namedNumberInit(sym), homeOf(sym), depth+1)
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		return named(scope.Lookup(x.Name.Name))
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			return named(lookupUnitPath(scope, []parse.Ident{id.Name, x.Member}))
		}
	case *parse.BinaryExpr:
		switch x.Op {
		case scan.STAR:
			if sc := scaleName(x.Right); sc != nil {
				return sc, true
			}
		case scan.PLUS:
			if sc, ok := staticScaleOf(x.Left, scope, depth); ok {
				return sc, true
			}
			return staticScaleOf(x.Right, scope, depth)
		case scan.MINUS:
			if sc, ok := staticScaleOf(x.Left, scope, depth); ok {
				if _, both := staticScaleOf(x.Right, scope, depth); !both {
					return sc, true // p - d; p - q is an amount
				}
			}
		}
	}
	return nil, false
}

// staticUnitOf is the unit of a static initialiser (a named number's or
// a named quantity's), its names resolved in scope; ok is false where it
// has none (an operator rule fails, a name is not static), which the
// declaration's own check reports.
func staticUnitOf(e parse.Expr, scope *Scope, depth int) (*Unit, bool) {
	if e == nil || depth > maxUnitDepth {
		return nil, false
	}
	named := func(sym *Symbol) (*Unit, bool) {
		switch {
		case isUnitSym(sym):
			u := UnitOfSymbol(sym)
			return u, u != nil
		case namedNumberDecl(sym) != nil:
			return staticUnitOf(namedNumberInit(sym), homeOf(sym), depth+1)
		}
		return nil, false
	}
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		return nil, true
	case *parse.IdentExpr:
		if sc := ScaleOfSymbol(scope.Lookup(x.Name.Name)); sc != nil {
			return sc.Unit, true // `n * S`: the steps of S (staticScaleOf says it is a point)
		}
		return named(scope.Lookup(x.Name.Name))
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok {
			sym := lookupUnitPath(scope, []parse.Ident{id.Name, x.Member})
			if sc := ScaleOfSymbol(sym); sc != nil {
				return sc.Unit, true
			}
			return named(sym)
		}
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS || x.Op == scan.PLUS {
			return staticUnitOf(x.X, scope, depth)
		}
	case *parse.BinaryExpr:
		a, ok := staticUnitOf(x.Left, scope, depth)
		if !ok {
			return nil, false
		}
		if x.Op == scan.STARSTAR {
			v, err := evalUnitStatic(x.Right, scope, depth)
			if err != nil {
				return nil, false
			}
			n, ok := unitValueRat(v)
			if !ok || !n.IsInt() && !a.IsOne() {
				return nil, false
			}
			return a.Pow(n), true
		}
		b, ok := staticUnitOf(x.Right, scope, depth)
		if !ok {
			return nil, false
		}
		switch x.Op {
		case scan.STAR:
			return a.Mul(b), true
		case scan.SLASH:
			return a.Div(b), true
		case scan.PLUS, scan.MINUS:
			switch {
			case isZeroLiteral(x.Left):
				return b, true
			case isZeroLiteral(x.Right), a.Same(b):
				return a, true
			}
		}
	}
	return nil, false
}

// isZeroLiteral reports a numeric literal of value zero, signed or not.
func isZeroLiteral(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral:
		n, ok := parseBigIntLiteral(x.Text)
		return !x.UnitOne && ok && n.Sign() == 0
	case *parse.RealLiteral:
		q, ok := unitLiteralRat(x.Text, true)
		return ok && q.Sign() == 0
	case *parse.UnaryExpr:
		return (x.Op == scan.MINUS || x.Op == scan.PLUS) && isZeroLiteral(x.X)
	}
	return false
}

// opText is an operator's spelling in a diagnostic.
func opText(op scan.TokenKind) string {
	switch op {
	case scan.PLUS:
		return "+"
	case scan.MINUS:
		return "-"
	case scan.STAR:
		return "*"
	case scan.SLASH:
		return "/"
	case scan.STARSTAR:
		return "**"
	case scan.EQEQ:
		return "=="
	case scan.SLASHEQ:
		return "<>"
	case scan.LT:
		return "<"
	case scan.GT:
		return ">"
	case scan.LTEQ:
		return "<="
	case scan.GTEQ:
		return ">="
	case scan.KW_IN:
		return "in"
	}
	return op.String()
}

// unitOfBinary is the unit of a binary operation (R-02-UNIT-6, -7).
func (c *checker) unitOfBinary(x *parse.BinaryExpr) unitInfo {
	switch x.Op {
	case scan.PLUS, scan.MINUS:
		a, b := c.unitOf(x.Left), c.unitOf(x.Right)
		v := c.unitArith(opText(x.Op), parse.NodeSpan(x), a, b)
		c.noteModularArith(x, x.Op == scan.MINUS, a, b, v)
		return v
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		v := c.unitSame(opText(x.Op), parse.NodeSpan(x), x.Left, x.Right)
		if v.point.Modular() && x.Op != scan.EQEQ && x.Op != scan.SLASHEQ {
			c.modularOrder(parse.NodeSpan(x), "`"+opText(x.Op)+"`", v.point)
		}
		return unitKnown(nil)
	case scan.KW_IN:
		c.unitIn(x)
		return unitKnown(nil)
	case scan.STAR, scan.SLASH:
		a, b := c.unitOf(x.Left), c.unitOf(x.Right)
		if c.pointOperand(x, a, b) {
			return unitUnknown
		}
		if !a.known || !b.known {
			return unitUnknown
		}
		if x.Op == scan.STAR {
			return unitKnown(a.u.Mul(b.u))
		}
		return unitKnown(a.u.Div(b.u))
	case scan.STARSTAR:
		a, b := c.unitOf(x.Left), c.unitOf(x.Right)
		if c.pointOperand(x, a, b) {
			return unitUnknown
		}
		if b.known && !b.u.IsOne() {
			c.unitError(parse.NodeSpan(x.Right), "E_UNIT_EXPONENT",
				"an exponent is a plain number, and this one is in %s (R-02-UNIT-7)", b.u.Text())
			return unitUnknown
		}
		if !a.known {
			return unitUnknown
		}
		if a.u.IsOne() {
			return unitKnown(nil)
		}
		n, ok := staticIntExpr(x.Right, func(id *parse.IdentExpr) *Symbol { return c.cr.Refs[id] })
		if !ok {
			c.unitError(UnitWrittenSpan(c.cr, x), "E_UNIT_EXPONENT",
				"`**` on a value in %s needs a static integer exponent: the unit of the result cannot follow a run-time value; a computed power takes plain numbers (`Math.power`, R-02-UNIT-7)",
				a.u.Text())
			return unitUnknown
		}
		return unitKnown(a.u.Pow(n))
	case scan.KW_MOD:
		a, b := c.unitOf(x.Left), c.unitOf(x.Right)
		if c.pointOperand(x, a, b) {
			return unitUnknown
		}
		return a
	}
	c.unitOf(x.Left)
	c.unitOf(x.Right)
	return unitKnown(nil)
}

// pointOperand reports a point that is an operand of a product, a
// quotient, a power or `mod` (R-02-SCALE-3), and whether there was one.
func (c *checker) pointOperand(x *parse.BinaryExpr, a, b unitInfo) bool {
	p := a.point
	if p == nil {
		p = b.point
	}
	if p == nil {
		return false
	}
	what := "multiplied"
	switch x.Op {
	case scan.SLASH:
		what = "divided"
	case scan.STARSTAR:
		what = "raised to a power"
	case scan.KW_MOD:
		what = "reduced by `mod`"
	}
	if x.Op == scan.SLASH && a.point == nil {
		what = "a divisor"
	}
	c.unitError(UnitWrittenSpan(c.cr, x), "E_POINT_ARITHMETIC",
		"a point is not %s: this is a reading in %s; its reading is `… / %s`, and a difference of two points is an amount in %s",
		what, p.Text(), scaleSpell(p), p.Unit.orOne().Text())
	return true
}

// unitArith is the unit of `a + b` or `a - b` (R-02-UNIT-6), points
// included (R-02-SCALE-3): p - q is an amount, p ± d and d + p points.
func (c *checker) unitArith(op string, span parse.Span, a, b unitInfo) unitInfo {
	if !a.known || !b.known {
		return unitUnknown
	}
	minus := op == "-" || op == "-="
	switch {
	case a.point == nil && b.point == nil:
		return c.unitPair(op, span, a, b)
	case a.point != nil && b.point != nil:
		if !minus {
			if sameScale(a.point, b.point) {
				c.unitError(span, "E_POINT_ARITHMETIC",
					"two points cannot be added: both sides are readings in %s; subtract them to get a difference in %s",
					a.point.Text(), a.point.Unit.orOne().Text())
			} else {
				c.unitError(span, "E_POINT_ARITHMETIC",
					"two points cannot be added: left is a reading in %s, right is a reading in %s; read both on one scale and subtract them to get a difference",
					a.point.Text(), b.point.Text())
			}
			return unitUnknown
		}
		if !sameScale(a.point, b.point) {
			c.unitError(span, "E_SCALE_MISMATCH",
				"`%s` needs one scale: left is a reading in %s, right is a reading in %s; %s",
				op, a.point.Text(), b.point.Text(), readOnText(b.point, a.point))
			return unitUnknown
		}
		if a.point.Modular() {
			c.modularDifference(span, op, a.point) // R-02-MOD-4
			return unitUnknown
		}
		return unitKnown(a.point.Unit) // a difference: an amount
	case a.point != nil:
		if v := c.unitPair(op, span, unitKnown(a.u), b); !v.known {
			return unitUnknown
		}
		return a // p + d, p - d
	}
	if minus {
		c.unitError(span, "E_POINT_ARITHMETIC",
			"an amount minus a point reads nothing: the right side is a reading in %s; move the point instead, `p - …`, or subtract two points to get an amount",
			b.point.Text())
		return unitUnknown
	}
	if v := c.unitPair(op, span, a, unitKnown(b.u)); !v.known {
		return unitUnknown
	}
	return b // d + p
}

// unitMatch is the one unit of two values that compare or bound a range
// (R-02-UNIT-6): two amounts in one unit, or two points of one scale
// (R-02-SCALE-3).
func (c *checker) unitMatch(op string, span parse.Span, a, b unitInfo) unitInfo {
	if !a.known || !b.known {
		return unitUnknown
	}
	switch {
	case a.point == nil && b.point == nil:
		return c.unitPair(op, span, a, b)
	case a.point != nil && b.point != nil:
		if !sameScale(a.point, b.point) {
			c.unitError(span, "E_SCALE_MISMATCH",
				"`%s` needs one scale: left is a reading in %s, right is a reading in %s; %s",
				op, a.point.Text(), b.point.Text(), readOnText(b.point, a.point))
			return unitUnknown
		}
		return a
	}
	p, other, side := a.point, b, "right"
	if p == nil {
		p, other, side = b.point, a, "left"
	}
	c.unitError(span, "E_POINT_MISMATCH",
		"`%s` needs two points or two amounts: one side is a reading in %s, and the %s side is %s; a point is written `… * %s`",
		op, p.Text(), side, amountText(other), scaleSpell(p))
	return unitUnknown
}

// unitIn judges `x in r`: x is in the unit of r's bounds or elements.
func (c *checker) unitIn(x *parse.BinaryExpr) {
	a := c.unitOf(x.Left)
	var b unitInfo
	if rng, ok := x.Right.(*parse.RangeExpr); ok {
		b = c.unitOf(rng)
	} else {
		ti := c.cr.TypeOf[x.Right]
		if el := RangeValueElem(c.cr, x.Right); el != nil {
			ti = el
		} else if ti != nil && (ti.Kind == TkSequence || ti.Kind == TkSet) {
			ti = seqElementType(ti)
		} else {
			ti = nil
		}
		b = c.unitOfValueType(ti)
	}
	c.unitMatch("in", parse.NodeSpan(x), a, b)
}

// unitSame is the one unit of two operands that must share it
// (R-02-UNIT-6); a literal zero is in the other's unit.
func (c *checker) unitSame(op string, span parse.Span, l, r parse.Expr) unitInfo {
	return c.unitMatch(op, span, c.unitOf(l), c.unitOf(r))
}

func (c *checker) unitPair(op string, span parse.Span, a, b unitInfo) unitInfo {
	switch {
	case !a.known || !b.known:
		return unitUnknown
	case a.zero && b.zero:
		return a
	case a.zero:
		return b
	case b.zero:
		return a
	case a.u.Same(b.u):
		return unitKnown(a.u)
	}
	c.reportOperands(op, span, a.u, b.u)
	return unitUnknown
}

// reportOperands reports two operands of op in different units.
func (c *checker) reportOperands(op string, span parse.Span, l, r *Unit) {
	switch {
	case l.mentionsTypeParamUnit() || r.mentionsTypeParamUnit():
		code := "E_UNIT_MISMATCH"
		if l.IsOne() || r.IsOne() {
			code = "E_UNIT_MISSING"
		}
		c.unitError(span, code, "`%s` needs one unit: %s; %s", op, sidesText(l, r), typeParamNote(l, r))
	case l.IsOne() || r.IsOne():
		q := l
		if l.IsOne() {
			q = r
		}
		c.unitError(span, "E_UNIT_MISSING",
			"`%s` needs one unit: %s; write the unit: `… * %s`",
			op, sidesText(l, r), q.Spell())
	case l.Commensurable(r):
		ratio, _ := UnitRatio(r, l)
		c.unitError(span, "E_UNIT_MISMATCH",
			"`%s` needs one unit: %s (1 %s = %s %s exactly); convert one side: `… to %s`",
			op, sidesText(l, r), r.Text(), ratio.String(), l.Text(), l.Spell())
	default:
		c.unitError(span, "E_DIMENSION_MISMATCH",
			"`%s` needs one unit: %s, which measure different things, and no conversion relates them",
			op, sidesText(l, r))
	}
}

// sidesText names the units of two operands.
func sidesText(l, r *Unit) string {
	in := func(u *Unit) string {
		if u.IsOne() {
			return "a plain number"
		}
		return "in " + u.Text()
	}
	return "left is " + in(l) + ", right is " + in(r)
}

// unitError reports a unit diagnostic once per position and code.
func (c *checker) unitError(span parse.Span, code, format string, args ...any) {
	key := fmt.Sprintf("%d:%d:%s", span.Start, span.End, code)
	if c.unitReported == nil {
		c.unitReported = map[string]bool{}
	}
	if c.unitReported[key] {
		return
	}
	c.unitReported[key] = true
	c.errorf(span, code, format, args...)
}

// checkUnitBinding judges a value bound to a slot of type to
// (R-02-UNIT-8), and reports whether its unit is wrong. Where it is, the
// unit diagnostic is the binding's: two types of different units are
// different types as well, and the type rule's E_TYPE would say less.
func (c *checker) checkUnitBinding(e parse.Expr, to *TypeInfo) bool {
	c.noteConvContext(e, ctxSlot, to) // R-02-UNIT-10
	c.checkStaticConversion(e, to)
	want, ok := c.slotUnit(to)
	if !ok || e == nil {
		return false
	}
	if one, ok := e.(*parse.IntLiteral); ok && one.UnitOne {
		// a unit operand alone, erased to `1`: the one of the slot's type
		if t := unwrapRef(to); t != nil && t.Kind == TkReal {
			c.cr.TypeOf[e] = t
		}
	}
	return c.unitBind(e, c.unitOf(e), want, to)
}

// unitBind reports v, the unit of e, where a slot of type to in the unit
// want takes it; false when v is in that unit or not known.
func (c *checker) unitBind(e parse.Expr, v unitInfo, want *Unit, to *TypeInfo) bool {
	if !v.known {
		return false
	}
	if to != nil && to.Kind == TkRef && to.Elem != nil {
		to = to.Elem
	}
	return c.unitBindSlot(e, v, want, slotScale(to), c.bindTypeName(to))
}

// unitBindSlot reports v, the unit of e, where a slot named slot in the
// unit want, of points of sc where sc is not nil, takes it.
func (c *checker) unitBindSlot(e parse.Expr, v unitInfo, want *Unit, sc *Scale, slot string) bool {
	if !v.known {
		return false
	}
	if sc != nil || v.point != nil {
		return c.pointBind(e, v, sc, want, slot) // R-02-SCALE-3
	}
	if v.zero || v.u.Same(want) {
		return false
	}
	got := v.u
	span := UnitWrittenSpan(c.cr, e)
	switch {
	case got.mentionsTypeParamUnit() || want.mentionsTypeParamUnit():
		// R-11-TYPEPARAM-5: a type parameter's unit is fixed and unknown
		what := "got " + got.Text()
		code := "E_UNIT_MISMATCH"
		if got.IsOne() {
			what, code = "got a plain number", "E_UNIT_MISSING"
		}
		if want.IsOne() {
			c.unitError(span, code, "`%s` takes a plain number, got a value in %s; %s", slot, got.Text(), typeParamNote(got))
		} else {
			c.unitError(span, code, "`%s` is in %s, %s; %s", slot, want.Text(), what, typeParamNote(want, got))
		}
	case got.IsOne():
		c.unitError(span, "E_UNIT_MISSING",
			"`%s` is in %s, got a plain number; write the unit: `… * %s`", slot, want.Text(), want.Spell())
	case want.IsOne() && got.Commensurable(want):
		ratio, _ := UnitRatio(got, want)
		c.unitError(span, "E_UNIT_MISMATCH",
			"`%s` takes a plain number, got a value in %s: the units cancel but leave a factor of %s; convert it: `… to 1`",
			slot, got.Text(), ratio.String())
	case want.IsOne():
		c.unitError(span, "E_DIMENSION_MISMATCH",
			"`%s` takes a plain number, got a value in %s; take its number: `… / %s`", slot, got.Text(), got.Spell())
	case got.Commensurable(want):
		ratio, _ := UnitRatio(got, want)
		c.unitError(span, "E_UNIT_MISMATCH",
			"`%s` is in %s, got %s (1 %s = %s %s exactly); convert it: `… to %s`",
			slot, want.Text(), got.Text(), got.Text(), ratio.String(), want.Text(), want.Spell())
	default:
		c.unitError(span, "E_DIMENSION_MISMATCH",
			"`%s` is in %s, got %s: they measure different things, and no conversion relates them",
			slot, want.Text(), got.Text())
	}
	return true
}

// pointBind judges a value bound to a slot when either is a point
// (R-02-SCALE-3, R-02-UNIT-8): a point binds only to a slot of its scale.
// sc is the slot's scale, nil for a slot of amounts in want.
func (c *checker) pointBind(e parse.Expr, v unitInfo, sc *Scale, want *Unit, slot string) bool {
	span := UnitWrittenSpan(c.cr, e)
	switch {
	case sc != nil && v.point != nil:
		if sameScale(sc, v.point) {
			return false
		}
		c.unitError(span, "E_SCALE_MISMATCH",
			"`%s` holds readings in %s, got a reading in %s; %s", slot, sc.Text(), v.point.Text(), readOnText(v.point, sc))
	case sc != nil && v.zero:
		c.unitError(span, "E_POINT_MISMATCH",
			"`%s` holds readings in %s, got the literal zero, an amount: the zeros of two scales are different places; write the point: `0.0 * %s`",
			slot, sc.Text(), scaleSpell(sc))
	case sc != nil && v.u.IsOne():
		c.unitError(span, "E_UNIT_MISSING",
			"`%s` holds readings in %s, got a plain number; write the scale: `… * %s`", slot, sc.Text(), scaleSpell(sc))
	case sc != nil:
		c.unitError(span, "E_POINT_MISMATCH",
			"`%s` holds readings in %s, got an amount in %s: an amount is not a point; move a point by it: `p + …`",
			slot, sc.Text(), v.u.Text())
	case want.IsOne():
		c.unitError(span, "E_POINT_MISMATCH",
			"`%s` takes a plain number, got a reading in %s; take the reading: `… / %s`", slot, v.point.Text(), scaleSpell(v.point))
	default:
		c.unitError(span, "E_POINT_MISMATCH",
			"`%s` is in %s, got a reading in %s: a point is not an amount; subtract a point from it to get one: `… - p`",
			slot, want.Text(), v.point.Text())
	}
	return true
}

// ruleUnitExpr is the rule-pass entry: the unit of every numeric
// expression is computed once (its operator rules report there), and a
// call's arguments are judged against its parameters.
func (c *checker) ruleUnitExpr(e parse.Expr) {
	switch x := e.(type) {
	case *parse.BinaryExpr, *parse.UnaryExpr, *parse.RangeExpr:
		c.unitOf(e)
	case *parse.CallExpr:
		c.unitOf(x)
		c.ruleUnitArgs(x)
	}
}

// ruleUnitCompound judges `a op= b`, which is `a = a op (b)`
// (R-01-OP_COMPOUND-6): the result is bound to a's slot.
func (c *checker) ruleUnitCompound(st *parse.CompoundAssignStmt) {
	lt := c.cr.TypeOf[st.LHS]
	want, ok := c.slotUnit(lt)
	if !ok {
		return
	}
	a, b := unitKnown(want), c.unitOf(st.RHS)
	if sc := slotScale(lt); sc != nil {
		a = pointOn(sc)
	}
	var v unitInfo
	switch st.Op {
	case scan.PLUS_EQ:
		v = c.unitArith("+=", st.Span, a, b)
	case scan.MINUS_EQ:
		v = c.unitArith("-=", st.Span, a, b)
	case scan.STAR_EQ, scan.SLASH_EQ:
		if a.point != nil || b.point != nil {
			p := a.point
			if p == nil {
				p = b.point
			}
			c.unitError(st.Span, "E_POINT_ARITHMETIC",
				"a point is not multiplied or divided: this is a reading in %s; its reading is `… / %s`, and a difference of two points is an amount in %s",
				p.Text(), scaleSpell(p), p.Unit.orOne().Text())
			return
		}
		if !b.known {
			return
		}
		if st.Op == scan.STAR_EQ {
			v = unitKnown(want.Mul(b.u))
		} else {
			v = unitKnown(want.Div(b.u))
		}
	default:
		return
	}
	if !v.known {
		return
	}
	c.unitBind(st.RHS, v, want, lt)
}

// unitCallee is the function a call's arguments bind to, positionally
// and by name, or nil (a method-form call, whose receiver is not among
// the arguments, is not judged here).
func (c *checker) unitCallee(call *parse.CallExpr) *Symbol {
	var sym *Symbol
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Overload[call]
		if sym == nil {
			if s := c.cr.Refs[fn]; s != nil && len(s.Overloads) == 0 {
				sym = s
			}
		}
	case *parse.MemberExpr:
		if p := c.packageMember(fn); p != nil {
			sym = c.cr.Overload[call]
			if sym == nil && len(p.Overloads) == 0 {
				sym = p
			}
		}
	}
	if sym == nil || sym.Kind != SymFunction || sym.Type == nil || sym.Type.Kind != TkFunc {
		return nil
	}
	return sym
}

// ruleUnitArgs judges each argument of a call against its parameter's
// unit (R-02-UNIT-8), the free form `f(x, y)` and the method form
// `x.f(y)` alike, the receiver being parameter 1. A parameter typed by a
// type parameter takes the unit the arguments bind it to, and each unit
// clause of a generic callee is checked (genericCallUnits,
// R-11-TYPEPARAM-5).
func (c *checker) ruleUnitArgs(call *parse.CallExpr) {
	if c.isMathRound(call) || TryAttrCall(call) != nil || c.unitConversionTarget(call) != nil {
		return // judged by unitOfCall
	}
	if _, _, ok := c.mathFunction(call); ok {
		return // judged by unitOfCall, by the table of R-17-MATH-16
	}
	sym, args, params, _ := c.unitCallArgs(call)
	if sym == nil {
		c.unitCollectionArgs(call)
		return
	}
	c.genericCallUnits(call) // the arguments typed by a type parameter
	for i, pt := range params {
		if pt == nil || mentionsTypeParam(pt) {
			continue
		}
		c.checkUnitBinding(args[i], pt)
	}
}

// unitCollectionArgs judges the element, key and value arguments of the
// universe's collection operations, which have no typed signature
// (universe.go builtinFunctions): `append(xs, v)` and `xs.append(v)` bind v
// to the List's element type, `put(m, k, v)` k and v to the Map's key and
// value types (R-02-UNIT-8).
func (c *checker) unitCollectionArgs(call *parse.CallExpr) {
	var name string
	var recv parse.Expr
	var rest []parse.Expr
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		if len(call.Args) < 2 {
			return
		}
		name, recv = f.Name.Name, call.Args[0].Value
		for _, a := range call.Args[1:] {
			rest = append(rest, a.Value)
		}
	case *parse.MemberExpr:
		if c.packageMember(f) != nil {
			return
		}
		name, recv = f.Member.Name, f.Object
		for _, a := range call.Args {
			rest = append(rest, a.Value)
		}
	default:
		return
	}
	rt := unwrapRef(c.cr.TypeOf[recv])
	if rt == nil || len(rest) == 0 {
		return
	}
	switch rt.Kind {
	case TkSequence:
		elem := seqElementType(rt)
		switch name {
		case "append", "prepend", "contains", "index_of":
			c.checkUnitBinding(rest[0], elem)
		case "insert":
			if len(rest) > 1 {
				c.checkUnitBinding(rest[1], elem) // `insert(xs, i, v)`: the index first
			}
		}
	case TkSet:
		switch name {
		case "add", "remove", "contains":
			c.checkUnitBinding(rest[0], seqElementType(rt))
		}
	case TkCollection:
		key, val := rt.Key, rt.Value
		if key == nil && len(rt.Params) > 0 {
			key = rt.Params[0]
		}
		if val == nil && len(rt.Params) > 1 {
			val = rt.Params[1]
		}
		switch name {
		case "put":
			c.checkUnitBinding(rest[0], key)
			if len(rest) > 1 {
				c.checkUnitBinding(rest[1], val)
			}
		case "get", "contains_key", "remove":
			c.checkUnitBinding(rest[0], key)
		}
	}
}

// unitMethodCallee is the receiver and the function of a method-form call
// `v.f(args)`: the overload the checker picked, else the one function
// named f in scope that takes v first and as many arguments.
func (c *checker) unitMethodCallee(call *parse.CallExpr) (parse.Expr, *Symbol) {
	m, ok := call.Func.(*parse.MemberExpr)
	if !ok || c.packageMember(m) != nil {
		return nil, nil
	}
	if id, ok := m.Object.(*parse.IdentExpr); ok {
		if s := c.cr.Refs[id]; s != nil && (s.Kind == SymType || s.Kind == SymPackage) {
			return nil, nil // `T.f(x)`, `Pkg.f(x)`: no receiver
		}
	}
	usable := func(s *Symbol) bool {
		return s != nil && s.Kind == SymFunction && s.Type != nil && s.Type.Kind == TkFunc &&
			len(s.Type.Params) >= 1
	}
	for _, s := range []*Symbol{c.cr.MethodOverload[call], c.cr.CoreMethodOverload[call], c.cr.ForeignMethods[call]} {
		if usable(s) {
			return m.Object, s
		}
	}
	if c.scope == nil {
		return nil, nil
	}
	recv := c.cr.TypeOf[m.Object]
	if recv == nil || recv.Kind == TkBad {
		return nil, nil
	}
	var found *Symbol
	for _, s := range dedupByDecl(c.scope.LookupAll(m.Member.Name)) {
		if !usable(s) {
			continue
		}
		lo, hi := functionArity(s)
		if n := len(call.Args) + 1; n < lo || (hi >= 0 && n > hi) {
			continue
		}
		if methodArgScore(c, recv, s.Type.Params[0]) == 0 {
			continue
		}
		if found != nil {
			return nil, nil // ambiguous: left to the checker's own resolution
		}
		found = s
	}
	if found == nil {
		return nil, nil
	}
	return m.Object, found
}

// unitConversionTarget is T when call is the conversion `T(x)` to a numeric
// type T, else nil.
func (c *checker) unitConversionTarget(call *parse.CallExpr) *TypeInfo {
	if len(call.Args) != 1 || call.Args[0].Name.Name != "" {
		return nil
	}
	var sym *Symbol
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[fn]
	case *parse.MemberExpr:
		sym = c.packageMember(fn)
	}
	// a type parameter of the body converts too: `T(x)` takes x in T's
	// unit (R-02-CONV-1, R-11-TYPEPARAM-5)
	if sym == nil || sym.Kind != SymType && sym.Kind != SymTypeParam {
		return nil
	}
	if _, ok := c.slotUnit(sym.Type); !ok {
		return nil
	}
	return sym.Type
}

// unitOfCall is the unit of a call's result; a conversion and a rounding
// keep the unit of their operand (R-02-CONV-1).
func (c *checker) unitOfCall(x *parse.CallExpr) unitInfo {
	if v, ok := c.unitOfModularCall(x); ok {
		return v // ahead, nearest, within (R-02-MOD-4, R-02-MOD-5)
	}
	c.modularMinMax(x) // R-02-MOD-5
	if t := c.unitConversionTarget(x); t != nil {
		c.checkUnitBinding(x.Args[0].Value, t)
		return c.unitOfValueType(t)
	}
	if a := TryAttrCall(x); a != nil && len(x.Args) == 1 {
		if t := c.cr.TypeOf[x]; t != nil && t.Kind == TkRef {
			c.noteConvContext(x.Args[0].Value, ctxTry, t.Elem) // `T'try(x to U)`, R-02-UNIT-10
			c.checkUnitBinding(x.Args[0].Value, t.Elem)
			return c.unitOfValueType(t.Elem)
		}
		return unitUnknown
	}
	if c.isMathRound(x) {
		var val, step parse.Expr
		pos := 0
		for _, a := range x.Args {
			switch a.Name.Name {
			case "":
				if pos == 0 {
					val = a.Value
				}
				pos++
			case "x":
				val = a.Value
			case "step":
				step = a.Value
			}
		}
		v := c.unitOf(val)
		if step == nil {
			c.noteConvContext(val, ctxRound, c.roundTargetType(x)) // `round(x to U, …)`, R-02-UNIT-10
		}
		if step != nil {
			w := v
			if w.point != nil {
				w = unitKnown(w.u) // a point is rounded by a step of its scale's unit
			}
			c.unitPair("round", parse.NodeSpan(x), w, c.unitOf(step))
		}
		if t := c.roundTargetType(x); t != nil {
			c.checkUnitBinding(val, t)
			return c.unitOfValueType(t)
		}
		return v
	}
	if v, ok := c.unitOfMathCall(x); ok {
		return v // the unit rules of Math's numeric functions (R-17-MATH-16)
	}
	if gc := c.genericCallUnits(x); gc != nil {
		// a generic result: its type parameters' actual units (R-11-TYPEPARAM-5)
		if len(gc.sym.Type.Returns) == 1 && directTypeParam(gc.sym.Type.Returns[0]) != "" {
			return c.genericResultUnit(gc)
		}
		if t := c.cr.TypeOf[x]; t != nil && !mentionsTypeParam(t) {
			return c.unitOfValueType(t)
		}
		return unitUnknown
	}
	ti := c.cr.TypeOf[x]
	if ti != nil && ti.Unit != nil {
		return c.unitOfValueType(ti)
	}
	if sym := c.unitCallee(x); sym != nil {
		if len(sym.Type.Returns) == 1 && !mentionsTypeParam(sym.Type.Returns[0]) {
			return c.unitOfValueType(sym.Type.Returns[0])
		}
		return unitUnknown
	}
	// a call the checker types without a function symbol (a builtin
	// typed by its operand, a method-form call, a construction): its
	// type, unless that is an untyped number a generic result falls
	// back to
	if ti != nil && isUntypedNumeric(ti) {
		return unitUnknown
	}
	return c.unitOfValueType(ti)
}

// roundTargetType is T of `round(x, to = T, mode = m)`, or nil.
func (c *checker) roundTargetType(x *parse.CallExpr) *TypeInfo {
	toE := roundToArg(x)
	if toE == nil {
		return nil
	}
	var sym *Symbol
	switch te := toE.(type) {
	case *parse.IdentExpr:
		sym = c.cr.Refs[te]
	case *parse.MemberExpr:
		sym = c.packageMember(te)
	}
	if sym == nil || sym.Kind != SymType {
		return nil
	}
	return sym.Type
}
