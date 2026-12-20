package check

import (
	"math/big"
	"strings"

	"bravac/parse"
)

// The unit rules of Math's numeric functions (R-17-MATH-16, design §7.15;
// si_units_plan item 8). The functions are operators in function form:
// the result of a call is an intermediate whose unit the table gives, its
// type and range being the signature's. Math.brava's signatures stay as
// they are for plain numbers (Real64, or a type parameter for abs, min and
// max); a quantity reaches them because the checker judges the arguments
// by this table and not by the parameter's type, which has the unit one.
// Nothing changes below the checker: the unit is erased as any unit is
// (R-02-UNIT-11).
//
// The table is keyed by the function's name once the call has resolved to
// a member of package Math (or to Math.quotient / Math.remainder, which
// have no declaration: the lowerer provides them). A function of another
// package with one of these names is an ordinary function.

// mathFn is one row of the table: the parameters' names, for an argument
// written by name, and the rule that judges the arguments and gives the
// result's unit. a[i] is the argument for params[i], nil where it is
// absent (the type rules report that).
type mathFn struct {
	params []string
	rule   func(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo
}

var mathTable map[string]mathFn

func init() {
	same1 := []string{"x"}
	mathTable = map[string]mathFn{
		"abs":      {same1, mathAbs},
		"floor":    {same1, mathRounding},
		"ceil":     {same1, mathRounding},
		"truncate": {same1, mathRounding},
		"sign":     {same1, mathSign},
		"sqrt":     {same1, mathRoot},
		"cbrt":     {same1, mathRoot},
		"min":      {[]string{"a", "b"}, mathSameUnit},
		"max":      {[]string{"a", "b"}, mathSameUnit},
		"clamp":    {[]string{"x", "low", "high"}, mathSameUnit},
		"fma":      {[]string{"x", "y", "z"}, mathFma},
		"quotient": {[]string{"a", "b"}, mathQuotient},
		"remainder": {[]string{"a", "b"},
			mathQuotient},
		"sin": {same1, mathAngle}, "cos": {same1, mathAngle}, "tan": {same1, mathAngle},
		"asin": {same1, mathPlain}, "acos": {same1, mathPlain}, "atan": {same1, mathPlain},
		"exp": {same1, mathPlain}, "ln": {same1, mathPlain},
		"log2": {same1, mathPlain}, "log10": {same1, mathPlain},
		"power": {[]string{"base", "exponent"}, mathPlain},
		"atan2": {[]string{"y", "x"}, mathAtan2},
	}
}

// mathFunction is the name of the Math function a call names, where it is
// one of the table's, and the argument that is the receiver of a
// method-form call (nil in the free form).
func (c *checker) mathFunction(call *parse.CallExpr) (name string, recv parse.Expr, ok bool) {
	isMath := func(s *Symbol) bool {
		if s == nil || s.Kind != SymFunction {
			return false
		}
		if IsPackageMember(s, "Math") {
			return true
		}
		for _, o := range s.Overloads {
			if IsPackageMember(o, "Math") {
				return true
			}
		}
		return false
	}
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		if _, in := mathTable[fn.Name.Name]; !in {
			return "", nil, false
		}
		if s := c.cr.Overload[call]; s != nil {
			return fn.Name.Name, nil, isMath(s)
		}
		return fn.Name.Name, nil, isMath(c.cr.Refs[fn])
	case *parse.MemberExpr:
		if _, in := mathTable[fn.Member.Name]; !in {
			return "", nil, false
		}
		if obj, isId := fn.Object.(*parse.IdentExpr); isId {
			if p := c.cr.Refs[obj]; p != nil && p.Kind == SymPackage && obj.Name.Name == "Math" {
				return fn.Member.Name, nil, true // `Math.sqrt(x)`, `Math.quotient(a, b)`
			}
		}
		if r, s := c.unitMethodCallee(call); s != nil && isMath(s) {
			return fn.Member.Name, r, true // `area.sqrt()`
		}
	}
	return "", nil, false
}

// mathArgs lays out a call's arguments by parameter, positionally and by
// name, the receiver of a method-form call being the first.
func mathArgs(call *parse.CallExpr, recv parse.Expr, params []string) []parse.Expr {
	out := make([]parse.Expr, len(params))
	pos := 0
	if recv != nil {
		out[0], pos = recv, 1
	}
	for _, a := range call.Args {
		if n := a.Name.Name; n != "" {
			for i, p := range params {
				if p == n {
					out[i] = a.Value
				}
			}
			continue
		}
		if pos < len(out) {
			out[pos] = a.Value
		}
		pos++
	}
	return out
}

// unitOfMathCall judges a call of one of the table's functions and gives
// its result's unit; ok is false where the call is not one of them.
func (c *checker) unitOfMathCall(call *parse.CallExpr) (unitInfo, bool) {
	name, recv, ok := c.mathFunction(call)
	if !ok {
		return unitUnknown, false
	}
	row := mathTable[name]
	return row.rule(c, call, name, mathArgs(call, recv, row.params)), true
}

// mathAmount is the unit of the argument e of a function that takes an
// amount: a point is E_POINT_MISMATCH (a point is an argument of min,
// max, clamp and the rounding functions only). Unknown where it is.
func (c *checker) mathAmount(name string, e parse.Expr) unitInfo {
	v := c.unitOf(e)
	if v.known && v.point != nil {
		c.unitError(UnitWrittenSpan(c.cr, e), "E_POINT_MISMATCH",
			"`%s` takes an amount, and this is a reading in %s; a point is no amount, and a difference of two points is an amount in %s",
			name, v.point.Text(), v.point.Unit.orOne().Text())
		return unitUnknown
	}
	return v
}

// mathAbs: any amount; the unit of x.
func mathAbs(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	if a[0] == nil {
		return unitUnknown
	}
	return c.mathAmount(name, a[0])
}

// mathRounding: an amount or a point; the unit of x, or a point of its
// scale.
func mathRounding(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	if a[0] == nil {
		return unitUnknown
	}
	return c.unitOf(a[0])
}

// mathSign: any amount; a plain number.
func mathSign(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	if a[0] != nil {
		c.mathAmount(name, a[0])
	}
	return unitKnown(nil)
}

// mathRoot: any amount; the unit to the power 1/2 (sqrt) or 1/3 (cbrt).
// A unit that is no square stays a rational power (R-02-UNIT-3).
func mathRoot(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	if a[0] == nil {
		return unitUnknown
	}
	v := c.mathAmount(name, a[0])
	if !v.known {
		return unitUnknown
	}
	if v.zero {
		return v
	}
	root := big.NewRat(1, 2)
	if name == "cbrt" {
		root = big.NewRat(1, 3)
	}
	return unitKnown(v.u.orOne().Pow(root))
}

// mathSameUnit: min, max and clamp, every argument in one unit or every
// argument a point of one scale; the unit of the arguments.
func mathSameUnit(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	var out unitInfo
	first := true
	for _, e := range a {
		if e == nil {
			continue
		}
		v := c.unitOf(e)
		if first {
			out, first = v, false
			continue
		}
		out = c.unitMatch(name, parse.NodeSpan(call), out, v)
	}
	return out
}

// mathFma: `fma(a, b, c)`, c in the unit of a * b; that unit.
func mathFma(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	if a[0] == nil || a[1] == nil || a[2] == nil {
		return unitUnknown
	}
	x, y, z := c.mathAmount(name, a[0]), c.mathAmount(name, a[1]), c.mathAmount(name, a[2])
	if !x.known || !y.known || !z.known {
		return unitUnknown
	}
	return c.unitPair(name, parse.NodeSpan(call), unitKnown(x.u.orOne().Mul(y.u.orOne())), z)
}

// mathQuotient: any two amounts; the quotient of the units (quotient) or
// the unit of the first (remainder).
func mathQuotient(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	if a[0] == nil || a[1] == nil {
		return unitUnknown
	}
	x, y := c.mathAmount(name, a[0]), c.mathAmount(name, a[1])
	if !x.known || !y.known {
		return unitUnknown
	}
	if name == "remainder" {
		return x
	}
	return unitKnown(x.u.orOne().Div(y.u.orOne()))
}

// mathPlain: asin, acos, atan, exp, ln, log2, log10 and power take plain
// numbers (an exponent with a unit left in it is a formula with a term
// missing); the result is a plain number (of radians, for the inverse
// trigonometric functions: `atan2(y, x) * Radian` attaches the unit).
func mathPlain(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	for _, e := range a {
		if e == nil {
			continue
		}
		if v := c.mathAmount(name, e); v.known {
			c.unitBindSlot(e, v, UnitOne(), nil, name)
		}
	}
	return unitKnown(nil)
}

// mathAtan2: `atan2(y, x)`, two amounts of one unit; a plain number of
// radians.
func mathAtan2(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	if a[0] != nil && a[1] != nil {
		y, x := c.mathAmount(name, a[0]), c.mathAmount(name, a[1])
		c.unitPair(name, parse.NodeSpan(call), y, x)
	}
	return unitKnown(nil)
}

// isRadianKey reports whether key identifies the radian: the base unit
// declared as `Radian` in the program or in a package (`Si.Radian`)
// (design §7.9, ruling 1).
func isRadianKey(key string) bool {
	return key == "Radian" || strings.HasSuffix(key, ".Radian")
}

// radianOf is the key of the radian where u is an angle, a unit
// commensurable with it (`rad`, `°`, `rev`).
func radianOf(u *Unit) (string, bool) {
	u = u.orOne()
	if len(u.Dims) != 1 {
		return "", false
	}
	for k, e := range u.Dims {
		if isRadianKey(k) && e.Cmp(big.NewRat(1, 1)) == 0 {
			return k, true
		}
	}
	return "", false
}

// radianUnit is the radian whose key is key, as the program declared it
// where it is in scope (its symbol is the program's), else as the SI
// writes it.
func (c *checker) radianUnit(key string) *Unit {
	if c.scope != nil {
		if sym := c.scope.Lookup("Radian"); isUnitSym(sym) && sym.unit != nil {
			evalUnitSlot(sym)
			if u := sym.unit.unit; u != nil && UnitKey(sym.unit.pkg, sym.Name) == key {
				return u
			}
		}
	}
	name := key
	if i := strings.LastIndex(key, "."); i >= 0 {
		name = key[i+1:]
	}
	return baseUnit(key, name, "rad")
}

// mathAngle: sin, cos and tan take a plain number or an amount in
// radians (the radian is a base unit, so degrees are another unit and
// `sin(heading)` of degrees is E_UNIT_MISMATCH, with the fix `… to
// Radian`); the result is a plain number.
func mathAngle(c *checker, call *parse.CallExpr, name string, a []parse.Expr) unitInfo {
	if a[0] == nil {
		return unitKnown(nil)
	}
	e := a[0]
	v := c.mathAmount(name, e)
	if !v.known || v.zero || v.u.IsOne() {
		return unitKnown(nil)
	}
	span := UnitWrittenSpan(c.cr, e)
	if key, ok := radianOf(v.u); ok {
		rad := c.radianUnit(key)
		if v.u.Same(rad) {
			return unitKnown(nil)
		}
		ratio, _ := UnitRatio(v.u, rad)
		c.unitError(span, "E_UNIT_MISMATCH",
			"`%s` takes a plain number or an angle in %s, got %s (1 %s = %s %s exactly); convert it: `%s(… to %s)`",
			name, rad.Text(), v.u.Text(), v.u.Text(), ratio.String(), rad.Text(), name, rad.Spell())
		return unitKnown(nil)
	}
	if v.u.Commensurable(UnitOne()) {
		c.unitBindSlot(e, v, UnitOne(), nil, name)
		return unitKnown(nil)
	}
	c.unitError(span, "E_DIMENSION_MISMATCH",
		"`%s` takes a plain number or an angle in radians, got a value in %s: they measure different things, and no conversion relates them",
		name, v.u.Text())
	return unitKnown(nil)
}
