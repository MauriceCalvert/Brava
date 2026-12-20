package check

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"strings"

	"bravac/parse"
	"bravac/scan"
)

// Units of measure: conversion `x to U` (si_units_plan item 5;
// R-02-UNIT-9, R-02-UNIT-10).
//
// The resolver records each conversion's unit U (noteToExpr) and, where
// the operand is static (a literal, a named number or quantity, a unit
// name, exact arithmetic of these), its value. Unit erasure then writes:
//
//   - a static operand as the literal of its value in U, judged by that
//     value where it is bound (R-02-NAMEDNUM-4): `7 * Day to Week` is the
//     literal 1, in weeks;
//   - any other operand x as `x * 1`, the `1` a literal marked UnitOne and
//     UnitConv, so the type checker types the conversion as the
//     intermediate the product by the quantity one is (R-02-UNIT-5).
//
// The rule pass gives the conversion the unit U (E_UNIT_CONVERSION where U
// is not commensurable with x's unit) and notes the context it stands in:
// bound to a slot, rounded by `round`, narrowed by `T'try`, or none of
// these. Once every rule has run, finishConversions settles each one on
// its operand's type and its context, and the erased program carries it
// as ordinary arithmetic wherever that is exact:
//
//   - a ratio of one: `x * 1` with UnitConv cleared, which every consumer
//     reads as x (ErasedQuantity): nothing is emitted;
//   - a `digits` operand: `x * c`, c the ratio rounded once to the
//     operand's format, ties to even (R-02-UNIT-10);
//   - an integer operand and an integer ratio k: `x * k`, an exact integer
//     intermediate; a `delta` operand and an integer ratio k outside a
//     binding: `x * k.0`, an exact product of the operand's scale.
//
// The other exact conversions keep the marked literal, and the consumers
// read them through ExactConversionOf: bound to an integer or `delta` slot
// T where s·f/t is an integer K (s the operand's step, t the slot's, f the
// ratio), the conversion is the stored integer of x times K, a value of T
// proven against T like any binding (ExactBind); inside
// `round(x to U, mode)` or `round(x to U, to = T, mode = m)` it is the
// exact product N·A/B rounded once in integers (ExactRound); inside
// `T'try(x to U)` it is NONE off T's grid or range (ExactTry).

// UnitConversion is one `x to U` of the erased program: the node unit
// erasure wrote for it (a static literal, or `x * 1`). A conversion
// between scales, `p to S` (R-02-SCALE-4), has ToScale S and To its unit;
// its erased form is `(x * 1) + 0`, Shift being the sum, whose `0` the
// settling replaces by the offset of the affine map.
type UnitConversion struct {
	To      *Unit
	ToScale *Scale
	Shift   *parse.BinaryExpr
	Span    parse.Span // the conversion as written
	// Static: the operand was static, and the node is the literal of its
	// value in U: Value, nil when that value is irrational.
	Static bool
	Value  *big.Rat
	// set by the rule pass
	From      *Unit  // the operand's unit
	FromScale *Scale // the operand's scale, for a conversion between scales
	Ratio     Mag    // one From is Ratio To
	// Offset: for a conversion between scales, a reading x of FromScale
	// reads x·Ratio + Offset on ToScale (ScaleMap), Offset in To.
	Offset Offset
	bad    bool // a diagnostic was reported
	ctx   convContext
	slot  *TypeInfo // the slot (ctxSlot), `round`'s `to` (ctxRound) or `try`'s T (ctxTry)
	// Exact is the settled exact form, nil where the conversion became
	// ordinary arithmetic.
	Exact *ExactConversion
}

type convContext uint8

const (
	ctxNone convContext = iota
	ctxSlot
	ctxRound
	ctxTry
)

// ExactKind is how a consumer evaluates an exact conversion.
type ExactKind uint8

const (
	// ExactBind: the conversion is a value of Target, the stored integer
	// of X times K (in Target's units).
	ExactBind ExactKind = iota + 1
	// ExactRound: inside `round`, the conversion stands for its operand X;
	// the rounding computes N·A / B in Target's units (or as an integer
	// when Target is nil) under the call's mode.
	ExactRound
	// ExactTry: inside `T'try`, the conversion stands for its operand X;
	// the narrowing is N·A / B in T's units when B divides N·A and the
	// result lies in T's range, else NONE.
	ExactTry
)

// ExactConversion is the settled form of a conversion of an exact
// (integer or `delta`) operand X of type Src, N its stored integer (the
// value itself for an integer type, the count of steps for a `delta`).
// The converted value in the units of Target (whole numbers where Target
// is nil or an integer type) is (N·A + C)/B, B > 0; for ExactBind B is 1
// and K is A. C is zero for a conversion between units and the offset of
// the affine map for one between scales (R-02-SCALE-4).
type ExactConversion struct {
	Kind   ExactKind
	X      parse.Expr
	Src    *TypeInfo
	Target *TypeInfo
	A, B   *big.Int
	K      *big.Int
	C      *big.Int
}

// Offset is C, never nil.
func (cv *ExactConversion) Offset() *big.Int {
	if cv.C == nil {
		return new(big.Int)
	}
	return cv.C
}

// ExactConversionOf is e's exact conversion, or nil when e is not one
// (the consumers' one entry, the pattern of ErasedQuantity). A conversion
// between scales is read through its sum with the unused `0`.
func ExactConversionOf(cr *CheckResult, e parse.Expr) *ExactConversion {
	if cr == nil || cr.UnitConversions == nil {
		return nil
	}
	if x, ok := e.(*parse.BinaryExpr); ok && x.Op == scan.PLUS {
		if zero, ok := x.Right.(*parse.IntLiteral); ok && zero.UnitShift && !zero.UnitConv {
			e = x.Left
		}
	}
	if cv := cr.UnitConversions[e]; cv != nil {
		return cv.Exact
	}
	return nil
}

// toInfo is what the resolver records of one `x to U`.
type toInfo struct {
	unit    *Unit
	bad     bool
	static  bool
	value   unitValue
	intOnly bool // the static operand is written with integer literals only
	// a conversion between scales (R-02-SCALE-4): the target, and the
	// static operand as a point
	scale *Scale
	point staticPoint
}

// staticPoint is a static point: the reading Reading on Scale.
type staticPoint struct {
	Scale   *Scale
	Reading Offset
}

// cv texts: the target and the source as a diagnostic names them
func (cv *UnitConversion) toSpell() string {
	if cv.ToScale != nil {
		return scaleSpell(cv.ToScale)
	}
	return cv.To.Spell()
}

func (cv *UnitConversion) toText() string {
	if cv.ToScale != nil {
		return cv.ToScale.Text()
	}
	return cv.To.Text()
}

func (cv *UnitConversion) fromText() string {
	if cv.FromScale != nil {
		return cv.FromScale.Text()
	}
	return cv.From.Text()
}

// noteToExpr records the unit of `x to U` and, for a static x, its value
// (R-02-UNIT-9); a scale after `to` is noteToScale's (R-02-SCALE-4).
func (r *resolver) noteToExpr(x *parse.ToExpr) {
	if r.toInfos == nil {
		r.toInfos = map[*parse.ToExpr]*toInfo{}
	}
	info := &toInfo{}
	r.toInfos[x] = info
	if x.Unit != nil && x.Unit.Op == parse.UnitName {
		if sym := lookupUnitPath(r.scope, x.Unit.Name); isScaleSym(sym) {
			r.noteToScale(x, info, sym) // R-02-SCALE-4
			return
		}
	}
	if scaleNamed(x.Unit, r.scope) {
		r.errorf(x.Unit.Span, "E_TYPE",
			"`to %s`: a scale stands after `to` alone, `… to S`; a unit expression is made of units (R-02-SCALE-4, R-02-UNIT-4)", x.Unit.String())
		info.bad = true
		return
	}
	n0 := len(r.diags)
	r.checkUnitExprNames(x.Unit, false, "the unit of `to`")
	if len(r.diags) != n0 {
		info.bad = true
		return
	}
	v, err := evalUnitDef(x.Unit, r.scope, true, 0)
	if err != nil {
		if !err.silent {
			r.errorf(x.Unit.Span, "E_UNIT_DECL", "%s", err.at(x.Unit.Span, "the unit of `to`").msg)
		}
		info.bad = true
		return
	}
	info.unit = v.u
	if sv, err := evalUnitStatic(x.X, r.scope, 0); err == nil {
		info.static, info.value = true, sv
		info.intOnly = intOnlyStatic(x.X, r.scope, 0)
	}
}

// noteToScale records `x to S`, S the scale sym names (R-02-SCALE-4): a
// static point operand is read on S here; a static amount is
// E_POINT_MISMATCH.
func (r *resolver) noteToScale(x *parse.ToExpr, info *toInfo, sym *Symbol) {
	info.scale = ScaleOfSymbol(sym)
	if info.scale == nil {
		info.bad = true // the scale's declaration says why
		return
	}
	info.unit = info.scale.Unit
	if p, ok := staticPointValue(x.X, r.scope, 0); ok {
		info.static, info.point = true, p
		info.intOnly = intOnlyStatic(x.X, r.scope, 0)
		return
	}
	if v, err := evalUnitStatic(x.X, r.scope, 0); err == nil {
		what := "a plain number"
		if !v.u.orOne().IsOne() {
			what = "an amount in " + v.u.Text()
		}
		r.errorf(x.Span, "E_POINT_MISMATCH", "%s", pointTargetText(info.scale, what, v.u))
		info.bad = true
	}
}

// pointTargetText is the diagnostic of `x to S` for an x that is not a
// point, what describing it, u its unit.
func pointTargetText(sc *Scale, what string, u *Unit) string {
	if u.orOne().IsOne() {
		return fmt.Sprintf("`to %s` reads a point on another scale, and this is %s: write the scale it reads on, `… * S`",
			scaleSpell(sc), what)
	}
	return fmt.Sprintf("`to %s` reads a point on another scale, and this is %s: an amount converts to a unit, `… to %s`",
		scaleSpell(sc), what, sc.Unit.orOne().Spell())
}

// staticPointValue is the value of a static point (R-02-SCALE-2): `n * S`
// for a static plain n, a named point, or a point plus or minus a static
// amount in the scale's unit; ok is false where e is none of these.
func staticPointValue(e parse.Expr, scope *Scope, depth int) (staticPoint, bool) {
	if e == nil || depth > maxUnitDepth {
		return staticPoint{}, false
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
	named := func(sym *Symbol) (staticPoint, bool) {
		if namedNumberDecl(sym) == nil {
			return staticPoint{}, false
		}
		return staticPointValue(namedNumberInit(sym), homeOf(sym), depth+1)
	}
	// amount is the static amount d in the steps of sc
	amount := func(d parse.Expr, sc *Scale) (Offset, bool) {
		v, err := evalUnitStatic(d, scope, depth)
		if err != nil {
			return nil, false
		}
		if v.sign == 0 {
			return nil, true
		}
		su := sc.Unit.orOne()
		if !v.u.orOne().Commensurable(su) {
			return nil, false
		}
		return offsetOf(v.sign, v.u.orOne().Mag.Div(su.Mag)), true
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
			sc := scaleName(x.Right)
			if sc == nil {
				return staticPoint{}, false
			}
			n, err := evalUnitStatic(x.Left, scope, depth)
			if err != nil || !n.u.orOne().IsOne() && len(n.u.orOne().Dims) != 0 {
				return staticPoint{}, false
			}
			return staticPoint{Scale: sc, Reading: offsetOf(n.sign, n.u.orOne().Mag)}, true
		case scan.PLUS, scan.MINUS:
			p, ok := staticPointValue(x.Left, scope, depth)
			d := x.Right
			if !ok && x.Op == scan.PLUS {
				p, ok = staticPointValue(x.Right, scope, depth)
				d = x.Left
			}
			if !ok {
				return staticPoint{}, false
			}
			off, ok := amount(d, p.Scale)
			if !ok {
				return staticPoint{}, false
			}
			if x.Op == scan.MINUS {
				off = off.Neg()
			}
			return staticPoint{Scale: p.Scale, Reading: p.Reading.Add(off)}, true
		}
	}
	return staticPoint{}, false
}

// offsetBigFloat is o to prec binary digits.
func offsetBigFloat(o Offset, prec uint) *big.Float {
	sum := new(big.Float).SetPrec(prec)
	for _, t := range o {
		term := magBigFloat(t.Irr, prec)
		term.Mul(term, new(big.Float).SetPrec(prec).SetRat(t.Coef))
		sum.Add(sum, term)
	}
	return sum
}

// scaleNamed reports whether the unit expression u names a scale.
func scaleNamed(u *parse.UnitExpr, scope *Scope) bool {
	if u == nil {
		return false
	}
	switch u.Op {
	case parse.UnitName:
		return isScaleSym(lookupUnitPath(scope, u.Name))
	case parse.UnitMul, parse.UnitDiv:
		return scaleNamed(u.Left, scope) || scaleNamed(u.Right, scope)
	case parse.UnitPow, parse.UnitNeg:
		return scaleNamed(u.Left, scope)
	}
	return false
}

// intOnlyStatic reports whether the static expression e is written with
// integer literals only, its named numbers included.
func intOnlyStatic(e parse.Expr, scope *Scope, depth int) bool {
	if depth > maxUnitDepth {
		return false
	}
	ok := true
	parse.Walk(e, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.RealLiteral:
			ok = false
		case *parse.IdentExpr:
			if sym := scope.Lookup(x.Name.Name); namedNumberDecl(sym) != nil {
				if !intOnlyStatic(namedNumberInit(sym), homeOf(sym), depth+1) {
					ok = false
				}
			}
		case *parse.BinaryExpr:
			if x.Op == scan.SLASH {
				ok = false
			}
		}
	})
	return ok
}

// eraseTo is the erased form of `x to U`, x already erased.
func (ue *unitEraser) eraseTo(x *parse.ToExpr) parse.Expr {
	r := ue.r
	info := r.toInfos[x]
	if info != nil && info.bad && info.scale != nil {
		// reported where it is written; a point of the target stands in
		return ue.pointFactor(literalOf(new(big.Rat), false, x.Span), FactorPoint, info.scale, x.Span, x.Parenthesised)
	}
	if info == nil || info.bad {
		return x.X // reported where it is written
	}
	if r.cr.UnitConversions == nil {
		r.cr.UnitConversions = map[parse.Expr]*UnitConversion{}
	}
	if info.scale != nil {
		return ue.eraseToScale(x, info) // R-02-SCALE-4
	}
	if info.static {
		return ue.staticTo(x, info)
	}
	bin := &parse.BinaryExpr{Span: x.Span, Op: scan.STAR, Left: x.X,
		Right:         &parse.IntLiteral{Span: x.Unit.Span, Text: "1", UnitOne: true, UnitConv: true},
		Parenthesised: x.Parenthesised}
	ue.ops[bin] = nil
	r.cr.UnitConversions[bin] = &UnitConversion{To: info.unit, Span: x.Span}
	return bin
}

// eraseToScale is the erased form of `p to S` (R-02-SCALE-4): a static
// point becomes the literal of its reading on S, a point of S; any other
// operand x becomes `(x * 1) + 0`, the `1` and the `0` settled once x's
// scale and type are known (finishPointConversion).
func (ue *unitEraser) eraseToScale(x *parse.ToExpr, info *toInfo) parse.Expr {
	r := ue.r
	if info.static {
		p := info.point
		if !p.Scale.Related(info.scale) {
			r.errorf(x.Span, "E_SCALE_MISMATCH",
				"`to %s`: the value is a reading in %s; %s",
				scaleSpell(info.scale), p.Scale.Text(), readOnText(p.Scale, info.scale))
			return ue.pointFactor(literalOf(new(big.Rat), info.intOnly, x.Span), FactorPoint, info.scale, x.Span, x.Parenthesised)
		}
		m, _ := ScaleMap(p.Scale, info.scale)
		val := p.Reading.Times(m.Factor).Add(m.Offset)
		cv := &UnitConversion{To: info.unit, ToScale: info.scale, Span: x.Span, Static: true,
			From: p.Scale.Unit.orOne(), FromScale: p.Scale, Ratio: m.Factor, Offset: m.Offset}
		var lit parse.Expr
		if q, ok := val.Rat(); ok {
			cv.Value = q
			lit = literalOf(q, info.intOnly, x.Span)
		} else {
			lit = floatLiteral(offsetBigFloat(val, 256), x.Span)
		}
		n := ue.pointFactor(lit, FactorPoint, info.scale, x.Span, x.Parenthesised)
		r.cr.UnitConversions[n] = cv
		return n
	}
	conv := &parse.BinaryExpr{Span: x.Span, Op: scan.STAR, Left: x.X,
		Right: &parse.IntLiteral{Span: x.Unit.Span, Text: "1", UnitOne: true, UnitConv: true}}
	shift := &parse.BinaryExpr{Span: x.Span, Op: scan.PLUS, Left: conv,
		Right:         &parse.IntLiteral{Span: x.Unit.Span, Text: "0", UnitOne: true, UnitConv: true, UnitShift: true},
		Parenthesised: x.Parenthesised}
	ue.ops[conv], ue.ops[shift] = nil, nil
	r.cr.UnitConversions[conv] = &UnitConversion{To: info.unit, ToScale: info.scale, Shift: shift, Span: x.Span}
	return shift
}

// staticTo is the literal of a static operand's value in U, a quantity of
// U (R-02-UNIT-10: a static operand is judged by its own value).
func (ue *unitEraser) staticTo(x *parse.ToExpr, info *toInfo) parse.Expr {
	r := ue.r
	sv := info.value
	from := sv.u.orOne()
	if !from.Commensurable(info.unit) {
		reportIncommensurable(func(code, format string, args ...any) { r.errorf(x.Span, code, format, args...) }, from, info.unit)
		// a placeholder quantity of U, so that the one mistake is reported once
		return ue.scale(literalOf(new(big.Rat), info.intOnly, x.Span), info.unit, x.Span, false)
	}
	cv := &UnitConversion{To: info.unit, Span: x.Span, Static: true, From: from}
	cv.Ratio, _ = UnitRatio(from, info.unit)
	var lit parse.Expr
	if q, ok := cv.Ratio.Rat(); ok {
		if sv.sign < 0 {
			q.Neg(q)
		}
		if sv.sign == 0 {
			q = new(big.Rat)
		}
		cv.Value = q
		lit = literalOf(q, info.intOnly, x.Span)
	} else {
		v := magBigFloat(cv.Ratio, 256)
		if sv.sign < 0 {
			v.Neg(v)
		}
		lit = floatLiteral(v, x.Span)
	}
	n := ue.scale(lit, info.unit, x.Span, false)
	r.cr.UnitConversions[n] = cv
	return n
}

// literalOf is the literal of q: an integer literal where q is whole and
// written so, a real literal with its exact decimals where they end, else
// one with 30 significant digits; negated when q is negative.
func literalOf(q *big.Rat, intOnly bool, span parse.Span) parse.Expr {
	abs := new(big.Rat).Abs(q)
	var lit parse.Expr
	switch text, ok := decimalText(abs); {
	case ok && intOnly && abs.IsInt():
		lit = &parse.IntLiteral{Span: span, Text: abs.Num().String()}
	case ok:
		lit = &parse.RealLiteral{Span: span, Text: text}
	default:
		return floatLiteral(new(big.Float).SetPrec(256).SetRat(q), span)
	}
	if q.Sign() < 0 {
		return &parse.UnaryExpr{Span: span, Op: scan.MINUS, X: lit}
	}
	return lit
}

// floatLiteral is a real literal of v with 30 significant digits.
func floatLiteral(v *big.Float, span parse.Span) parse.Expr {
	neg := v.Sign() < 0
	a := new(big.Float).Abs(v)
	places := 30
	if f, _ := a.Float64(); f > 0 {
		places = 30 - int(math.Floor(math.Log10(f))) - 1
	}
	if places < 1 {
		places = 1
	}
	text := strings.TrimRight(a.Text('f', places), "0")
	if strings.HasSuffix(text, ".") {
		text += "0"
	}
	var lit parse.Expr = &parse.RealLiteral{Span: span, Text: text}
	if neg {
		lit = &parse.UnaryExpr{Span: span, Op: scan.MINUS, X: lit}
	}
	return lit
}

// decimalText is q ≥ 0 in decimal notation with at least one decimal,
// ok when its expansion ends.
func decimalText(q *big.Rat) (string, bool) {
	d := new(big.Int).Set(q.Denom())
	places := 0
	for _, p := range []int64{2, 5} {
		for new(big.Int).Rem(d, big.NewInt(p)).Sign() == 0 {
			d.Div(d, big.NewInt(p))
		}
	}
	if d.Cmp(big.NewInt(1)) != 0 {
		return "", false
	}
	for {
		s := new(big.Rat).Mul(q, new(big.Rat).SetInt(pow10(places)))
		if s.IsInt() {
			break
		}
		places++
	}
	if places == 0 {
		places = 1
	}
	return q.FloatString(places), true
}

func pow10(k int) *big.Int {
	return new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(k)), nil)
}

// piDigits is π to 80 significant digits.
const piDigits = "3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986"

// magBigFloat is m to prec binary digits: exact for a rational magnitude
// up to the final rounding, π and square roots computed to that
// precision, and any other root through the double approximation.
func magBigFloat(m Mag, prec uint) *big.Float {
	if q, ok := m.Rat(); ok {
		return new(big.Float).SetPrec(prec).SetRat(q)
	}
	out := new(big.Float).SetPrec(prec).SetInt64(1)
	for _, f := range m.fs {
		var base *big.Float
		if f.base == nil {
			base, _, _ = big.ParseFloat(piDigits, 10, prec, big.ToNearestEven)
		} else {
			base = new(big.Float).SetPrec(prec).SetInt(f.base)
		}
		num, den := f.exp.Num().Int64(), f.exp.Denom().Int64()
		switch den {
		case 1:
		case 2:
			base = new(big.Float).SetPrec(prec).Sqrt(base)
		default:
			b, _ := base.Float64()
			base = new(big.Float).SetPrec(prec).SetFloat64(math.Pow(b, 1/float64(den)))
		}
		p := new(big.Float).SetPrec(prec).SetInt64(1)
		for i := int64(0); i < abs64(num); i++ {
			p.Mul(p, base)
		}
		if num < 0 {
			out.Quo(out, p)
		} else {
			out.Mul(out, p)
		}
	}
	return out
}

func abs64(n int64) int64 {
	if n < 0 {
		return -n
	}
	return n
}

// RoundedFactor is the ratio m rounded once to the binary format of a
// `digits` type (binary32 when single), ties to even (R-02-UNIT-10), as
// the text of a real literal that denotes that value exactly.
func RoundedFactor(m Mag, single bool) string {
	return roundedFloatText(magBigFloat(m, 256), single)
}

// reportIncommensurable reports a conversion between units that measure
// different things (R-02-UNIT-9).
func reportIncommensurable(report func(code, format string, args ...any), from, to *Unit) {
	in := "in " + from.Text()
	if from.IsOne() {
		in = "a plain number"
	}
	report("E_UNIT_CONVERSION",
		"`to %s`: the value is %s, and %s measures something else: no conversion relates %s and %s (R-02-UNIT-9)",
		to.Spell(), in, to.Text(), from.Text(), to.Text())
}

// unitOfConversion is the unit of the erased conversion x, `X * 1`
// (R-02-UNIT-9): U, where U is commensurable with X's unit.
func (c *checker) unitOfConversion(x *parse.BinaryExpr, cv *UnitConversion) unitInfo {
	a := c.unitOf(x.Left)
	if cv.ToScale != nil {
		v := c.unitOfPointConversion(cv, a) // R-02-SCALE-4
		if cv.ToScale.Modular() && !cv.bad && v.known {
			// the reading is reduced into the residues of the target (R-02-MOD-6)
			c.noteModular(x, ModConvert, cv.ToScale, cv.Span)
			if cv.Shift != nil {
				c.noteModular(cv.Shift, ModConvert, cv.ToScale, cv.Span)
			}
		}
		return v
	}
	if !a.known || cv.bad {
		return unitKnown(cv.To)
	}
	if a.point != nil {
		cv.bad = true
		c.unitError(cv.Span, "E_POINT_MISMATCH",
			"`to %s` converts an amount, and this is a reading in %s: read it on another scale, `… to S`, or take a difference first, `(… - p) to %s`",
			cv.toSpell(), a.point.Text(), cv.toSpell())
		return unitKnown(cv.To)
	}
	from := a.u.orOne()
	if !from.Commensurable(cv.To) {
		cv.bad = true
		reportIncommensurable(func(code, format string, args ...any) { c.unitError(cv.Span, code, format, args...) }, from, cv.To)
		return unitKnown(cv.To)
	}
	cv.From = from
	cv.Ratio, _ = UnitRatio(from, cv.To)
	return unitKnown(cv.To)
}

// unitOfPointConversion is the unit of `p to S`, a point of S, where p, of
// unit a, is a point of a scale related to S (R-02-SCALE-4).
func (c *checker) unitOfPointConversion(cv *UnitConversion, a unitInfo) unitInfo {
	out := pointOn(cv.ToScale)
	if !a.known || cv.bad {
		return out
	}
	if a.point == nil {
		cv.bad = true
		c.unitError(cv.Span, "E_POINT_MISMATCH", "%s", pointTargetText(cv.ToScale, amountText(a), a.u))
		return out
	}
	m, ok := ScaleMap(a.point, cv.ToScale)
	if !ok {
		cv.bad = true
		c.unitError(cv.Span, "E_SCALE_MISMATCH",
			"`to %s`: the value is a reading in %s; %s",
			scaleSpell(cv.ToScale), a.point.Text(), readOnText(a.point, cv.ToScale))
		return out
	}
	cv.From, cv.FromScale, cv.Ratio, cv.Offset = a.point.Unit.orOne(), a.point, m.Factor, m.Offset
	return out
}

// noteConvContext records the context of e when it is a conversion: the
// first one met is its own (a `round` or `try` notes before the binding
// of its operand to `to = T`).
func (c *checker) noteConvContext(e parse.Expr, ctx convContext, slot *TypeInfo) {
	if x, ok := e.(*parse.BinaryExpr); ok && x.Op == scan.PLUS {
		if zero, ok := x.Right.(*parse.IntLiteral); ok && zero.UnitShift {
			e = x.Left // `p to S`: the conversion under its offset (R-02-SCALE-4)
		}
	}
	cv := c.cr.UnitConversions[e]
	if cv == nil || cv.Static || cv.ctx != ctxNone {
		return
	}
	cv.ctx, cv.slot = ctx, unwrapRef(slot)
}

// stepOf is the step of an exact type: one for an integer type, 10^-k for
// a `delta` type of scale k; ok is false for any other type.
func stepOf(ti *TypeInfo) (*big.Rat, bool) {
	ti = unwrapRef(ti)
	if ti == nil {
		return nil, false
	}
	switch ti.Kind {
	case TkIntegral, TkCountable, TkRange, TkByte:
		return big.NewRat(1, 1), true
	case TkDecimal:
		return new(big.Rat).SetFrac(big.NewInt(1), pow10(ti.DecScale)), true
	}
	return nil, false
}

// storedBounds is the range of an exact type's stored integers.
func storedBounds(ti *TypeInfo) (lo, hi *big.Int) {
	switch {
	case ti.Kind == TkDecimal:
		return ti.DecimalUnits()
	case IsWide(ti):
		return WideBounds(ti)
	case ti.Kind == TkRange, ti.Kind == TkByte:
		return big.NewInt(ti.Low), big.NewInt(ti.High)
	}
	return big.NewInt(math.MinInt64), big.NewInt(math.MaxInt64)
}

// fitsBits reports whether |lo|·m and |hi|·m stay below 2^bits.
func fitsBits(lo, hi, m *big.Int, bits uint) bool {
	limit := new(big.Int).Lsh(big.NewInt(1), bits)
	for _, v := range []*big.Int{lo, hi} {
		p := new(big.Int).Mul(new(big.Int).Abs(v), new(big.Int).Abs(m))
		if p.Cmp(limit) >= 0 {
			return false
		}
	}
	return true
}

// finishConversions settles every conversion of the unit (see above).
func (c *checker) finishConversions() {
	var bins []*parse.BinaryExpr
	for e, cv := range c.cr.UnitConversions {
		if cv.Static {
			continue
		}
		if b, ok := e.(*parse.BinaryExpr); ok {
			bins = append(bins, b)
		}
	}
	sort.Slice(bins, func(i, j int) bool { return bins[i].Span.Start < bins[j].Span.Start })
	for _, b := range bins {
		c.finishConversion(b, c.cr.UnitConversions[b])
	}
}

func (c *checker) finishConversion(x *parse.BinaryExpr, cv *UnitConversion) {
	if cv.From == nil && !cv.bad {
		c.unitOf(x)
	}
	one, _ := x.Right.(*parse.IntLiteral)
	if cv.bad || cv.From == nil || one == nil {
		return // reported, or no unit known for the operand (a type parameter's: item 7)
	}
	if cv.ToScale != nil {
		c.finishPointConversion(x, cv, one)
		return
	}
	if cv.Ratio.IsOne() {
		one.UnitConv = false // the same unit: `x * 1` is x, nothing is emitted
		return
	}
	src := unwrapRef(c.cr.TypeOf[x.Left])
	if src == nil {
		return
	}
	if src.Kind == TkReal {
		// one multiplication by the ratio rounded to the operand's format
		lit := &parse.RealLiteral{Span: one.Span, Text: RoundedFactor(cv.Ratio, IsSingle(src))}
		c.cr.TypeOf[lit] = src
		x.Right = lit
		return
	}
	s, ok := stepOf(src)
	if !ok {
		return // not numeric: the type rules report it
	}
	if !cv.Ratio.Rational() {
		c.unitError(cv.Span, "E_UNIT_CONVERSION_IRRATIONAL",
			"`to %s`: 1 %s = %s %s, an irrational ratio, and `%s` is exact: no exact value has that product; convert a value of a digits type and round it from there (R-02-UNIT-10)",
			cv.toSpell(), cv.fromText(), cv.Ratio.String(), cv.toText(), c.bindTypeName(src))
		return
	}
	f, _ := cv.Ratio.Rat()
	sf := new(big.Rat).Mul(s, f) // the value of one stored unit of x
	switch cv.ctx {
	case ctxSlot, ctxRound, ctxTry:
		dst := cv.slot
		if dst != nil && dst.Kind == TkReal {
			c.unitError(cv.Span, "E_CONVERSION_INEXACT",
				"`%s` is a digits type, and `to %s` of the exact `%s` is exact: the binding would round it unnamed; convert a value of a digits type, `%s(…) to %s` (R-02-UNIT-10, R-02-CONV-7)",
				c.bindTypeName(dst), cv.toSpell(), c.bindTypeName(src), c.bindTypeName(dst), cv.toSpell())
			return
		}
		if cv.ctx != ctxSlot {
			c.roundOrTry(x, cv, src, dst, sf)
			return
		}
		t, ok := stepOf(dst)
		if !ok {
			return
		}
		k := new(big.Rat).Quo(sf, t)
		if !k.IsInt() {
			c.reportOffGrid(cv, src, dst, sf, t)
			return
		}
		c.exactForm(x, cv, src, dst, ExactBind, k.Num(), big.NewInt(1), nil)
	default:
		if !f.IsInt() {
			c.unitError(cv.Span, "E_CONVERSION_INEXACT",
				"`to %s` of the exact `%s` gives multiples of %s %s, which no grid holds here: bind it to an integer or delta slot whose step divides that, or name the rounding, `round(… to %s, mode)` (R-02-UNIT-10)",
				cv.toSpell(), c.bindTypeName(src), ExactNumberText(sf), cv.toText(), cv.toSpell())
			return
		}
		lo, hi := storedBounds(src)
		if !fitsBits(lo, hi, f.Num(), 127) {
			c.ceiling(cv)
			return
		}
		text := f.Num().String()
		var lit parse.Expr = &parse.IntLiteral{Span: one.Span, Text: text}
		if src.Kind == TkDecimal {
			lit = &parse.RealLiteral{Span: one.Span, Text: text + ".0"}
		}
		c.cr.TypeOf[lit] = c.cr.TypeOf[one]
		x.Right = lit
	}
}

// roundOrTry settles the conversion `round` or `T'try` takes (R-02-UNIT-10).
func (c *checker) roundOrTry(x *parse.BinaryExpr, cv *UnitConversion, src, dst *TypeInfo, sf *big.Rat) {
	t := big.NewRat(1, 1)
	if dst != nil {
		if ts, ok := stepOf(dst); ok {
			t = ts
		}
	}
	q := new(big.Rat).Quo(sf, t)
	kind := ExactRound
	if cv.ctx == ctxTry {
		kind = ExactTry
	}
	c.exactForm(x, cv, src, dst, kind, q.Num(), q.Denom(), nil)
}

// exactForm settles an exact conversion on (N·a + k)/b, k nil for zero.
func (c *checker) exactForm(x *parse.BinaryExpr, cv *UnitConversion, src, dst *TypeInfo, kind ExactKind, a, b, k *big.Int) {
	if k == nil {
		k = new(big.Int)
	}
	lo, hi := storedBounds(src)
	bits := uint(127)
	if kind != ExactBind {
		bits = 255
	}
	if !fitsAffine(lo, hi, a, k, bits) {
		c.ceiling(cv)
		return
	}
	if kind == ExactBind && src.Kind != TkDecimal && dst != nil && dst.Kind != TkDecimal {
		// an integer to an integer slot: the exact integer intermediate
		// `x * k` (`x * k + c` between scales), proven against the slot
		// like any other
		lit := &parse.IntLiteral{Span: x.Right.(*parse.IntLiteral).Span, Text: a.String()}
		c.cr.TypeOf[lit] = c.cr.TypeOf[x.Right]
		x.Right = lit
		c.settleShift(cv, k, false)
		return
	}
	cv.Exact = &ExactConversion{Kind: kind, X: x.Left, Src: src, Target: dst, A: a, B: b, C: k}
	c.settleShift(cv, nil, false)
	if kind == ExactBind {
		cv.Exact.K = a
		c.cr.TypeOf[x] = dst // a value of the slot's type, checked against it where it is bound
		if cv.Shift != nil {
			c.cr.TypeOf[cv.Shift] = dst
		}
	}
}

// fitsAffine reports whether |lo|·a + |k| and |hi|·a + |k| stay below
// 2^bits.
func fitsAffine(lo, hi, a, k *big.Int, bits uint) bool {
	limit := new(big.Int).Lsh(big.NewInt(1), bits)
	for _, v := range []*big.Int{lo, hi} {
		p := new(big.Int).Mul(new(big.Int).Abs(v), new(big.Int).Abs(a))
		p.Add(p, new(big.Int).Abs(k))
		if p.Cmp(limit) >= 0 {
			return false
		}
	}
	return true
}

// settleShift settles the offset of a conversion between scales, the `0`
// of its sum `c + 0`: k nil or zero leaves the `0` standing for nothing
// (the sum reads as c, ErasedQuantity); otherwise the sum adds the
// literal |k| (subtracts, for a negative k), a real literal where real.
func (c *checker) settleShift(cv *UnitConversion, k *big.Int, real bool) {
	if cv.Shift == nil {
		return
	}
	zero, _ := cv.Shift.Right.(*parse.IntLiteral)
	if zero == nil {
		return
	}
	if k == nil || k.Sign() == 0 {
		zero.UnitConv = false
		return
	}
	text := new(big.Int).Abs(k).String()
	var lit parse.Expr = &parse.IntLiteral{Span: zero.Span, Text: text}
	if real {
		lit = &parse.RealLiteral{Span: zero.Span, Text: text + ".0"}
	}
	c.setShift(cv, lit, k.Sign() < 0)
}

// setShift makes the offset of a conversion between scales the literal
// lit, subtracted when neg.
func (c *checker) setShift(cv *UnitConversion, lit parse.Expr, neg bool) {
	zero := cv.Shift.Right
	if t := c.cr.TypeOf[zero]; t != nil {
		c.cr.TypeOf[lit] = t
	}
	cv.Shift.Right = lit
	if neg {
		cv.Shift.Op = scan.MINUS
	}
}

// finishPointConversion settles `p to S` (R-02-SCALE-4) on the affine map
// x·f + o, f the ratio of the units and o the offset in S's unit, with
// the exactness of R-02-UNIT-10, the offset included: a `digits` operand
// multiplies by f and adds o, each rounded once to its format; an exact
// operand lands on the slot's grid where s·f/t and o/t are integers (s, t
// the steps), and is otherwise rounded or narrowed by name as a
// conversion between units is.
func (c *checker) finishPointConversion(x *parse.BinaryExpr, cv *UnitConversion, one *parse.IntLiteral) {
	src := unwrapRef(c.cr.TypeOf[x.Left])
	if src == nil {
		return
	}
	if cv.Ratio.IsOne() && len(cv.Offset) == 0 {
		one.UnitConv = false // the same readings: nothing is emitted
		c.settleShift(cv, nil, false)
		return
	}
	if src.Kind == TkReal {
		single := IsSingle(src)
		if cv.Ratio.IsOne() {
			one.UnitConv = false
		} else {
			lit := &parse.RealLiteral{Span: one.Span, Text: RoundedFactor(cv.Ratio, single)}
			c.cr.TypeOf[lit] = src
			x.Right = lit
		}
		if len(cv.Offset) == 0 {
			c.settleShift(cv, nil, false)
			return
		}
		v := offsetBigFloat(cv.Offset, 256)
		neg := v.Sign() < 0
		v.Abs(v)
		lit := &parse.RealLiteral{Span: cv.Shift.Right.(*parse.IntLiteral).Span, Text: roundedFloatText(v, single)}
		c.cr.TypeOf[lit] = src
		cv.Shift.Right = lit
		if neg {
			cv.Shift.Op = scan.MINUS
		}
		return
	}
	s, ok := stepOf(src)
	if !ok {
		return // not numeric: the type rules report it
	}
	if !cv.Ratio.Rational() {
		c.unitError(cv.Span, "E_UNIT_CONVERSION_IRRATIONAL",
			"`to %s`: 1 %s = %s %s, an irrational ratio, and `%s` is exact: no exact value has that product; convert a value of a digits type and round it from there (R-02-UNIT-10, R-02-SCALE-4)",
			cv.toSpell(), cv.From.Text(), cv.Ratio.String(), cv.To.Text(), c.bindTypeName(src))
		return
	}
	o, ok := cv.Offset.Rat()
	if !ok {
		c.unitError(cv.Span, "E_UNIT_CONVERSION_IRRATIONAL",
			"`to %s`: the zero of %s reads an irrational number on %s, and `%s` is exact: no exact value is equal to it; convert a value of a digits type and round it from there (R-02-UNIT-10, R-02-SCALE-4)",
			cv.toSpell(), cv.FromScale.Text(), cv.toText(), c.bindTypeName(src))
		return
	}
	f, _ := cv.Ratio.Rat()
	sf := new(big.Rat).Mul(s, f) // the value of one stored unit of x
	switch cv.ctx {
	case ctxSlot, ctxRound, ctxTry:
		dst := cv.slot
		if dst != nil && dst.Kind == TkReal {
			c.unitError(cv.Span, "E_CONVERSION_INEXACT",
				"`%s` is a digits type, and `to %s` of the exact `%s` is exact: the binding would round it unnamed; convert a value of a digits type, `%s(…) to %s` (R-02-UNIT-10, R-02-CONV-7)",
				c.bindTypeName(dst), cv.toSpell(), c.bindTypeName(src), c.bindTypeName(dst), cv.toSpell())
			return
		}
		t := big.NewRat(1, 1)
		if dst != nil {
			if ts, ok := stepOf(dst); ok {
				t = ts
			} else if cv.ctx == ctxSlot {
				return
			}
		}
		q := new(big.Rat).Quo(sf, t)
		k := new(big.Rat).Quo(o, t)
		if cv.ctx == ctxSlot {
			switch {
			case !q.IsInt():
				c.reportOffGrid(cv, src, dst, sf, t)
			case !k.IsInt():
				slot := c.bindTypeName(dst)
				c.unitError(cv.Span, "E_CONVERSION_INEXACT",
					"`%s` holds multiples of %s %s, and the zero of %s reads %s %s, which is not a whole number of them: the conversion would round; name the rounding, `%s`, or narrow with `%s'try(… to %s)` (R-02-UNIT-10, R-02-SCALE-4)",
					slot, ExactNumberText(t), cv.toText(), cv.FromScale.Text(), ExactNumberText(o), cv.toText(),
					roundFix(cv.toSpell(), dst, slot), slot, cv.toSpell())
			default:
				c.exactForm(x, cv, src, dst, ExactBind, q.Num(), big.NewInt(1), k.Num())
			}
			return
		}
		// (N·q + k) over a common denominator
		d := new(big.Int).Mul(q.Denom(), k.Denom())
		d.Div(d, new(big.Int).GCD(nil, nil, q.Denom(), k.Denom()))
		a := new(big.Int).Mul(q.Num(), new(big.Int).Div(d, q.Denom()))
		kk := new(big.Int).Mul(k.Num(), new(big.Int).Div(d, k.Denom()))
		kind := ExactRound
		if cv.ctx == ctxTry {
			kind = ExactTry
		}
		c.exactForm(x, cv, src, dst, kind, a, d, kk)
	default:
		// no grid to land on: the operand's own, with an integer ratio
		// (design §16.1, 8 and 13)
		if !f.IsInt() || !new(big.Rat).Quo(o, s).IsInt() {
			c.unitError(cv.Span, "E_CONVERSION_INEXACT",
				"`to %s` of the exact `%s` reads x·%s + %s %s, which no grid holds here: bind it to an integer or delta slot whose step divides one step of `%s` (%s %s) and the offset, or name the rounding, `round(… to %s, mode)` (R-02-UNIT-10, R-02-SCALE-4)",
				cv.toSpell(), c.bindTypeName(src), ExactNumberText(f), ExactNumberText(o), cv.toText(), c.bindTypeName(src), ExactNumberText(sf), cv.toText(), cv.toSpell())
			return
		}
		lo, hi := storedBounds(src)
		ks := new(big.Rat).Quo(o, s)
		if !fitsAffine(lo, hi, f.Num(), ks.Num(), 127) {
			c.ceiling(cv)
			return
		}
		text := f.Num().String()
		var lit parse.Expr = &parse.IntLiteral{Span: one.Span, Text: text}
		if src.Kind == TkDecimal {
			lit = &parse.RealLiteral{Span: one.Span, Text: text + ".0"}
		}
		c.cr.TypeOf[lit] = c.cr.TypeOf[one]
		x.Right = lit
		if o.Sign() == 0 {
			c.settleShift(cv, nil, false)
			return
		}
		abs := new(big.Rat).Abs(o)
		var off parse.Expr = &parse.IntLiteral{Span: one.Span, Text: abs.Num().String()}
		if src.Kind == TkDecimal {
			text, _ := decimalText(abs)
			off = &parse.RealLiteral{Span: one.Span, Text: text}
		}
		c.setShift(cv, off, o.Sign() < 0)
	}
}

// roundedFloatText is v ≥ 0 rounded once to binary64 (binary32 when
// single), ties to even, as the text of a real literal of that value.
func roundedFloatText(v *big.Float, single bool) string {
	var f float64
	if single {
		f32, _ := v.Float32()
		f = float64(f32)
	} else {
		f, _ = v.Float64()
	}
	text, _ := decimalText(new(big.Rat).SetFloat64(f))
	return text
}

func (c *checker) ceiling(cv *UnitConversion) {
	c.unitError(cv.Span, "E_INTEGER_CEILING",
		"`to %s`: the exact product of the operand's stored integer and the ratio %s needs more than 128 bits in the worst case (R-02-INT_RANGE-5, R-02-UNIT-10); bind the operand to a narrower range first",
		cv.toSpell(), cv.Ratio.String())
}

// roundFix is the rounding a diagnostic offers for a conversion to u
// bound to a slot of type dst named slot.
func roundFix(to string, dst *TypeInfo, slot string) string {
	if dst != nil && dst.Kind == TkDecimal {
		return fmt.Sprintf("round(… to %s, to = %s, mode = HalfEven)", to, slot)
	}
	return fmt.Sprintf("round(… to %s, HalfEven)", to)
}

// reportOffGrid reports an exact conversion bound to a slot whose grid it
// leaves (R-02-UNIT-10, R-02-CONV-7).
func (c *checker) reportOffGrid(cv *UnitConversion, src, dst *TypeInfo, sf, t *big.Rat) {
	slot := c.bindTypeName(dst)
	fix := roundFix(cv.toSpell(), dst, slot)
	c.unitError(cv.Span, "E_CONVERSION_INEXACT",
		"`%s` holds multiples of %s %s, and one step of `%s` is %s %s, which is not a whole number of them: the conversion would round; name the rounding, `%s`, or narrow with `%s'try(… to %s)` (R-02-UNIT-10, R-02-CONV-7)",
		slot, ExactNumberText(t), cv.toText(), c.bindTypeName(src), ExactNumberText(sf), cv.toText(), fix, slot, cv.toSpell())
}

// checkStaticConversion judges a static conversion's value bound to a
// slot of type to, as a named number is (R-02-UNIT-10, R-02-NAMEDNUM-4):
// an exact slot takes it only on its grid.
func (c *checker) checkStaticConversion(e parse.Expr, to *TypeInfo) {
	cv := c.cr.UnitConversions[e]
	if cv == nil || !cv.Static || cv.ctx != ctxNone {
		return
	}
	cv.ctx = ctxSlot
	t, ok := stepOf(to)
	if !ok {
		return
	}
	slot := c.bindTypeName(unwrapRef(to))
	if cv.Value == nil {
		value := cv.Ratio.String()
		if cv.ToScale != nil {
			value = "a reading"
		}
		c.unitError(cv.Span, "E_UNIT_CONVERSION_IRRATIONAL",
			"`to %s`: the value is %s %s, which is irrational, and `%s` is exact: no value of its grid is equal to it; convert in a digits type and round from there (R-02-UNIT-10)",
			cv.toSpell(), value, cv.toText(), slot)
		return
	}
	if !new(big.Rat).Quo(cv.Value, t).IsInt() {
		c.unitError(cv.Span, "E_CONVERSION_INEXACT",
			"`%s` holds multiples of %s %s, and this value is %s %s: name the rounding, `%s` (R-02-UNIT-10, R-02-NAMEDNUM-4)",
			slot, ExactNumberText(t), cv.toText(), ExactNumberText(cv.Value), cv.toText(), roundFix(cv.toSpell(), unwrapRef(to), slot))
	}
}
