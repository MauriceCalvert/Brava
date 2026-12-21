package check

import (
	"fmt"
	"math"
	"math/big"

	"bravac/parse"
)

// Modular scales (docs/spec/design/modular_scales_design.md, finding
// #2635 item 2; R-02-MOD-2 to R-02-MOD-8).
//
// This file holds what the checker knows of a circle beyond the scale
// declaration (unit_decl.go): the residue range and grid of a type on it,
// and the marker the checker leaves for the later items.
//
// Erasure. A unit costs nothing; a circle's reductions are not free
// (R-02-UNIT-11 as amended). The program the prover and the lowerer read
// is the erased one, in which `n * S` is `n` and `p + d` is a plain sum, so
// the checker records each operation that wraps or measures a circle in
// CheckResult.ModularOps, keyed by the node that stands for it in the
// erased program:
//
//	ModReduce   `n * S`: the node (n, or `n * 1`) is the residue of n
//	ModAdd      `p + d`, `d + p` (and `p += d`, which is `p = p + d`): the sum, reduced
//	ModSub      `p - d` (and `p -= d`): the difference, reduced
//	ModConvert  `p to S` between circles: the reading, reduced into S
//	ModAhead    `ahead(p, to = q)`: the call; Args[0] is p, Args[1] is q
//	ModNearest  `nearest(p, to = q)`: the same
//	ModWithin   `within(p, a, to = b)`: Args[0..2] are p, a, b
//
// The prover (item 3) reads these to give the operation its range and its
// defining facts, and the lowerer (item 4) to emit the reduction. Until
// then the lowerer refuses a unit with any entry (lower.Refusal, E_LOWER),
// so no circle's arithmetic is ever compiled as plain arithmetic.
// `p / S` is the residue already (every value of a type on a circle is
// one) and needs no entry.

// ModularOpKind is what a ModularOp does.
type ModularOpKind uint8

const (
	ModReduce ModularOpKind = iota + 1
	ModAdd
	ModSub
	ModConvert
	ModAhead
	ModNearest
	ModWithin
)

func (k ModularOpKind) String() string {
	switch k {
	case ModReduce:
		return "n * S"
	case ModAdd, ModSub:
		return "p + d"
	case ModConvert:
		return "p to S"
	case ModAhead:
		return "ahead"
	case ModNearest:
		return "nearest"
	case ModWithin:
		return "within"
	}
	return "?"
}

// ModularOp is one operation of the erased program that needs the circle's
// period. Scale is nil in a generic body, where the circle is the type
// parameter's (T: Modular) and each instance supplies it.
type ModularOp struct {
	Kind  ModularOpKind
	Scale *Scale
	// Enum is the cyclic enumeration the operation counts steps on (the
	// period is its member count); nil on a scale and in a generic body.
	Enum *TypeInfo
	Span parse.Span // the operation as written
}

// noteModular records the operation n of kind k on sc.
func (c *checker) noteModular(n parse.Node, k ModularOpKind, sc *Scale, span parse.Span) {
	if c.cr.ModularOps == nil {
		c.cr.ModularOps = map[parse.Node]*ModularOp{}
	}
	if _, seen := c.cr.ModularOps[n]; !seen {
		c.cr.ModularOps[n] = &ModularOp{Kind: k, Scale: sc, Span: span}
	}
}

// periodIn is the period of the modular scale sc as an amount in the
// unit of the scale (the unit of the steps of its readings).
func periodIn(sc *Scale) Offset {
	return sc.Period.Times(MagOne().Div(sc.Unit.orOne().Mag))
}

// residueSteps are the residues of a type whose steps are 1 of the scale's
// unit, divided by step: n steps in a period; lo..hi are the first and the
// last residue in steps, `[0, n-1]`, or, on a centred scale, `(-n/2, n/2]`:
// the greatest whole number of steps not past +P/2 is the last residue.
func residueSteps(n *big.Int, centred bool) (lo, hi *big.Int) {
	if !centred {
		return big.NewInt(0), new(big.Int).Sub(n, big.NewInt(1))
	}
	hi = new(big.Int).Rsh(n, 1) // floor(n / 2)
	lo = new(big.Int).Sub(hi, n)
	lo.Add(lo, big.NewInt(1))
	return lo, hi
}

// checkModularType gives ti, the type declared by d on the modular scale
// sc, the range of the residues and checks what d wrote against it
// (R-02-MOD-2): an integer type lists exactly one period of residues
// (E_MODULO_RANGE), a `delta` or `digits` type writes no range, and a
// period that is not a whole number of the steps of an integer or `delta`
// type has no grid (E_MODULO_GRID).
func (r *resolver) checkModularType(d *parse.TypeDecl, ti *TypeInfo, sc *Scale) {
	p := periodIn(sc)
	pq, rational := p.Rat()
	switch body := d.Body.(type) {
	case *parse.RangeType:
		if ti.Kind != TkRange || !ti.BoundsExact {
			return // not a plain integer range, or bounds that did not evaluate
		}
		if !rational || !pq.IsInt() {
			r.errorf(parse.NodeSpan(d.Body), "E_MODULO_GRID",
				"the period of %s, %s, is not a whole number of steps of an integer type, which has steps of 1 %s: no integer type holds the residues (R-02-MOD-2)",
				sc.Name, periodText(sc), unitSpellOf(sc))
			return
		}
		lo, hi := residueSteps(pq.Num(), sc.Centred)
		if !lo.IsInt64() || !hi.IsInt64() {
			return
		}
		if ti.Low != lo.Int64() || ti.High != hi.Int64() {
			r.errorf(parse.NodeSpan(body), "E_MODULO_RANGE",
				"a type on the modular scale %s holds one period of residues: the range is %d..%d, not %d..%d (R-02-MOD-2)",
				sc.Name, lo.Int64(), hi.Int64(), ti.Low, ti.High)
		}
	case *parse.ExactType:
		if body.Low != nil || body.High != nil {
			r.errorf(parse.NodeSpan(d.Body), "E_MODULO_RANGE",
				"a `delta` type on the modular scale %s writes no range: the scale supplies its residues (R-02-MOD-2)", sc.Name)
			return
		}
		k := ti.DecScale
		var steps *big.Rat
		if rational {
			steps = new(big.Rat).Mul(pq, new(big.Rat).SetInt(pow10(k)))
		}
		if steps == nil || !steps.IsInt() {
			r.errorf(parse.NodeSpan(d.Body), "E_MODULO_GRID",
				"the period of %s, %s, is not a whole number of steps of delta 10**-%d: no grid of that step holds the residues (R-02-MOD-2)",
				sc.Name, periodText(sc), k)
			return
		}
		lo, hi := residueSteps(steps.Num(), sc.Centred)
		unit := new(big.Rat).SetFrac(big.NewInt(1), pow10(k))
		ti.ExactLow = new(big.Rat).Mul(new(big.Rat).SetInt(lo), unit)
		ti.ExactHigh = new(big.Rat).Mul(new(big.Rat).SetInt(hi), unit)
		ti.RealLow, _ = ti.ExactLow.Float64()
		ti.RealHigh, _ = ti.ExactHigh.Float64()
		ti.HasRealBounds = true
	case *parse.ApproxType:
		if body.Low != nil || body.High != nil {
			r.errorf(parse.NodeSpan(d.Body), "E_MODULO_RANGE",
				"a `digits` type on the modular scale %s writes no range: the scale supplies its residues (R-02-MOD-2)", sc.Name)
			return
		}
		single := ti.FloatDigits >= 1 && ti.FloatDigits <= 6
		period, _ := offsetBigFloat(p, 256).Float64()
		if single {
			period = float64(float32(period))
		}
		// the open end of the residues is the neighbouring value of the
		// format (R-02-MOD-2)
		below := func(x float64) float64 {
			if single {
				return float64(math.Nextafter32(float32(x), float32(math.Inf(-1))))
			}
			return math.Nextafter(x, math.Inf(-1))
		}
		if sc.Centred {
			ti.RealHigh = period / 2
			ti.RealLow = nextAbove(-ti.RealHigh, single)
		} else {
			ti.RealLow, ti.RealHigh = 0, below(period)
		}
		ti.HasRealBounds = true
	}
}

// nextAbove is the value of the format next above x.
func nextAbove(x float64, single bool) float64 {
	if single {
		return float64(math.Nextafter32(float32(x), float32(math.Inf(1))))
	}
	return math.Nextafter(x, math.Inf(1))
}

// periodText is the period of sc as a program writes it, in the unit of
// the scale.
func periodText(sc *Scale) string { return amountText1(periodIn(sc), sc) }

// amountText1 is the amount o, already in the unit of sc, as a program
// writes it.
func amountText1(o Offset, sc *Scale) string {
	if q, ok := o.Rat(); ok {
		return ExactNumberText(q) + unitSuffix(sc)
	}
	return fmt.Sprintf("%.6g%s", offsetBigFloatValue(o), unitSuffix(sc))
}

func offsetBigFloatValue(o Offset) float64 {
	f, _ := offsetBigFloat(o, 128).Float64()
	return f
}

func unitSuffix(sc *Scale) string {
	if sc.Unit.orOne().IsOne() {
		return ""
	}
	return " " + sc.Unit.Spell()
}

func unitSpellOf(sc *Scale) string {
	if sc.Unit.orOne().IsOne() {
		return "(the plain number one)"
	}
	return sc.Unit.Spell()
}

// modularOf is the modular scale of the points of type ti, nil for any
// other type.
func modularOf(ti *TypeInfo) *Scale {
	if ti = unwrapRef(ti); ti == nil || ti.Scale == nil || !ti.Scale.Modular() {
		return nil
	}
	return ti.Scale
}

// isCyclicEnum reports whether ti is an enumeration declared `Cyclic`, or
// a subset of one (R-02-CYCLIC-1).
func isCyclicEnum(ti *TypeInfo) bool {
	ti = unwrapRef(ti)
	return ti != nil && ti.Kind == TkEnum && ti.EnumCyclic
}

// isModularType reports whether ti satisfies the contract Modular: a type
// on a modular scale or a cyclic enumeration (R-02-MOD-8).
func isModularType(ti *TypeInfo) bool { return modularOf(ti) != nil || isCyclicEnum(ti) }

// isCyclicType reports whether ti satisfies the contract Cyclic: an
// integer type on a modular scale or a cyclic enumeration (R-02-MOD-8).
func isCyclicType(ti *TypeInfo) bool {
	if isCyclicEnum(ti) {
		// A subset of a cyclic enumeration is Modular but not Cyclic: it is an
		// arc of the parent circle, not a circle, and a step past its last
		// member leaves it (design section 16, decision 13).
		return !unwrapRef(ti).EnumSubset
	}
	ti = unwrapRef(ti)
	return modularOf(ti) != nil && (ti.Kind == TkRange || ti.Kind == TkIntegral)
}

// WrapsAtEnds reports whether Discrete.succ, pred and advance of a value of
// ti wrap past the ends of the type, without a requirement (R-02-CYCLIC-1,
// R-17-DISC-2): an enumeration declared `Cyclic`, and an integer type on a
// modular scale. A subset of a cyclic enumeration is not one: its values
// are values of the parent circle, and a step past the subset's own last
// member is a step out of the subset, a RangeOverflow as for any subset
// (#2635 item 5, design section 16, decision 13).
func WrapsAtEnds(ti *TypeInfo) bool {
	ti = unwrapRef(ti)
	if ti == nil {
		return false
	}
	if ti.Kind == TkEnum {
		return ti.EnumCyclic && !ti.EnumSubset
	}
	return isCyclicType(ti)
}

// ruleCyclicRangeValue rejects a range value `a..b` whose bounds are members
// of a cyclic enumeration (R-02-CYCLIC-1, design section 12 decision 16): on
// every other enumeration `Saturday..Tuesday` is empty by declaration
// order, on a circle the reader expects the four days, and the one reading
// would silently be the other. The walk is `arc(a, to = b)`, the test
// `within(d, a, to = b)`. A subset type declaration `type X is a..b` is not
// a range value and stays legal.
func (c *checker) ruleCyclicRangeValue(x *parse.RangeExpr) {
	for _, b := range []parse.Expr{x.Low, x.High} {
		t := c.cr.TypeOf[b]
		if t == nil || !isCyclicEnum(t) {
			continue
		}
		c.errorf(parse.NodeSpan(x), "E_MODULAR_ORDER",
			"a range value `a..b` of %s, a cyclic enumeration, is not offered: by declaration order `Saturday..Tuesday` is empty, and on a circle the reader expects the arc. "+
				"The walk is `arc(a, to = b)` and the test `within(d, a, to = b)` (R-02-CYCLIC-1)",
			DisplayName(c.cr, t))
		return
	}
}

// ---------------------------------------------------------------------
// Expressions (R-02-MOD-3 to R-02-MOD-6)
// ---------------------------------------------------------------------

// noteModularArith records `a + b` or `a - b` (minus) of the erased node x
// when it moves a point of a circle by an amount: the result is reduced
// (R-02-MOD-3). v is the unit the sum was judged to have; nothing is
// recorded where a diagnostic stands.
func (c *checker) noteModularArith(x *parse.BinaryExpr, minus bool, a, b, v unitInfo) {
	if !v.known || v.point == nil || !v.point.Modular() {
		return
	}
	switch {
	case a.point != nil && b.point == nil && minus:
		c.noteModular(x, ModSub, v.point, parse.NodeSpan(x))
	case a.point != nil && b.point == nil, a.point == nil && b.point != nil && !minus:
		c.noteModular(x, ModAdd, v.point, parse.NodeSpan(x))
	}
}

// modularDifference reports `p - q` of two points of the circle sc
// (R-02-MOD-4): a difference of points is a residue class, a number only
// once a representative is chosen, so it is asked for by name.
func (c *checker) modularDifference(span parse.Span, op string, sc *Scale) {
	c.unitError(span, "E_MODULAR_DIFFERENCE",
		"`%s` of two points of %s, a circle, has no single answer: the difference is a residue class, and the representative is asked for by name. "+
			"`ahead(q, to = p)` is how far to walk forward from q to reach p, in [0, %s); "+
			"`nearest(q, to = p)` is the short way round from q to p, signed, in %s (R-02-MOD-4)",
		op, sc.Text(), periodText(sc), nearestRangeText(sc))
}

// nearestRangeText is the range of `nearest` on sc: (-P/2, P/2].
func nearestRangeText(sc *Scale) string {
	half := periodIn(sc)
	for i := range half {
		half[i].Coef = new(big.Rat).Quo(half[i].Coef, big.NewRat(2, 1))
	}
	return fmt.Sprintf("(-%s, %s]", amountText1(half, sc), amountText1(half, sc))
}

// modularOrder reports an operation that orders points of a circle
// (R-02-MOD-5): no total order on a circle exists, because any order
// depends on where the cut lies.
func (c *checker) modularOrder(span parse.Span, what string, sc *Scale) {
	c.unitError(span, "E_MODULAR_ORDER",
		"%s needs an order, and the points of %s, a circle, have none: any order depends on where the cut lies. "+
			"\"is q after p?\" is `nearest(p, to = q) > 0`; \"is p between a and b?\" is `within(p, a, to = b)` (R-02-MOD-5)",
		what, sc.Text())
}

// modularMinMax reports `min(a, b)` and `max(a, b)` of points of a circle
// (R-02-MOD-5).
func (c *checker) modularMinMax(x *parse.CallExpr) {
	var name string
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		if sym := c.cr.Refs[f]; sym == nil || sym.Decl != nil {
			return
		}
		name = f.Name.Name
	case *parse.MemberExpr:
		if obj, ok := f.Object.(*parse.IdentExpr); ok && obj.Name.Name == "Math" {
			name = f.Member.Name
		}
	}
	if name != "min" && name != "max" {
		return
	}
	for _, a := range x.Args {
		if v := c.unitOf(a.Value); v.point.Modular() {
			c.modularOrder(parse.NodeSpan(x), "`"+name+"`", v.point)
			return
		}
	}
}

// modularCallName is the operation `ahead`, `nearest` or `within` that x
// calls, "" for any other call, a user function of that name included.
// These are operations of the scale, as `to` is: they need no `use`
// (R-02-MOD-5).
func (c *checker) modularCallName(x *parse.CallExpr) string {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return ""
	}
	switch id.Name.Name {
	case "ahead", "nearest", "within":
	default:
		return ""
	}
	if sym := c.cr.Refs[id]; sym == nil || sym.Kind != SymFunction || sym.Decl != nil {
		return ""
	}
	return id.Name.Name
}

// ModularCallName is modularCallName for the prover and the lowerer.
func ModularCallName(cr *CheckResult, x *parse.CallExpr) string {
	c := &checker{cr: cr}
	return c.modularCallName(x)
}

// modularCallType is the type of a call of `ahead`, `nearest` or `within`:
// a Boolean, an intermediate of the point's type (R-02-ARITH-5), or a plain
// number of steps on a cyclic enumeration; nil for any other call.
func (c *checker) modularCallType(x *parse.CallExpr) *TypeInfo {
	name := c.modularCallName(x)
	switch {
	case name == "":
		return nil
	case name == "within":
		return typeBoolean
	case len(x.Args) == 0:
		return typeIntegral
	}
	t := unwrapRef(c.cr.TypeOf[x.Args[0].Value])
	switch {
	case t == nil || t.Kind == TkBad:
		return typeIntegral
	case t.Kind == TkEnum || t.Kind == TkTypeParam:
		return typeIntegral // a plain number of steps (R-02-CYCLIC-1)
	}
	return t
}

// unitOfModularCall judges a call of `ahead`, `nearest` or `within`
// (R-02-MOD-4, R-02-MOD-5) and gives its unit: the amount in the unit of the
// scale for `ahead` and `nearest`, a plain number of steps on a cyclic
// enumeration, nothing for `within`. ok is false for any other call.
func (c *checker) unitOfModularCall(x *parse.CallExpr) (unitInfo, bool) {
	name := c.modularCallName(x)
	if name == "" {
		return unitUnknown, false
	}
	span := parse.NodeSpan(x)
	points := 2
	form := name + "(p, to = q)"
	if name == "within" {
		points, form = 3, "within(p, a, to = b)"
	}
	if len(x.Args) != points {
		c.unitError(span, "E_TYPE", "`%s` takes %d points, the last named `to`: `%s` (R-02-MOD-4)", name, points, form)
		return unitUnknown, true
	}
	last := x.Args[points-1]
	if last.Name.Name != "to" {
		c.unitError(last.Span, "E_MODULAR_DIRECTION",
			"the last point of `%s` is the named argument `to`: write `%s`; the answer points one way or the other, and the call says which (R-02-MOD-4)",
			name, form)
		return unitUnknown, true
	}
	for _, a := range x.Args[:points-1] {
		if a.Name.Name != "" {
			c.unitError(a.Span, "E_MODULAR_DIRECTION",
				"only the last point of `%s` is named, and it is named `to`: write `%s` (R-02-MOD-4)", name, form)
			return unitUnknown, true
		}
	}
	// the operands: points of one circle, or values of one cyclic enumeration
	var sc *Scale
	var enum, param *TypeInfo
	bad := false
	for i, a := range x.Args {
		ti := unwrapRef(c.cr.TypeOf[a.Value])
		v := c.unitOf(a.Value)
		which := fmt.Sprintf("argument %d of `%s`", i+1, name)
		switch {
		case ti != nil && ti.Kind == TkBad:
			bad = true
		case isCyclicEnum(ti):
			if enum != nil && !c.sameNominal(enum, ti) {
				c.unitError(parse.NodeSpan(a.Value), "E_TYPE", "%s is a %s and an earlier one a %s: the points are of one circle (R-02-CYCLIC-1)",
					which, c.typeName(ti), c.typeName(enum))
				bad = true
			}
			enum = ti
		case ti != nil && ti.Kind == TkTypeParam:
			if !c.paramIsModular(ti.ParamName) {
				if !bad {
					c.unitError(parse.NodeSpan(a.Value), "E_CONTRACT_MISSING",
						"%s has the type parameter %s, which is not declared `%s: Modular` (or Cyclic): `%s` needs points of a circle (R-02-MOD-8)",
						which, ti.ParamName, ti.ParamName, name)
				}
				bad = true
			}
			param = ti
		case v.point.Modular():
			if sc != nil && !sameScale(sc, v.point) {
				c.unitError(parse.NodeSpan(a.Value), "E_SCALE_MISMATCH",
					"%s is a reading in %s and an earlier one a reading in %s: `%s` needs points of one circle; %s",
					which, v.point.Text(), sc.Text(), name, readOnText(v.point, sc))
				bad = true
			}
			if sc == nil {
				sc = v.point
			}
		case v.point != nil:
			c.unitError(parse.NodeSpan(a.Value), "E_CONTRACT_MISSING",
				"%s is a reading in %s, a straight scale: `%s` needs points of a circle, a type on a modular scale or a cyclic enumeration (R-02-MOD-8)",
				which, v.point.Text(), name)
			bad = true
		case !v.known:
			bad = true
		default:
			c.unitError(UnitWrittenSpan(c.cr, a.Value), "E_POINT_MISMATCH",
				"%s is %s, not a point of a circle: write a point, `… * S`, or name a scale's points by their type (R-02-MOD-4)",
				which, amountText(v))
			bad = true
		}
	}
	if (sc != nil && enum != nil) || (sc != nil && param != nil) || (enum != nil && param != nil) {
		c.unitError(span, "E_TYPE", "`%s` needs points of one circle: its arguments are of different kinds (R-02-MOD-4)", name)
		bad = true
	}
	if bad {
		return unitUnknown, true
	}
	kind := map[string]ModularOpKind{"ahead": ModAhead, "nearest": ModNearest, "within": ModWithin}[name]
	switch {
	case sc != nil:
		c.noteModular(x, kind, sc, span)
		if name == "within" {
			return unitKnown(nil), true
		}
		return unitKnown(sc.Unit), true
	case enum != nil:
		c.noteModular(x, kind, nil, span)
		c.cr.ModularOps[x].Enum = enum
		return unitKnown(nil), true
	case param != nil:
		c.noteModular(x, kind, nil, span)
		if name == "within" {
			return unitKnown(nil), true
		}
		return c.typeParamUnit(param.ParamName), true // an intermediate in the unit of T (R-11-TYPEPARAM-5)
	}
	return unitUnknown, true
}

// paramIsModular reports whether the type parameter name of the function
// being checked is declared with the contract Modular or Cyclic.
func (c *checker) paramIsModular(name string) bool {
	if c.currentFn == nil {
		return false
	}
	switch placeholderContracts(c.currentFn)[name] {
	case "Modular", "Cyclic":
		return true
	}
	return false
}

// ModularPeriod is the period of the circle sc in the unit of the scale
// (the steps of an integer type on it), an exact rational; ok is false
// where the period is irrational in that unit (R-02-MOD-1).
func ModularPeriod(sc *Scale) (*big.Rat, bool) {
	if !sc.Modular() {
		return nil, false
	}
	return periodIn(sc).Rat()
}

// ModularPeriodReal is the period of the circle sc as the value a `digits`
// type computes with: the period in the unit of the scale rounded once to
// the format (R-02-UNIT-10), binary32 where single.
func ModularPeriodReal(sc *Scale, single bool) float64 {
	p, _ := offsetBigFloat(periodIn(sc), 256).Float64()
	if single {
		p = float64(float32(p))
	}
	return p
}

// ModularScaleOf is the circle the points of type ti are on, nil for any
// other type (the lowerer's reading of modularOf).
func ModularScaleOf(ti *TypeInfo) *Scale { return modularOf(ti) }

// ModularHolds reports whether a value of type ti is every residue of the
// circle sc and no other: the type is on a circle equal to sc and its
// range is the residues (not an arc, R-02-MOD-2). A reduction into sc is
// then a value of ti, and binding it to ti has no range to check.
func ModularHolds(ti *TypeInfo, sc *Scale) bool {
	ti = unwrapRef(ti)
	tsc := modularOf(ti)
	if tsc == nil || sc == nil || !sameScale(tsc, sc) {
		return false
	}
	p := periodIn(tsc)
	pq, rational := p.Rat()
	switch ti.Kind {
	case TkRange:
		if !ti.BoundsExact || !rational || !pq.IsInt() {
			return false
		}
		lo, hi := residueSteps(pq.Num(), tsc.Centred)
		return lo.IsInt64() && hi.IsInt64() && ti.Low == lo.Int64() && ti.High == hi.Int64()
	case TkDecimal:
		if !rational || ti.ExactLow == nil || ti.ExactHigh == nil {
			return false
		}
		steps := new(big.Rat).Mul(pq, new(big.Rat).SetInt(pow10(ti.DecScale)))
		if !steps.IsInt() {
			return false
		}
		lo, hi := residueSteps(steps.Num(), tsc.Centred)
		unit := new(big.Rat).SetFrac(big.NewInt(1), pow10(ti.DecScale))
		return ti.ExactLow.Cmp(new(big.Rat).Mul(new(big.Rat).SetInt(lo), unit)) == 0 &&
			ti.ExactHigh.Cmp(new(big.Rat).Mul(new(big.Rat).SetInt(hi), unit)) == 0
	case TkReal:
		if !ti.HasRealBounds {
			return false
		}
		single := ti.FloatDigits >= 1 && ti.FloatDigits <= 6
		period := ModularPeriodReal(tsc, single)
		var lo, hi float64
		if tsc.Centred {
			hi = period / 2
			lo = nextAbove(-hi, single)
		} else {
			lo = 0
			if single {
				hi = float64(math.Nextafter32(float32(period), float32(math.Inf(-1))))
			} else {
				hi = math.Nextafter(period, math.Inf(-1))
			}
		}
		return ti.RealLow == lo && ti.RealHigh == hi
	}
	return false
}
