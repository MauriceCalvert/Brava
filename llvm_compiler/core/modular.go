package core

import (
	"math"
	"math/big"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// Modular scales in the proof (docs/spec/design/modular_scales_design.md
// §7.15, finding #2635 item 3; R-02-MOD-3 to R-02-MOD-6).
//
// The erased program the proof layer reads has `p + d` as a plain sum, so
// the checker's CheckResult.ModularOps says which nodes wrap or measure a
// circle. Proof mode gives each the term the prover can reason about:
//
//	n * S, p + d, p - d, p += d, p to S   modreduce: the exact value, reduced into the residues
//	ahead(p, to = q), nearest(p, to = q)  an opaque typed with the range of the difference
//	within(p, a, to = b)                  its definition, over comparisons the prover narrows on
//
// `+` on a modular point is not monotone, so the plain `add` the core would
// give (whose range is the sum of the ranges and whose linear form feeds the
// relational facts: `d > 0` implies `p + d > p`) never reaches the prover:
// the reduction hides the sum from the relational layer. The prover reads
// modreduce as the identity where the exact sum stays inside the residues
// (prove/modular.go).
//
// Defining facts. `p + ahead(p, to = q)` and `p + nearest(p, to = q)` are
// `q`, and `ahead(p, to = p)` is 0, on a type with exact values (an integer
// or a `delta` type; on a `digits` type the sum is rounded and only the
// ranges are known). The translator applies them where the operands are
// names or point literals that no statement between the difference's
// binding and its use assigns (modFacts).
const (
	modReduceWhy  = "modreduce"
	modAheadWhy   = "modahead"
	modNearestWhy = "modnearest"
	modWithinWhy  = "modwithin"
)

// modScaleOf is the modular scale of ti, nil for any other type.
func modScaleOf(ti *check.TypeInfo) *check.Scale {
	if ti == nil || ti.Scale == nil || !ti.Scale.Modular() {
		return nil
	}
	return ti.Scale
}

// circleRoot is the type that declares the circle's residues: ti itself, or
// the ancestor an arc subtype (`type Morning is HourOfDay 6..11`) narrows.
func circleRoot(ti *check.TypeInfo) *check.TypeInfo {
	for ti.Parent != nil && ti.Parent.Kind == ti.Kind && modScaleOf(ti.Parent) != nil {
		ti = ti.Parent
	}
	return ti
}

// isCyclicEnumTy: ti is a Cyclic enumeration (not a subset of one).
func isCyclicEnumTy(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkEnum && ti.EnumCyclic && !ti.EnumSubset && len(ti.EnumNames) > 0
}

// circleSteps: the residues of the circle of ti in steps of its grid:
// the first, the last and their count. ok is false for a type with no exact
// grid (a `digits` type) or no circle.
func circleSteps(ti *check.TypeInfo) (lo, hi, n *big.Int, ok bool) {
	root := circleRoot(ti)
	switch root.Kind {
	case check.TkRange:
		lo, hi = big.NewInt(root.Low), big.NewInt(root.High)
	case check.TkDecimal:
		lo, hi = root.DecimalUnits()
	default:
		return nil, nil, nil, false
	}
	if lo == nil || hi == nil {
		return nil, nil, nil, false
	}
	n = new(big.Int).Sub(hi, lo)
	n.Add(n, big.NewInt(1))
	return lo, hi, n, n.Sign() > 0
}

// differenceBounds: the range of `ahead` ([0, n-1]) and of `nearest`
// ((-n/2, n/2], on the grid) for a circle of n steps.
func differenceBounds(n *big.Int, nearest bool) (*big.Int, *big.Int) {
	if !nearest {
		return big.NewInt(0), new(big.Int).Sub(n, big.NewInt(1))
	}
	hi := new(big.Int).Rsh(n, 1)
	lo := new(big.Int).Sub(hi, n)
	return new(big.Int).Add(lo, big.NewInt(1)), hi
}

// differenceTy is the type of `ahead` (nearest false) or `nearest` of two
// points of the type ti, a type on a circle, a cyclic enumeration (a plain
// number of steps), or nil where the proof has no range to give.
func (t *translator) differenceTy(ti *check.TypeInfo, nearest bool, at parse.Node) T {
	if isCyclicEnumTy(ti) {
		lo, hi := differenceBounds(big.NewInt(int64(len(ti.EnumNames))), nearest)
		return tyRange("", lo, hi)
	}
	if modScaleOf(ti) == nil {
		return nil
	}
	root := circleRoot(ti)
	if _, _, n, ok := circleSteps(ti); ok {
		dlo, dhi := differenceBounds(n, nearest)
		if root.Kind == check.TkDecimal {
			return tyDecimal("", root.DecScale, dlo, dhi)
		}
		return tyRange("", dlo, dhi)
	}
	if root.Kind == check.TkReal {
		// a `digits` type: ahead is in the residues' own float range, nearest in
		// [-P/2, P/2]
		_, hi := floatBounds(root)
		if nearest {
			// (-P/2, P/2]: P/2 is the format's neighbour of the half of the last
			// residue below P (non-centred), or the last residue itself (centred)
			top := math.Float64frombits(hi)
			single := digitsOf(root) <= 6
			if !modScaleOf(root).Centred {
				if single {
					top = float64(math.Nextafter32(float32(top/2), float32(math.Inf(1))))
				} else {
					top = math.Nextafter(top/2, math.Inf(1))
				}
			}
			return tyFloat("", digitsOf(root), math.Float64bits(-top), math.Float64bits(top))
		}
		return tyFloat("", digitsOf(root), math.Float64bits(0), hi)
	}
	return nil
}

// literalDifferenceTy is the type of `ahead` or `nearest` of points that are
// all whole-number literals (`ahead(19 * ClockHour, to = 7 * ClockHour)`):
// the steps of the integer grid of the scale sc, nil where a point is not one.
func (t *translator) literalDifferenceTy(c *parse.CallExpr, sc *check.Scale, nearest bool) T {
	if sc == nil {
		return nil
	}
	for _, a := range c.Args {
		x := a.Value
		if u, ok := x.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
			x = u.X
		}
		if _, ok := x.(*parse.IntLiteral); !ok {
			return nil
		}
	}
	n, ok := check.PeriodSteps(sc, 0)
	if !ok {
		return nil
	}
	lo, hi := differenceBounds(n, nearest)
	return tyRange("", lo, hi)
}

// constUnits: a constant term's value in units of 10^-places: a literal, or
// a sum or difference of constants of the same places.
func constUnits(e T) (*big.Int, int, bool) {
	m, ok := e.(map[string]T)
	if !ok {
		return nil, 0, false
	}
	if p, ok := m["prim"].(map[string]T); ok {
		op, _ := p["op"].(string)
		args, _ := p["args"].([]T)
		if (op != "add" && op != "sub" && op != "mul") || len(args) != 2 {
			return nil, 0, false
		}
		x, px, ok1 := constUnits(args[0])
		y, py, ok2 := constUnits(args[1])
		if !ok1 || !ok2 {
			return nil, 0, false
		}
		if op == "mul" {
			// a whole number times a constant: the erased `n * 1` of a reading
			// between circles keeps the places of the other factor
			switch {
			case px == 0:
				return new(big.Int).Mul(x, y), py, true
			case py == 0:
				return new(big.Int).Mul(x, y), px, true
			}
			return nil, 0, false
		}
		if px != py {
			return nil, 0, false
		}
		if op == "add" {
			return new(big.Int).Add(x, y), px, true
		}
		return new(big.Int).Sub(x, y), px, true
	}
	v, ok := m["val"].(map[string]T)
	if !ok {
		return nil, 0, false
	}
	vv, _ := v["v"].(map[string]T)
	if iv, ok := vv["int"].(map[string]T); ok {
		n, ok := new(big.Int).SetString(sprintNum(iv["n"]), 10)
		return n, 0, ok
	}
	if dv, ok := vv["dec"].(map[string]T); ok {
		n, ok := new(big.Int).SetString(sprintNum(dv["units"]), 10)
		pl, ok2 := new(big.Int).SetString(sprintNum(dv["places"]), 10)
		if !ok || !ok2 || !pl.IsInt64() {
			return nil, 0, false
		}
		return n, int(pl.Int64()), true
	}
	return nil, 0, false
}

func sprintNum(v T) string {
	if n, ok := v.(interface{ String() string }); ok {
		return n.String()
	}
	return ""
}

// finalConversionNodes are the nodes of the erased program that hold the
// reading `p to S` between circles: the sum that settles the offset, or the
// conversion itself where there is none.
func (t *translator) conversionFinal(n parse.Node) bool {
	if t.convFinal == nil {
		t.convFinal = map[parse.Node]bool{}
		for conv, cv := range t.cr.UnitConversions {
			if cv.ToScale == nil || !cv.ToScale.Modular() {
				continue
			}
			if cv.Shift != nil {
				t.convFinal[cv.Shift] = true
			} else {
				t.convFinal[conv] = true
			}
		}
	}
	return t.convFinal[n]
}

// modularWrap (proof mode): r, the translation of the erased node e, as the
// reduction of the checker's ModularOps entry for e gives it; r itself where
// e records none.
func (t *translator) modularWrap(e parse.Expr, r T) T {
	if !t.proof || t.cr.ModularOps == nil {
		return r
	}
	op := t.cr.ModularOps[e]
	if op == nil {
		return r
	}
	switch op.Kind {
	case check.ModReduce, check.ModAdd, check.ModSub:
	case check.ModConvert:
		if !t.conversionFinal(e) {
			return r
		}
	default:
		return r
	}
	if x, ok := e.(*parse.BinaryExpr); ok && op.Kind == check.ModAdd {
		if q, ok := t.sumIsPoint(x); ok {
			return q
		}
	}
	if ti := t.typeOf(e); modScaleOf(ti) != nil && (op.Scale == nil || sameCircle(modScaleOf(ti), op.Scale)) {
		if op.Kind == check.ModReduce {
			if v, ok := t.reduceConstant(r, op.Scale); ok {
				return v
			}
		}
		return t.reduceInto(e, ti, op.Scale, r)
	}
	// an intermediate of the circle's arithmetic, whose grid the binding settles (modularBound),
	// or a reading `p to S` the checker leaves typed as the point it reads (an integer into an
	// integer slot): never read as the plain sum, which the reduction changes:
	// a constant is reduced by the scale's period, anything else is a residue of
	// no known value (never the plain sum, whose order and range mean nothing here)
	if v, ok := t.reduceConstant(r, op.Scale); ok {
		return v
	}
	return eOpaque(nil, []T{r}, modReduceWhy, "", false)
}

// modularBound (proof mode): the node e, whose reduction the translation left
// an intermediate (a literal point of a `digits` circle, a reading `p to S`
// of an integer into an integer slot: modularWrap), bound to the slot ti of
// the same circle. The slot gives the reduction its grid: the reduction is a
// value of the slot's residues (R-02-MOD-3, R-02-MOD-6).
func (t *translator) modularBound(e parse.Expr, ti *check.TypeInfo, r T) T {
	if !t.proof || t.cr.ModularOps == nil {
		return r
	}
	op := t.cr.ModularOps[e]
	if op == nil || op.Scale == nil {
		return r
	}
	switch op.Kind {
	case check.ModReduce:
	case check.ModConvert:
		if !t.conversionFinal(e) {
			return r
		}
	default:
		return r
	}
	if sc := modScaleOf(ti); sc == nil || !sameCircle(sc, op.Scale) {
		return r
	}
	m, ok := r.(map[string]T)
	if !ok {
		return r
	}
	o, ok := m["opaque"].(map[string]T)
	if !ok || o["why"] != modReduceWhy || o["ty"] != nil {
		return r
	}
	args, _ := o["args"].([]T)
	if len(args) != 1 {
		return r
	}
	return t.reduceInto(e, ti, op.Scale, args[0])
}

// reduceConstant: the constant point r on the circle sc, reduced into the
// residues of the circle (R-02-MOD-3), as the lowerer folds it: the residue
// of the value in the units of its own places.
func (t *translator) reduceConstant(r T, sc *check.Scale) (T, bool) {
	v, pl, ok := constUnits(r)
	if !ok || sc == nil {
		return nil, false
	}
	n, ok := check.PeriodSteps(sc, pl)
	if !ok {
		return nil, false
	}
	lo := new(big.Int)
	if sc.Centred {
		lo.Rsh(n, 1)
		lo.Sub(lo, n)
		lo.Add(lo, big.NewInt(1))
	}
	rem := new(big.Int).Sub(v, lo)
	rem.Mod(rem, n)
	rem.Add(rem, lo)
	if pl == 0 {
		return eVal(ctor("int", map[string]T{"n": num(rem)})), true
	}
	return eVal(valDec(rem, pl)), true
}

// modularWrapOpaque: the node e of a circle's arithmetic that the core could
// not translate (a sum of decimals of different places, say), as the
// reduction of an opaque value: the result is a residue whatever the sum is,
// and the sum's own interval is not read (it may be in other units).
func (t *translator) modularWrapOpaque(e parse.Expr, r T) T {
	if !t.proof || t.cr.ModularOps == nil {
		return r
	}
	op := t.cr.ModularOps[e]
	if op == nil || op.Kind != check.ModAdd && op.Kind != check.ModSub && op.Kind != check.ModReduce {
		return r
	}
	ti := t.typeOf(e)
	if modScaleOf(ti) == nil {
		return r
	}
	ty := t.ty(circleRoot(ti), e)
	if s, isStr := ty.(string); isStr && s == bad {
		return r
	}
	return eOpaque(ty, []T{r}, modReduceWhy, "", true)
}

// reduceInto: the exact value r, of the node at, reduced into the residues
// of the circle of ti. The type of the node is the circle's own where the
// program binds or computes a point; where it is not (an intermediate, whose
// grid the checker leaves to the binding), the reduction is a value of the
// scale's residues of no known grid and the proof reads nothing from it.
func (t *translator) reduceInto(at parse.Node, ti *check.TypeInfo, sc *check.Scale, r T) T {
	if s, isStr := r.(string); isStr && s == bad {
		return r
	}
	if modScaleOf(ti) == nil || sc == nil || modScaleOf(ti) != sc && !sameCircle(modScaleOf(ti), sc) {
		return r // the type does not say which circle: no reduction is claimed
	}
	root := circleRoot(ti)
	ty := t.ty(root, at)
	if s, isStr := ty.(string); isStr && s == bad {
		return r
	}
	_, _, n, exact := circleSteps(ti)
	if !exact {
		// a `digits` type: the sum is rounded; the residues are the type's
		return eOpaque(ty, []T{r}, modReduceWhy, "", true)
	}
	lo, _, _, _ := circleSteps(ti)
	if v, pl, ok := constUnits(r); ok && pl == placesOf(root) {
		// a constant is reduced here, as the lowerer reduces it
		rem := new(big.Int).Sub(v, lo)
		rem.Mod(rem, n)
		rem.Add(rem, lo)
		if root.Kind == check.TkDecimal {
			return eVal(valDec(rem, pl))
		}
		return eVal(ctor("int", map[string]T{"n": num(rem)}))
	}
	m := eOpaque(ty, []T{r}, modReduceWhy, "", true)
	// the argument is in the units of the type: the prover may read its interval
	m.(map[string]T)["opaque"].(map[string]T)["scale"] = num64(1)
	return m
}

func sameCircle(a, b *check.Scale) bool { return a == b || a.Name == b.Name && a.Name != "" }

// modularCall (proof mode): `ahead`, `nearest` and `within` as the proof
// reads them (R-02-MOD-4, R-02-MOD-5).
func (t *translator) modularCall(c *parse.CallExpr) (T, bool) {
	if !t.proof || t.cr.ModularOps == nil {
		return nil, false
	}
	op := t.cr.ModularOps[c]
	if op == nil || (op.Kind != check.ModAhead && op.Kind != check.ModNearest && op.Kind != check.ModWithin) {
		return nil, false
	}
	n := 2
	if op.Kind == check.ModWithin {
		n = 3
	}
	if len(c.Args) != n {
		return nil, false
	}
	args := make([]T, n)
	for i, a := range c.Args {
		args[i] = t.expr(a.Value)
	}
	// the circle's type: the first point whose type sits on it (a literal
	// point has the plain type of its number)
	pt := t.typeOf(c.Args[0].Value)
	for _, a := range c.Args {
		if at := t.typeOf(a.Value); modScaleOf(at) != nil || isCyclicEnumTy(at) {
			pt = at
			break
		}
	}
	if op.Kind == check.ModWithin {
		if r, ok := t.withinUnfold(c, pt, args); ok {
			return r, true
		}
		return eOpaque(tyBoolean, args, modWithinWhy, "", true), true
	}
	nearest := op.Kind == check.ModNearest
	ty := t.differenceTy(pt, nearest, c)
	if ty == nil {
		ty = t.literalDifferenceTy(c, op.Scale, nearest)
	}
	if ty == nil {
		return nil, false
	}
	why := modAheadWhy
	if nearest {
		why = modNearestWhy
	}
	if r, ok := t.differenceFacts(c, pt, nearest, args); ok {
		return r, true
	}
	return eOpaque(ty, args, why, "", true), true
}

// differenceFacts: `ahead(p, to = p)` and `nearest(p, to = p)` are 0 on a
// circle of exact values, for p a name or a literal (the same term twice).
func (t *translator) differenceFacts(c *parse.CallExpr, pt *check.TypeInfo, nearest bool, args []T) (T, bool) {
	if !t.modExact(pt) || !t.sameSimpleOperand(c.Args[0].Value, c.Args[1].Value) {
		return nil, false
	}
	root := circleRoot(pt)
	if root.Kind == check.TkDecimal {
		return eVal(valDec(big.NewInt(0), root.DecScale)), true
	}
	return eVal(ctor("int", map[string]T{"n": num(big.NewInt(0))})), true
}

// modExact: the points of ti have exact values (an integer or a `delta`
// type), so the defining facts hold; on a `digits` type the sum is rounded.
func (t *translator) modExact(ti *check.TypeInfo) bool {
	if isCyclicEnumTy(ti) {
		return false
	}
	_, _, _, ok := circleSteps(ti)
	return ok
}

// withinUnfold: `within(p, a, to = b)` is `ahead(a, to = p) <= ahead(a, to
// = b)`. Where a and b are constants it is a pair of comparisons on p,
// which the prover narrows on: `a <= p and p <= b` for an arc that does not
// cross the cut, `a <= p or p <= b` for one that does. Anything else stays
// a Boolean of no known value.
func (t *translator) withinUnfold(c *parse.CallExpr, pt *check.TypeInfo, args []T) (T, bool) {
	if !t.modExact(pt) {
		return nil, false
	}
	lo, _, n, _ := circleSteps(pt)
	a, pa, okA := constUnits(args[1])
	b, pb, okB := constUnits(args[2])
	if !okA || !okB || pa != pb || pa != placesOf(circleRoot(pt)) {
		return nil, false
	}
	// the constants as residues (a literal written outside the cut reduces)
	red := func(v *big.Int) *big.Int {
		r := new(big.Int).Sub(v, lo)
		r.Mod(r, n)
		return r.Add(r, lo)
	}
	a, b = red(a), red(b)
	var av, bv T
	if circleRoot(pt).Kind == check.TkDecimal {
		av, bv = eVal(valDec(a, pa)), eVal(valDec(b, pa))
	} else {
		av, bv = eVal(ctor("int", map[string]T{"n": num(a)})), eVal(ctor("int", map[string]T{"n": num(b)}))
	}
	p := args[0]
	if a.Cmp(b) <= 0 {
		return ePrim("and", ePrim("le", av, p), ePrim("le", p, bv)), true
	}
	return ePrim("or", ePrim("le", av, p), ePrim("le", p, bv)), true
}

// compoundModular (proof mode): the result of `x += e` or `x -= e` on a
// point of a circle (R-02-MOD-3): `x = x + e`, reduced.
func (t *translator) compoundModular(x *parse.CompoundAssignStmt, sum T) T {
	if !t.proof || (x.Op != scan.PLUS_EQ && x.Op != scan.MINUS_EQ) {
		return sum
	}
	ti := t.typeOf(x.LHS)
	if sc := modScaleOf(ti); sc != nil {
		return t.reduceInto(x, ti, sc, sum)
	}
	return sum
}

// ---- defining facts (§7.15) -----------------------------------------------------

// modDef is a name bound to a difference of two points: `helm = nearest(p,
// to = q)` or `ahead(p, to = q)`, as long as no statement assigns the name,
// p or q (the operands are names or point literals).
type modDef struct {
	kind check.ModularOpKind
	p, q parse.Expr
	deps map[string]bool
}

// simpleOperand: the operand is a name or a point literal, whose value two
// reads of the same text agree on until the name is assigned.
func (t *translator) simpleOperand(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return t.cr.Refs[x] != nil
	case *parse.IntLiteral, *parse.RealLiteral:
		return t.cr.ModularOps[e] != nil && t.cr.ModularOps[e].Kind == check.ModReduce
	}
	return false
}

// sameSimpleOperand: a and b are the same name, or the same point literal.
func (t *translator) sameSimpleOperand(a, b parse.Expr) bool {
	if !t.simpleOperand(a) || !t.simpleOperand(b) {
		return false
	}
	if ia, ok := a.(*parse.IdentExpr); ok {
		ib, ok := b.(*parse.IdentExpr)
		return ok && t.cr.Refs[ia] == t.cr.Refs[ib]
	}
	if _, ok := b.(*parse.IdentExpr); ok {
		return false
	}
	ua, pa, oka := constUnits(t.expr(a))
	ub, pb, okb := constUnits(t.expr(b))
	return oka && okb && pa == pb && ua.Cmp(ub) == 0
}

func opDeps(es ...parse.Expr) map[string]bool {
	d := map[string]bool{}
	for _, e := range es {
		if id, ok := e.(*parse.IdentExpr); ok {
			d[id.Name.Name] = true
		}
	}
	return d
}

// differenceOf: the difference d as the two points it joins, directly (a
// call of `ahead` or `nearest`) or through a name bound to one.
func (t *translator) differenceOf(d parse.Expr) (p, q parse.Expr, ok bool) {
	switch x := d.(type) {
	case *parse.CallExpr:
		op := t.cr.ModularOps[x]
		if op == nil || (op.Kind != check.ModAhead && op.Kind != check.ModNearest) || len(x.Args) != 2 {
			return nil, nil, false
		}
		return x.Args[0].Value, x.Args[1].Value, true
	case *parse.IdentExpr:
		if def := t.modDefs[x.Name.Name]; def != nil {
			return def.p, def.q, true
		}
	}
	return nil, nil, false
}

// sumIsPoint: `p + d` where d is the difference from p to q (`ahead` or
// `nearest`, on exact values) is q: the defining fact
// p + ahead(p, to = q) == q (§7.15). The operands are names or point
// literals, and no statement between the difference's binding and here
// assigns them (modBefore, modAfter).
func (t *translator) sumIsPoint(x *parse.BinaryExpr) (T, bool) {
	if x.Op != scan.PLUS {
		return nil, false
	}
	ti := t.typeOf(x)
	if modScaleOf(ti) == nil || !t.modExact(ti) {
		return nil, false
	}
	for _, sides := range [2][2]parse.Expr{{x.Left, x.Right}, {x.Right, x.Left}} {
		point, diff := sides[0], sides[1]
		p, q, ok := t.differenceOf(diff)
		if !ok || !t.sameSimpleOperand(point, p) || !t.simpleOperand(q) {
			continue
		}
		qt := t.typeOf(q)
		if modScaleOf(qt) == nil || !sameCircle(modScaleOf(qt), modScaleOf(ti)) {
			continue
		}
		rq, rx := circleRoot(qt), circleRoot(ti)
		if rq.Kind != rx.Kind || rq.DecScale != rx.DecScale {
			continue
		}
		if id, ok := diff.(*parse.IdentExpr); ok {
			// the name's own type must hold the difference unrounded
			dt := t.typeOf(id)
			if dt == nil || dt.Kind != rx.Kind || dt.DecScale != rx.DecScale {
				continue
			}
		}
		return t.expr(q), true
	}
	return nil, false
}

// modAssigned: the names statement s may assign, bind or pass for mutation.
func modAssigned(s parse.Stmt) (names map[string]bool, everything bool) {
	names = map[string]bool{}
	root := func(e parse.Expr) {
		for e != nil {
			switch x := e.(type) {
			case *parse.IdentExpr:
				names[x.Name.Name] = true
				return
			case *parse.MemberExpr:
				e = x.Object
			case *parse.IndexExpr:
				e = x.Array
			default:
				return
			}
		}
	}
	parse.Walk(s, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.TypedVarDecl:
			names[x.Name.Name] = true
		case *parse.MutableVarDecl:
			names[x.Name.Name] = true
		case *parse.NameBindStmt:
			root(x.LHS)
		case *parse.CompoundAssignStmt:
			root(x.LHS)
		case *parse.DestructureStmt:
			for _, id := range x.Names {
				names[id.Name] = true
			}
		case *parse.ForStmt:
			names[x.Var.Name], names[x.Var2.Name] = true, true
			for _, id := range x.More {
				names[id.Name] = true
			}
		case *parse.CallExpr:
			for _, a := range x.Args {
				root(a.Value)
			}
			if m, ok := x.Func.(*parse.MemberExpr); ok {
				root(m.Object)
			}
		case *parse.NestedFuncStmt, *parse.SpawnStmt, *parse.SelectStmt, *parse.WithStmt, *parse.TryStmt:
			everything = true
		}
	})
	return names, everything
}

// modKill forgets each definition that s may invalidate.
func (t *translator) modKill(s parse.Stmt) {
	if len(t.modDefs) == 0 && !t.modOff {
		if _, all := modAssigned(s); !all {
			return
		}
	}
	names, all := modAssigned(s)
	if all {
		t.modDefs, t.modOff = nil, true
		return
	}
	for key, def := range t.modDefs {
		if names[key] {
			delete(t.modDefs, key)
			continue
		}
		for d := range def.deps {
			if names[d] {
				delete(t.modDefs, key)
				break
			}
		}
	}
}

// modBefore (proof mode, before s is translated): a loop body runs again
// after its own assignments, so what the loop assigns is not known inside it.
func (t *translator) modBefore(s parse.Stmt) {
	if !t.proof {
		return
	}
	switch s.(type) {
	case *parse.WhileStmt, *parse.ForStmt, *parse.LoopStmt:
		t.modKill(s)
	}
}

// modAfter (proof mode, after s is translated): forget what s assigned, then
// remember the difference s binds to a name.
func (t *translator) modAfter(s parse.Stmt) {
	if !t.proof {
		return
	}
	t.modKill(s)
	if t.modOff {
		return
	}
	var name string
	var init parse.Expr
	switch x := s.(type) {
	case *parse.TypedVarDecl:
		name, init = x.Name.Name, x.Init
	case *parse.MutableVarDecl:
		name, init = x.Name.Name, x.Init
	case *parse.NameBindStmt:
		if id, ok := x.LHS.(*parse.IdentExpr); ok {
			name, init = id.Name.Name, x.RHS
		}
	}
	call, ok := init.(*parse.CallExpr)
	if name == "" || !ok {
		return
	}
	op := t.cr.ModularOps[call]
	if op == nil || (op.Kind != check.ModAhead && op.Kind != check.ModNearest) || len(call.Args) != 2 {
		return
	}
	p, q := call.Args[0].Value, call.Args[1].Value
	if !t.simpleOperand(p) || !t.simpleOperand(q) || opDeps(p, q)[name] {
		return
	}
	if t.modDefs == nil {
		t.modDefs = map[string]*modDef{}
	}
	t.modDefs[name] = &modDef{kind: op.Kind, p: p, q: q, deps: opDeps(p, q)}
}
