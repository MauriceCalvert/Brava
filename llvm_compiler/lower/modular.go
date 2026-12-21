package lower

import (
	"fmt"
	"math"
	"math/big"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
	"bravac/scan"
)

// Modular scales (docs/spec/design/modular_scales_design.md §7.7, §7.8,
// §7.14; finding #2635 item 4; R-02-MOD-3 to R-02-MOD-6).
//
// The checker records each operation of the erased program that moves a
// point on a circle or measures one (check.CheckResult.ModularOps); the OIR
// builder (oir/modular.go) gives it a "modular" primitive that cannot
// raise, and this file writes it. A point is its residue in the
// representation its type has without the scale (R-02-UNIT-11): an integer
// in a 64-bit (or, past the word, 128-bit) register, a `delta` count of
// steps in 128 bits, a `digits` value in a double. The reduction after
// `p + d` is the only code a move adds:
//
//	period 2^n                      one `and` (the `add` before it wraps by itself)
//	|sum| proven inside (-P, 2P)    a compare and a conditional add or subtract of P each
//	integer or delta, otherwise     one `srem` and one conditional add of P
//	digits, otherwise               the exact remainder, then a conditional add of P
//
// `centred` residues take one more compare. The differences cost less than
// the moves, as two residues are never a whole period apart: `ahead` is a
// subtract and a conditional add (the bare `and` on a 2^n period),
// `nearest` is `ahead` and one compare (a tie, exactly opposite, is +P/2,
// §7.4) and `within` two `ahead`s and a compare. None of these emits a
// panic, a call or a check, so a loop that walks a ring buffer stays a loop
// LLVM can vectorise; only the exact remainder on a `digits` type is a loop
// (modRemHelper) and is not emitted where the amount is a constant inside
// one period.

// modCircle is a circle in the representation of the value it measures.
type modCircle struct {
	w       string   // the register type of a point: i64, i128 or double
	p       *big.Int // the period in steps (integers and `delta`)
	fp      float64  // the period (`digits`)
	single  bool     // binary32 arithmetic
	centred bool
	// the first and the last residue, in steps
	lo, hi *big.Int
}

func (c modCircle) real() bool { return c.w == "double" }

// pow2 reports whether the period is a power of two, 2^n with n >= 1.
func (c modCircle) pow2() bool {
	return c.p != nil && c.p.Sign() > 0 && c.p.BitLen() >= 2 && new(big.Int).And(c.p, new(big.Int).Sub(c.p, big.NewInt(1))).Sign() == 0
}

var bigTwo62 = new(big.Int).Lsh(big.NewInt(1), 62)

// modCircleFor builds the circle of the scale sc (or the cyclic
// enumeration enum) for points held as vals, the types tis naming the
// steps of a `delta` and the precision of a `digits` type.
func (e *oirEmitter) modCircleFor(sc *check.Scale, enum *check.TypeInfo, tis []*check.TypeInfo, vals []value) modCircle {
	var c modCircle
	if enum != nil {
		c.w = "i64"
		c.p = big.NewInt(int64(len(enum.EnumNames)))
		c.lo, c.hi = big.NewInt(0), new(big.Int).Sub(c.p, big.NewInt(1))
		return c
	}
	if sc == nil || !sc.Modular() {
		e.refuse("modular-scale")
	}
	c.centred = sc.Centred
	dec := -1
	for _, ti := range tis {
		if ti == nil {
			continue
		}
		if ti.Kind == check.TkDecimal && dec < 0 {
			dec = ti.DecScale
		}
		if check.IsSingle(ti) {
			c.single = true
		}
	}
	for _, v := range vals {
		switch {
		case v.ty == "double":
			c.w = "double"
		case v.ty == "i128" && c.w == "":
			c.w = "i128"
		}
	}
	if dec >= 0 && c.w != "double" {
		c.w = "i128"
	}
	if c.w == "" {
		c.w = "i64"
	}
	if c.real() {
		c.fp = check.ModularPeriodReal(sc, c.single)
		return c
	}
	q, ok := check.ModularPeriod(sc)
	if !ok {
		e.refuse("modular-period-irrational")
	}
	if dec > 0 && c.w == "i128" {
		q = new(big.Rat).Mul(q, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(dec)), nil)))
	}
	if !q.IsInt() || q.Sign() <= 0 {
		e.refuse("modular-grid")
	}
	c.p = new(big.Int).Set(q.Num())
	if c.w == "i64" && c.p.Cmp(bigTwo62) > 0 {
		c.w = "i128"
	}
	if c.centred {
		c.hi = new(big.Int).Rsh(c.p, 1)
		c.lo = new(big.Int).Sub(c.hi, c.p)
		c.lo.Add(c.lo, big.NewInt(1))
	} else {
		c.lo, c.hi = big.NewInt(0), new(big.Int).Sub(c.p, big.NewInt(1))
	}
	return c
}

// ---------------------------------------------------------------------
// Emission helpers
// ---------------------------------------------------------------------

func (e *oirEmitter) mbin(op, w, a, b string) string {
	r := e.reg()
	e.emit("%s = %s %s %s, %s", r, op, w, a, b)
	return r
}

func (e *oirEmitter) mcmp(pred, w, a, b string) string {
	r := e.reg()
	e.emit("%s = icmp %s %s %s, %s", r, pred, w, a, b)
	return r
}

func (e *oirEmitter) msel(w, c, a, b string) string {
	r := e.reg()
	e.emit("%s = select i1 %s, %s %s, %s %s", r, c, w, a, w, b)
	return r
}

// mwiden reads v at the width w (a narrow value is sign-extended, an
// enumeration's ordinal or a Byte zero-extended by the caller).
func (e *oirEmitter) mwiden(v value, w string) string {
	if v.ty == w {
		return v.reg
	}
	if w == "i128" && v.ty == "i64" {
		return e.l.liftI128(v, false)
	}
	if w == "i64" && v.ty == "i128" {
		r := e.reg()
		e.emit("%s = trunc i128 %s to i64", r, v.reg)
		return r
	}
	if isIntType(v.ty) && isIntType(w) {
		r := e.reg()
		op := "zext"
		if v.ty == "i1" {
			op = "zext"
		}
		e.emit("%s = %s %s %s to %s", r, op, v.ty, v.reg, w)
		return r
	}
	e.refuse("modular-operand-%s-%s", v.ty, w)
	return ""
}

// mordinal reads an enumeration's ordinal as a word.
func (e *oirEmitter) mordinal(v value) value {
	if v.ty == "i64" {
		return v
	}
	r := e.reg()
	e.emit("%s = zext %s %s to i64", r, v.ty, v.reg)
	return value{reg: r, ty: "i64"}
}

// mreduceInt reduces v, at the width w, into the residues of c. lo..hi is
// the interval v is known to lie in (known).
func (e *oirEmitter) mreduceInt(c modCircle, w, v string, lo, hi *big.Int, known bool) string {
	P := c.p.String()
	r := v
	switch {
	case c.pow2():
		// the sum wraps by itself (two's complement is the circle of 2^64):
		// one `and` keeps the low bits
		r = e.mbin("and", w, v, new(big.Int).Sub(c.p, big.NewInt(1)).String())
	case known && lo.Cmp(new(big.Int).Neg(c.p)) > 0 && hi.Cmp(new(big.Int).Lsh(c.p, 1)) < 0:
		// a point and an amount inside one period: no remainder
		if hi.Cmp(c.p) >= 0 {
			r = e.msel(w, e.mcmp("sge", w, r, P), e.mbin("sub", w, r, P), r)
		}
		if lo.Sign() < 0 {
			r = e.msel(w, e.mcmp("slt", w, r, "0"), e.mbin("add", w, r, P), r)
		}
	default:
		m := e.mbin("srem", w, v, P)
		r = e.msel(w, e.mcmp("slt", w, m, "0"), e.mbin("add", w, m, P), m)
	}
	if c.centred {
		r = e.msel(w, e.mcmp("sgt", w, r, c.hi.String()), e.mbin("sub", w, r, P), r)
	}
	return r
}

// mfit brings a register of width w to the register type want.
func (e *oirEmitter) mfit(r, w, want string) value {
	if w == want || want == "" {
		return value{reg: r, ty: w}
	}
	return value{reg: e.mwiden(value{reg: r, ty: w}, want), ty: want}
}

// mbounds is the interval the operand x, held in v, lies in, in the steps
// of the circle's grid (dec is the `delta` scale, 0 otherwise). A literal
// is its own value; a read of a variable, a member or an element is within
// its declared type; any other expression is what the interval analysis
// proves. The type of the variable that holds a literal's value is the
// slot's, not the literal's, and is not read.
func (e *oirEmitter) mbounds(x parse.Expr, v value, dec int) (lo, hi *big.Int, ok bool) {
	if n, isInt := new(big.Int).SetString(strings.ReplaceAll(v.reg, "_", ""), 10); isInt {
		return n, new(big.Int).Set(n), true
	}
	if x == nil {
		return nil, nil, false
	}
	if n, erased := check.ErasedQuantity(x); erased {
		x = n
	}
	scale := new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(dec)), nil))
	var lit func(parse.Expr) (*big.Rat, bool)
	lit = func(x parse.Expr) (*big.Rat, bool) {
		switch l := x.(type) {
		case *parse.IntLiteral:
			q, ok := new(big.Rat).SetString(strings.ReplaceAll(l.Text, "_", ""))
			return q, ok
		case *parse.RealLiteral:
			q, ok := new(big.Rat).SetString(strings.ReplaceAll(l.Text, "_", ""))
			return q, ok
		case *parse.UnaryExpr:
			if l.Op == scan.MINUS {
				if q, ok := lit(l.X); ok {
					return new(big.Rat).Neg(q), true
				}
			}
		}
		return nil, false
	}
	if q, isLit := lit(x); isLit {
		q = new(big.Rat).Mul(q, scale)
		if !q.IsInt() {
			return nil, nil, false
		}
		return new(big.Int).Set(q.Num()), new(big.Int).Set(q.Num()), true
	}
	switch x.(type) {
	case *parse.IdentExpr, *parse.MemberExpr, *parse.IndexExpr:
		ti := unwrapRefTI(e.l.cr.TypeOf[x])
		if ti == nil {
			break
		}
		switch {
		case ti.Kind == check.TkRange && ti.BoundsExact && !check.IsWide(ti) && !check.IsWord(ti) && v.ty == "i64" && dec == 0:
			return big.NewInt(ti.Low), big.NewInt(ti.High), true
		case ti.Kind == check.TkDecimal && ti.ExactLow != nil && ti.ExactHigh != nil && ti.DecScale == dec:
			l, h := new(big.Rat).Mul(ti.ExactLow, scale), new(big.Rat).Mul(ti.ExactHigh, scale)
			if l.IsInt() && h.IsInt() {
				return new(big.Int).Set(l.Num()), new(big.Int).Set(h.Num()), true
			}
		}
	default:
		if v.ty == "i64" && dec == 0 {
			if iv, known := check.IntIntervalOf(e.l.cr, x); known && iv.Lo != nil && iv.Hi != nil {
				return iv.Lo, iv.Hi, true
			}
		}
	}
	return nil, nil, false
}

func unwrapRefTI(ti *check.TypeInfo) *check.TypeInfo {
	for ti != nil && ti.Kind == check.TkRef && ti.Elem != nil {
		ti = ti.Elem
	}
	return ti
}

// ---------------------------------------------------------------------
// The primitive
// ---------------------------------------------------------------------

// modularTI is the type of the result of the "modular" instruction in.
func (e *oirEmitter) modularTI(in *oir.Instr) *check.TypeInfo {
	x, ok := in.Src.(parse.Expr)
	if !ok {
		e.refuse("modular-src")
	}
	op := e.l.cr.ModularOps[x]
	if op == nil {
		e.refuse("modular-op")
	}
	switch op.Kind {
	case check.ModWithin:
		return boolTI
	case check.ModAhead, check.ModNearest:
		if len(in.Args) > 0 {
			if at := unwrapRefTI(e.ti[in.Args[0].V]); at != nil {
				if at.Kind == check.TkEnum {
					return integralTI
				}
				if at.Kind == check.TkRange || at.Kind == check.TkDecimal || at.Kind == check.TkReal || at.Kind == check.TkIntegral {
					return at
				}
			}
		}
		return integralTI
	}
	switch op.Kind {
	case check.ModAdd, check.ModSub:
		// the type of the point side
		for _, a := range in.Args {
			if at := unwrapRefTI(e.ti[a.V]); at != nil && check.ModularScaleOf(at) != nil {
				return at
			}
		}
	case check.ModConvert:
		if cv := check.ExactConversionOf(e.l.cr, x); cv != nil && cv.Kind == check.ExactBind && cv.Target != nil {
			return cv.Target
		}
		fallthrough
	case check.ModReduce:
		// the reading's own representation: a literal's type is the
		// universal real one, its value is held as the slot holds it
		if len(in.Args) == 1 {
			if at := unwrapRefTI(e.ti[in.Args[0].V]); at != nil && (at.Kind == check.TkDecimal || at.Kind == check.TkRange || at.Kind == check.TkIntegral || at.Kind == check.TkReal) {
				return at
			}
		}
	}
	if ti := e.exprTI(x); ti != nil {
		return ti
	}
	return integralTI
}

// modular writes one "modular" instruction.
func (e *oirEmitter) modular(in *oir.Instr) {
	x := in.Src.(parse.Expr)
	op := e.l.cr.ModularOps[x]
	if op == nil {
		e.refuse("modular-op")
	}
	vals := make([]value, len(in.Args))
	tis := make([]*check.TypeInfo, len(in.Args))
	for i, a := range in.Args {
		vals[i], tis[i] = e.plain(a.V)
	}
	out := in.T[0]
	switch op.Kind {
	case check.ModAdd, check.ModSub, check.ModReduce, check.ModConvert:
		if e.modOut == nil {
			e.modOut = map[int]*check.Scale{}
		}
		e.modOut[out] = op.Scale
	}
	switch op.Kind {
	case check.ModAdd, check.ModSub:
		e.store(out, e.modMove(x.(*parse.BinaryExpr), op, vals, tis, out))
	case check.ModAhead, check.ModNearest, check.ModWithin:
		e.store(out, e.modDifference(x.(*parse.CallExpr), op, vals, tis, out))
	case check.ModReduce, check.ModConvert:
		e.store(out, e.modReading(x, op, vals, tis, out))
	default:
		e.refuse("modular-kind")
	}
}

// modScaleOf is the scale of the circle an operation works on: the one the
// checker recorded, else (in a generic body, where it is the type
// parameter's) the one of the operands' types in this instance.
func (e *oirEmitter) modScaleOf(op *check.ModularOp, tis []*check.TypeInfo) (*check.Scale, *check.TypeInfo) {
	var enum *check.TypeInfo
	for _, ti := range tis {
		if ti = unwrapRefTI(ti); ti != nil && ti.Kind == check.TkEnum {
			enum = ti
		}
	}
	if enum != nil {
		return nil, enum
	}
	if op.Scale != nil {
		return op.Scale, nil
	}
	for _, ti := range tis {
		if sc := check.ModularScaleOf(ti); sc != nil {
			return sc, nil
		}
	}
	return nil, nil
}

// modMove is `p + d`, `d + p` and `p - d`.
func (e *oirEmitter) modMove(x *parse.BinaryExpr, op *check.ModularOp, vals []value, tis []*check.TypeInfo, out int) value {
	if len(vals) != 2 {
		e.refuse("modular-args")
	}
	// the point side
	pi := 0
	if check.ModularScaleOf(unwrapRefTI(tis[0])) == nil {
		pi = 1
	}
	if pi == 1 && op.Kind == check.ModSub {
		e.refuse("modular-amount-minus-point")
	}
	di := 1 - pi
	sc := op.Scale
	if sc == nil {
		sc = check.ModularScaleOf(unwrapRefTI(tis[pi]))
	}
	c := e.modCircleFor(sc, nil, []*check.TypeInfo{unwrapRefTI(tis[pi]), unwrapRefTI(tis[di])}, vals)
	want := e.ll[out]
	p, d := vals[pi], vals[di]
	if c.real() {
		return e.modMoveReal(c, p, d, op.Kind == check.ModSub)
	}
	dec := 0
	if t := unwrapRefTI(tis[pi]); t != nil && t.Kind == check.TkDecimal {
		dec = t.DecScale
	}
	var dx parse.Expr
	if di == 1 {
		dx = x.Right
	} else {
		dx = x.Left
	}
	dlo, dhi, known := e.mbounds(dx, d, dec)
	if known && op.Kind == check.ModSub {
		dlo, dhi = new(big.Int).Neg(dhi), new(big.Int).Neg(dlo)
	}
	w := c.w
	if !c.pow2() {
		// the sum must not overflow the register (a power of two wraps as it
		// is: the bits above the period are dropped)
		if known {
			lo := new(big.Int).Add(c.lo, dlo)
			hi := new(big.Int).Add(c.hi, dhi)
			lim := new(big.Int).Lsh(big.NewInt(1), 62)
			if w == "i64" && (lo.CmpAbs(lim) > 0 || hi.CmpAbs(lim) > 0) {
				w = "i128"
			}
		} else if w == "i64" {
			w = "i128"
		}
	}
	if d.ty == "i128" || p.ty == "i128" {
		w = "i128"
	}
	a := e.mwiden(p, w)
	b := e.mwiden(d, w)
	opn := "add"
	if op.Kind == check.ModSub {
		opn = "sub"
	}
	s := e.mbin(opn, w, a, b)
	var lo, hi *big.Int
	if known {
		lo, hi = new(big.Int).Add(c.lo, dlo), new(big.Int).Add(c.hi, dhi)
	}
	r := e.mreduceInt(c, w, s, lo, hi, known)
	return e.mfit(r, w, want)
}

// ---------------------------------------------------------------------
// `digits` points
// ---------------------------------------------------------------------

// mdconst is a double constant in the immediate's spelling.
func mdconst(f float64) string { return fmt.Sprintf("0x%016X", math.Float64bits(f)) }

// mdparse reads a double immediate.
func mdparse(reg string) (float64, bool) {
	if strings.HasPrefix(reg, "0x") || strings.HasPrefix(reg, "0X") {
		u, err := strconv.ParseUint(reg[2:], 16, 64)
		if err != nil {
			return 0, false
		}
		return math.Float64frombits(u), true
	}
	f, err := strconv.ParseFloat(strings.ReplaceAll(reg, "_", ""), 64)
	return f, err == nil
}

func (e *oirEmitter) mfbin(op, a, b string, single bool) string {
	r := e.reg()
	e.emit("%s = %s double %s, %s", r, op, a, b)
	if single {
		return e.l.roundSingle(r)
	}
	return r
}

func (e *oirEmitter) mfcmp(pred, a, b string) string {
	r := e.reg()
	e.emit("%s = fcmp %s double %s, %s", r, pred, a, b)
	return r
}

func (e *oirEmitter) mfsel(c, a, b string) string {
	r := e.reg()
	e.emit("%s = select i1 %s, double %s, double %s", r, c, a, b)
	return r
}

// modRemHelper: the exact remainder of x by p > 0, with the sign of x (the
// `frem` of IEEE arithmetic, which LLVM would lower to a call of the C
// library's fmod: none is linked, R-00-NOC-1). r is |x|; while r >= p the
// largest p * 2^m not past r is subtracted, an exact step (Sterbenz) that
// at least halves r, so the loop ends after the difference of the two
// exponents, squared, steps at worst.
var modRemHelper = `define private double @brava_modular_rem(double %x, double %p) {
entry:
  %ax = call double @llvm.fabs.f64(double %x)
  br label %outer
outer:
  %r = phi double [ %ax, %entry ], [ %r2, %sub ]
  %go = fcmp oge double %r, %p
  br i1 %go, label %grow, label %done
grow:
  %t = phi double [ %p, %outer ], [ %t2, %grow ]
  %t2 = fmul double %t, 2.0
  %c = fcmp ole double %t2, %r
  br i1 %c, label %grow, label %sub
sub:
  %r2 = fsub double %r, %t
  br label %outer
done:
  %neg = fcmp olt double %x, 0.0
  %nr = fneg double %r
  %res = select i1 %neg, double %nr, double %r
  ret double %res
}
`

func (e *oirEmitter) ensureModRem() {
	for _, g := range e.l.b.Mod.Globals {
		if g == modRemHelper {
			return
		}
	}
	e.l.ensureLLVMDecl("@llvm.fabs.f64", "double @llvm.fabs.f64(double)")
	e.l.b.Mod.AddGlobal(modRemHelper)
}

// mrealCut reads r, in [0, P] after a conditional add, with a result that
// rounded up to P as the cut (§7.8).
func (e *oirEmitter) mrealCentre(c modCircle, r string) string {
	if !c.centred {
		return r
	}
	half := mdconst(c.fp / 2)
	return e.mfsel(e.mfcmp("ogt", r, half), e.mfbin("fsub", r, mdconst(c.fp), c.single), r)
}

// mreduceReal reduces the IEEE sum s into the residues; small is set where
// s is known to lie in (-P, 2P).
func (e *oirEmitter) mreduceReal(c modCircle, s string, small bool) string {
	P := mdconst(c.fp)
	var r string
	if small {
		r = e.mfsel(e.mfcmp("oge", s, P), e.mfbin("fsub", s, P, c.single), s)
	} else {
		e.ensureModRem()
		m := e.reg()
		e.emit("%s = call double @brava_modular_rem(double %s, double %s)", m, s, P)
		r = m
	}
	neg := e.mfcmp("olt", r, "0.0")
	r = e.mfsel(neg, e.mfbin("fadd", r, P, c.single), r)
	// a sum that rounds up to P is the cut
	r = e.mfsel(e.mfcmp("oge", r, P), "0.0", r)
	return e.mrealCentre(c, r)
}

func (e *oirEmitter) modMoveReal(c modCircle, p, d value, minus bool) value {
	op := "fadd"
	if minus {
		op = "fsub"
	}
	s := e.mfbin(op, p.reg, d.reg, c.single)
	small := false
	if f, ok := mdparse(d.reg); ok && math.Abs(f) < c.fp {
		small = true
	}
	return value{reg: e.mreduceReal(c, s, small), ty: "double"}
}

// ---------------------------------------------------------------------
// ahead, nearest, within
// ---------------------------------------------------------------------

// maheadInt is how far to walk forward from p to q: [0, P).
func (e *oirEmitter) maheadInt(c modCircle, w, p, q string) string {
	d := e.mbin("sub", w, q, p)
	if c.pow2() {
		return e.mbin("and", w, d, new(big.Int).Sub(c.p, big.NewInt(1)).String())
	}
	return e.msel(w, e.mcmp("slt", w, d, "0"), e.mbin("add", w, d, c.p.String()), d)
}

// maheadReal is the same difference, plus P where it is negative; a sum
// that rounds up to P is the greatest value of the format below P (§7.8).
func (e *oirEmitter) maheadReal(c modCircle, p, q string) string {
	P := mdconst(c.fp)
	d := e.mfbin("fsub", q, p, c.single)
	neg := e.mfcmp("olt", d, "0.0")
	s := e.mfsel(neg, e.mfbin("fadd", d, P, c.single), d)
	var below float64
	if c.single {
		below = float64(math.Nextafter32(float32(c.fp), float32(math.Inf(-1))))
	} else {
		below = math.Nextafter(c.fp, math.Inf(-1))
	}
	return e.mfsel(e.mfcmp("oge", s, P), mdconst(below), s)
}

// modDifference is `ahead`, `nearest` and `within`.
func (e *oirEmitter) modDifference(x *parse.CallExpr, op *check.ModularOp, vals []value, tis []*check.TypeInfo, out int) value {
	want := 2
	if op.Kind == check.ModWithin {
		want = 3
	}
	if len(vals) != want {
		e.refuse("modular-args")
	}
	sc, enum := e.modScaleOf(op, tis)
	for i := range vals {
		if enum != nil {
			vals[i] = e.mordinal(vals[i])
		}
	}
	cts := make([]*check.TypeInfo, len(tis))
	for i, t := range tis {
		cts[i] = unwrapRefTI(t)
	}
	c := e.modCircleFor(sc, enum, cts, vals)
	if c.real() {
		return e.modDifferenceReal(c, op, vals)
	}
	// the points are residues: their differences stay inside two periods
	w := c.w
	for _, v := range vals {
		if v.ty == "i128" {
			w = "i128"
		}
	}
	rg := make([]string, len(vals))
	for i, v := range vals {
		rg[i] = e.mwiden(v, w)
	}
	hi := new(big.Int).Rsh(c.p, 1).String()
	P := c.p.String()
	switch op.Kind {
	case check.ModAhead:
		return e.mfit(e.maheadInt(c, w, rg[0], rg[1]), w, e.ll[out])
	case check.ModNearest:
		a := e.maheadInt(c, w, rg[0], rg[1])
		r := e.msel(w, e.mcmp("sgt", w, a, hi), e.mbin("sub", w, a, P), a)
		return e.mfit(r, w, e.ll[out])
	default: // within(p, a, to = b)
		ap := e.maheadInt(c, w, rg[1], rg[0])
		ab := e.maheadInt(c, w, rg[1], rg[2])
		return value{reg: e.mcmp("sle", w, ap, ab), ty: "i1"}
	}
}

func (e *oirEmitter) modDifferenceReal(c modCircle, op *check.ModularOp, vals []value) value {
	for _, v := range vals {
		if v.ty != "double" {
			e.refuse("modular-real-operand-%s", v.ty)
		}
	}
	P := mdconst(c.fp)
	half := mdconst(c.fp / 2)
	switch op.Kind {
	case check.ModAhead:
		return value{reg: e.maheadReal(c, vals[0].reg, vals[1].reg), ty: "double"}
	case check.ModNearest:
		// the difference rounded once, then moved by P where it lies outside
		// (-P/2, P/2]: exact, so a small gap across the cut keeps the full
		// precision of the subtraction
		d := e.mfbin("fsub", vals[1].reg, vals[0].reg, c.single)
		over := e.mfsel(e.mfcmp("ogt", d, half), e.mfbin("fsub", d, P, c.single), d)
		negHalf := mdconst(-c.fp / 2)
		r := e.mfsel(e.mfcmp("ole", over, negHalf), e.mfbin("fadd", over, P, c.single), over)
		return value{reg: r, ty: "double"}
	default:
		ap := e.maheadReal(c, vals[1].reg, vals[0].reg)
		ab := e.maheadReal(c, vals[1].reg, vals[2].reg)
		return value{reg: e.mfcmp("ole", ap, ab), ty: "i1"}
	}
}

// ---------------------------------------------------------------------
// n * S and p to S
// ---------------------------------------------------------------------

// modReading is `n * S` (the residue of n) and `p to S` between circles
// (the reading of p on S, reduced into its residues).
func (e *oirEmitter) modReading(x parse.Expr, op *check.ModularOp, vals []value, tis []*check.TypeInfo, out int) value {
	if len(vals) != 1 {
		e.refuse("modular-args")
	}
	v := vals[0]
	want := e.ll[out]
	// the type the reading lands in: the node's own, else the slot's
	var cands []*check.TypeInfo
	cands = append(cands, e.exprTI(x), e.ti[out])
	if cv := check.ExactConversionOf(e.l.cr, x); cv != nil && cv.Kind == check.ExactBind {
		// the stored integer of the operand times K, plus C (R-02-SCALE-4)
		n := e.l.exactStored(v, cv.Src)
		if cv.K.Cmp(big.NewInt(1)) != 0 {
			n = e.mbin("mul", "i128", n, cv.K.String())
		}
		if c := cv.Offset(); c.Sign() != 0 {
			n = e.mbin("add", "i128", n, c.String())
		}
		c := e.modCircleFor(op.Scale, nil, append([]*check.TypeInfo{cv.Target}, cands...), []value{{reg: n, ty: "i128"}})
		if c.real() {
			e.refuse("modular-conversion-real")
		}
		var lo, hi *big.Int
		known := false
		slo, shi := storedBoundsOf(cv.Src)
		if slo != nil {
			lo = new(big.Int).Add(new(big.Int).Mul(slo, cv.K), cv.Offset())
			hi = new(big.Int).Add(new(big.Int).Mul(shi, cv.K), cv.Offset())
			known = true
		}
		r := e.mreduceInt(c, "i128", n, lo, hi, known)
		return e.mfit(r, "i128", want)
	}
	c := e.modCircleFor(op.Scale, nil, append(cands, tis...), []value{v})
	if c.real() {
		if v.ty != "double" {
			e.refuse("modular-real-operand-%s", v.ty)
		}
		return value{reg: e.mreduceReal(c, v.reg, false), ty: "double"}
	}
	w := c.w
	if v.ty == "i128" {
		w = "i128"
	}
	var xe parse.Expr = x
	if n, ok := check.ErasedQuantity(x); ok {
		xe = n
	}
	dec := 0
	for _, t := range cands {
		if t = unwrapRefTI(t); t != nil && t.Kind == check.TkDecimal {
			dec = t.DecScale
			break
		}
	}
	lo, hi, known := e.mbounds(xe, v, dec)
	r := e.mreduceInt(c, w, e.mwiden(v, w), lo, hi, known)
	return e.mfit(r, w, want)
}

// storedBoundsOf is the interval of the stored integers of a type (the
// count of steps of a `delta`), nil where it is not known.
func storedBoundsOf(ti *check.TypeInfo) (lo, hi *big.Int) {
	ti = unwrapRefTI(ti)
	if ti == nil {
		return nil, nil
	}
	switch {
	case ti.Kind == check.TkRange && ti.BoundsExact && !check.IsWide(ti):
		return big.NewInt(ti.Low), big.NewInt(ti.High)
	case ti.Kind == check.TkDecimal && ti.ExactLow != nil && ti.ExactHigh != nil:
		f := new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(ti.DecScale)), nil))
		l, h := new(big.Rat).Mul(ti.ExactLow, f), new(big.Rat).Mul(ti.ExactHigh, f)
		if l.IsInt() && h.IsInt() {
			return new(big.Int).Set(l.Num()), new(big.Int).Set(h.Num())
		}
	}
	return nil, nil
}

// modularCallLiterals gives the literal points of `ahead`, `nearest` and
// `within` the scale of the `delta` point beside them, as the operands of a
// sum have (deltaLiterals): `nearest(course, to = 10.0 * Compass)` reads
// its 10.0 in the steps of course.
func (e *oirEmitter) modularCallLiterals(call *parse.CallExpr) {
	if op := e.l.cr.ModularOps[call]; op == nil || (op.Kind != check.ModAhead && op.Kind != check.ModNearest && op.Kind != check.ModWithin) {
		return
	}
	var ctx *check.TypeInfo
	for _, a := range call.Args {
		if t := unwrapRefTI(e.exprTI(a.Value)); t != nil && t.Kind == check.TkDecimal {
			if _, lit := stripNeg(a.Value).(*parse.RealLiteral); !lit {
				ctx = t
				break
			}
		}
	}
	if ctx == nil {
		return
	}
	for _, a := range call.Args {
		switch lit := stripNeg(a.Value).(type) {
		case *parse.IntLiteral, *parse.RealLiteral:
			if _, seen := e.deltaLit[lit.(parse.Expr)]; !seen {
				e.deltaLit[lit.(parse.Expr)] = ctx
			}
		}
	}
}

func stripNeg(x parse.Expr) parse.Expr {
	if u, ok := x.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
		return u.X
	}
	return x
}

// modularAmountContext is the `delta` or `digits` type of the amount `ahead(p, to = q)`
// or `nearest(p, to = q)` yields, the type of its points: in a generic
// instance the checker types the amount a plain number, and a literal it is
// compared with is read at the steps of the points.
func (e *oirEmitter) modularAmountContext(x parse.Expr) *check.TypeInfo {
	call, ok := x.(*parse.CallExpr)
	if !ok || len(call.Args) == 0 {
		return nil
	}
	if op := e.l.cr.ModularOps[call]; op == nil || (op.Kind != check.ModAhead && op.Kind != check.ModNearest) {
		return nil
	}
	if t := unwrapRefTI(e.exprTI(call.Args[0].Value)); t != nil && (t.Kind == check.TkDecimal || t.Kind == check.TkReal) {
		return t
	}
	return nil
}
