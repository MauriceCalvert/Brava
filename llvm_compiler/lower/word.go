package lower

// word.go — unsigned 64-bit word values (finding #506).
//
// A range inside 0..2**64-1 whose upper bound passes int64 (Bits.Word64)
// is stored as the unsigned 64-bit word: its i64
// register reads 0..2**64-1 (check.IsWord). Every other integer reads
// signed. Integer arithmetic is exact (R-02-INT_RANGE-3): an operation
// mixing the two readings, or one whose result can pass 64 bits, is
// evaluated at 128 bits with each operand lifted by its own reading (zext
// for a word, sext otherwise), and the value is range-checked only where
// it is bound (R-02-ARITH-4).

import (
	"bravac/lower/facts"
	"fmt"
	"math/big"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
)

// isWordExpr reports whether e's i64 value reads unsigned: e has a word
// type, or e is an integer literal past int64 inside the word
// (`0xFFFF_FFFF_FFFF_FFFF`, whose i64 immediate is the bit pattern).
func (l *lowerer) isWordExpr(e parse.Expr) bool {
	if lit, ok := e.(*parse.IntLiteral); ok {
		v, ok := new(big.Int).SetString(strings.ReplaceAll(lit.Text, "_", ""), 0)
		return ok && !v.IsInt64() && v.IsUint64()
	}
	ti := l.cr.TypeOf[e]
	if ti == nil || ti.Kind == check.TkBad {
		// A query element the checker leaves untyped (dslPermissive)
		// has the element's type (finding #1148: `where(e > w)` over
		// a List(Word64) compared signed).
		if dt := l.dslIdentTypeOf(e); dt != nil {
			ti = dt
		}
	}
	return check.IsWord(ti)
}

// liftI128 widens an integer value to i128 by its reading: zero-extended
// when unsigned, sign-extended otherwise.
func (l *lowerer) liftI128(v value, unsigned bool) string {
	switch {
	case v.ty == "i128":
		return v.reg
	case !isIntType(v.ty):
		v = value{reg: coerce(l.b, v, "i64"), ty: "i64"}
	}
	ext := "sext"
	if unsigned || v.ty == "i1" {
		ext = "zext"
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = %s %s %s to i128", r, ext, v.ty, v.reg)
	return r
}

// boundsI128 returns the exact inclusive bounds of a bounded integer type
// — a word type, a range, Byte, ... (boundsOf) — or ok = false.
func boundsI128(ti *check.TypeInfo) (lo, hi *big.Int, ok bool) {
	if lo, hi, ok := check.ExactBounds(ti); ok {
		return lo, hi, true
	}
	if lo, hi, ok := hwIntBounds(ti); ok {
		return lo, hi, true
	}
	if a, b, ok := boundsOf(ti); ok {
		return big.NewInt(a), big.NewInt(b), true
	}
	return nil, nil, false
}

// isHwUint64 reports Hardware.Uint64 (R-17-HW-2): the declared range
// 0 .. 2**64 - 1, stored as the 64-bit word and read unsigned. Its bounds
// pass the signed word, so it carries no TkRange bounds; it is no word
// range either (IsWord: its arithmetic is modular, R-17-HW-3).
func isHwUint64(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkIntegral && ti.HwBits == 64 && !ti.HwSigned && ti.WordHigh == 0 && ti.HardwareName == "Uint64"
}

// hwIntBounds are the exact bounds of a Hardware fixed-width integer
// (§17.21) from its width and signedness: Uint64's 0 .. 2 ** 64 - 1,
// which its bound-less TkIntegral model (check/universe.go) cannot carry,
// so a word value past the signed word converts to it exactly.
func hwIntBounds(ti *check.TypeInfo) (lo, hi *big.Int, ok bool) {
	if ti == nil || ti.HardwareName == "" || ti.HwBits <= 0 || ti.HwBits > 64 || check.IsWord(ti) {
		return nil, nil, false
	}
	one := big.NewInt(1)
	if ti.HwSigned {
		half := new(big.Int).Lsh(one, uint(ti.HwBits-1))
		return new(big.Int).Neg(half), new(big.Int).Sub(half, one), true
	}
	return big.NewInt(0), new(big.Int).Sub(new(big.Int).Lsh(one, uint(ti.HwBits)), one), true
}

// emitI128BoundCheck panics panicKind when the i128 value reg lies outside
// [lo, hi]: a range binding (facts.CheckRange), or a representation limit
// when [lo, hi] is a storage word (boundsKind).
func (l *lowerer) emitI128BoundCheck(reg string, lo, hi *big.Int, panicKind string) {
	l.emitI128BoundCheckKind(boundsKind(lo, hi), reg, lo, hi, panicKind)
}

// boundsKind is the kind of a bound check against [lo, hi]: an exact
// storage word (the signed or unsigned 64-bit word, the signed 128-bit
// word) is the representation's limit, which the proof does not model for
// an `Integral` (facts.CheckLimit, always kept); any other bounds are a
// declared range's (facts.CheckRange). A declared range spanning a whole
// word is kept too: keeping a check is always sound.
func boundsKind(lo, hi *big.Int) facts.CheckKind {
	words := [][2]*big.Int{
		{minI64, big.NewInt(1<<63 - 1)},
		{big.NewInt(0), new(big.Int).SetUint64(1<<64 - 1)},
		{new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 127)), maxI128},
		{big.NewInt(0), maxI128},
	}
	for _, w := range words {
		if lo.Cmp(w[0]) == 0 && hi.Cmp(w[1]) == 0 {
			return facts.CheckLimit
		}
	}
	return facts.CheckRange
}

// emitI128BoundCheckKind is emitI128BoundCheck with the check's kind given.
func (l *lowerer) emitI128BoundCheckKind(kind facts.CheckKind, reg string, lo, hi *big.Int, panicKind string) {
	if u := l.regUnsigned(reg); u || hi.Cmp(maxI128) > 0 {
		// A value or a bound past the signed 128-bit word (finding #722).
		l.emitI136BoundCheckKind(kind, reg, u, lo, hi, panicKind)
		return
	}
	tooLow := l.b.FreshReg()
	tooHigh := l.b.FreshReg()
	out := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i128 %s, %s", tooLow, reg, lo.String())
	l.b.Emit("%s = icmp sgt i128 %s, %s", tooHigh, reg, hi.String())
	l.b.Emit("%s = or i1 %s, %s", out, tooLow, tooHigh)
	bad := l.b.FreshLabel("word_range_fail")
	ok := l.b.FreshLabel("word_range_ok")
	l.checkBranch(kind, out, false, ok, bad, panicWith(panicKind))
	l.b.StartBlock(ok)
}

// narrowWideTo brings a 128-bit intermediate back to 64 bits as a value
// of type ti: a word type is checked against its unsigned bounds, anything
// else against the signed 64-bit word (narrowWide).
func (l *lowerer) narrowWideTo(reg string, ti *check.TypeInfo) value {
	if check.IsWide(ti) {
		// A wide range is stored at 128 bits: the exact intermediate is
		// its value, checked where it is bound (R-02-ARITH-4).
		return value{reg: reg, ty: "i128"}
	}
	if !check.IsWord(ti) {
		return l.narrowWide(reg)
	}
	lo, hi, _ := boundsI128(ti)
	l.emitI128BoundCheck(reg, lo, hi, "RangeOverflow")
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to i64", r, reg)
	return value{reg: r, ty: "i64"}
}

// narrowWideToProven is narrowWideTo for the 128-bit value of the
// expression x: a value proven inside its type (provenInterval) is
// narrowed with no check.
func (l *lowerer) narrowWideToProven(reg string, ti *check.TypeInfo, x parse.Expr) value {
	if !check.IsWide(ti) {
		lo, hi, ok := provenTypeBounds(ti)
		if !check.IsWord(ti) {
			lo, hi, ok = big.NewInt(-1<<63), big.NewInt(1<<63-1), true
		}
		if ok && l.provenWithin(x, lo, hi) {
			r := l.b.FreshReg()
			l.b.Emit("%s = trunc i128 %s to i64", r, reg)
			return value{reg: r, ty: "i64"}
		}
	}
	return l.narrowWideTo(reg, ti)
}

// exactWordArith lowers e, integer arithmetic on a word type whose exact
// value can leave the word (`pattern - base` negative), to that exact value
// at 128 bits (R-02-ARITH-5, finding #953): an interpolation formats the
// intermediate itself, as it does any other integer arithmetic. ok is false
// for any other expression.
func (l *lowerer) exactWordArith(e parse.Expr) (value, bool) {
	if !l.isWideInt(e) {
		return value{}, false
	}
	if !check.IsWord(l.cr.TypeOf[e]) {
		// Any integer intermediate past the signed 64-bit word is printed
		// exactly too (R-02-INT_RANGE-3: f"{a * b}" of two full 64-bit
		// operands is their exact product, not a RangeOverflow; FX14).
		r := l.lowerWide(e)
		if l.exprReadsUnsigned(e) {
			l.markUnsigned(r)
		}
		return value{reg: r, ty: "i128"}, true
	}
	if iv, ok := check.IntIntervalOf(l.cr, e); ok && iv.Lo.Sign() >= 0 && iv.Hi.Cmp(maxU64) <= 0 {
		return value{}, false // it stays inside the word
	}
	r := l.lowerWide(e)
	if l.exprReadsUnsigned(e) {
		l.markUnsigned(r)
	}
	return value{reg: r, ty: "i128"}, true
}

// emitWordBindCheck range-checks v, the value of src, bound to dst, when
// either side reads unsigned (a word type). It returns handled = false
// when neither does, so the caller's ordinary signed check applies. An
// unknown source (src nil) bound to a word type is trusted: its producer
// already bound it (a callee's result).
func (l *lowerer) emitWordBindCheck(dst *check.TypeInfo, v value, src parse.Expr, panicKind string) bool {
	srcWord := src != nil && l.isWordExpr(src)
	if !check.IsWord(dst) && !srcWord && !check.IsWide(dst) && v.ty != "i128" {
		return false
	}
	if v.ty == "i128" && dst != nil && dst.Kind == check.TkDecimal {
		return false // a delta's scaled value: emitDeltaRangeCheck
	}
	if src == nil || !isIntType(v.ty) {
		return true
	}
	if st := l.cr.TypeOf[src]; v.ty != "i128" && !check.IsWide(dst) && (check.IsWide(st) || check.IsWord(st)) {
		// A wide value, or arithmetic on a word type (finding #953),
		// already brought to dst's storage at its WideBind
		// (toBindStorage), checked there by its exact value; the word it
		// left reads by dst, not by a signed reading (finding #821).
		if _, bound := l.cr.WideBinds[src]; bound {
			return true
		}
	}
	lo, hi, ok := boundsI128(dst)
	if !ok {
		if !(srcWord || v.ty == "i128") || dst == nil || (dst.Kind != check.TkIntegral && dst.Kind != check.TkCountable) {
			return true
		}
		// A word or wide value bound to an unbounded integer (Integral
		// storage is the signed 64-bit word): it must fit int64.
		lo, hi = big.NewInt(-1<<63), new(big.Int).SetUint64(1<<63-1)
	}
	if iv, known := check.IntIntervalOf(l.cr, src); known && !(l.debugMode && iv.Runtime) && iv.Lo.Cmp(lo) >= 0 && iv.Hi.Cmp(hi) <= 0 {
		return true // proven in range
	}
	if l.provenWithin(src, lo, hi) {
		return true // proven in range (provenInterval)
	}
	narrowSrc := v.ty != "i128"
	if st := l.cr.TypeOf[src]; st != nil && !check.IsWide(st) && !check.IsIntegralCourier(st) && st.Kind != check.TkDecimal {
		switch ir.LLVMType(st) {
		case "i1", "i8", "i16", "i32", "i64":
			narrowSrc = true // a value of 64-bit (or narrower) storage
		}
	}
	if narrowSrc && lo.Cmp(big.NewInt(-1<<63)) <= 0 && hi.Cmp(new(big.Int).SetUint64(1<<64-1)) >= 0 {
		return true // every 64-bit value, signed or unsigned, fits (a 128-bit Integral)
	}
	srcUnsigned := srcWord
	if !srcWord && v.ty != "i64" {
		// A narrow source (Byte, a small range) reads by its own bounds.
		if slo, _, ok := boundsOf(l.cr.TypeOf[src]); ok && slo >= 0 {
			srcUnsigned = true
		}
	}
	if v.ty == "i128" && l.exprReadsUnsigned(src) {
		l.emitI136BoundCheck(v.reg, true, lo, hi, panicKind) // finding #722
		return true
	}
	l.emitI128BoundCheck(l.liftI128(v, srcUnsigned), lo, hi, panicKind)
	return true
}

// lowerWordCompare lowers an integer comparison with a word operand
// exactly: both sides at 128 bits, each lifted by its own reading.
func (l *lowerer) lowerWordCompare(x *parse.BinaryExpr) value {
	a := l.lowerWide(x.Left)
	b := l.lowerWide(x.Right)
	r := l.b.FreshReg()
	l.b.Emit("%s = icmp %s i128 %s, %s", r, intComparePred(x.Op), a, b)
	return value{reg: r, ty: "i1"}
}

// uintToString formats the unsigned 64-bit word in v in decimal. A value
// below 2**63 is its signed self; a larger one is the decimal of v / 10
// followed by the digit v mod 10.
func (l *lowerer) uintToString(v value) value {
	reg := coerce(l.b, v, "i64")
	neg := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, 0", neg, reg)
	small := l.b.FreshLabel("u64_str_small")
	large := l.b.FreshLabel("u64_str_large")
	merge := l.b.FreshLabel("u64_str_done")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", neg, large, small)
	l.b.StartBlock(small)
	s1 := l.b.FreshReg()
	l.emitRTCallAssign(s1, "ptr @brava_rt_int_to_string(i64 %s)", reg)
	smallEnd := l.b.Block.Label
	l.b.Emit("br label %%%s", merge)
	l.b.StartBlock(large)
	q := l.b.FreshReg()
	l.b.Emit("%s = udiv i64 %s, 10", q, reg)
	d := l.b.FreshReg()
	l.b.Emit("%s = urem i64 %s, 10", d, reg)
	sq := l.b.FreshReg()
	l.emitRTCallAssign(sq, "ptr @brava_rt_int_to_string(i64 %s)", q)
	sd := l.b.FreshReg()
	l.emitRTCallAssign(sd, "ptr @brava_rt_int_to_string(i64 %s)", d)
	s2 := l.concatOwned(sq, sd)
	largeEnd := l.b.Block.Label
	l.b.Emit("br label %%%s", merge)
	l.b.StartBlock(merge)
	r := l.b.FreshReg()
	l.b.Emit("%s = phi ptr [%s, %%%s], [%s, %%%s]", r, s1, smallEnd, s2, largeEnd)
	return value{reg: r, ty: "ptr"}
}

// staticI128 returns the i128 immediate of e when its value is static
// (literals and named-number arithmetic, folded exactly) and fits i128.
func (l *lowerer) staticI128(e parse.Expr) (string, bool) {
	iv, ok := check.IntIntervalOf(l.cr, e)
	if !ok || iv.Runtime || iv.Lo.Cmp(iv.Hi) != 0 {
		return "", false
	}
	if iv.Lo.Sign() > 0 && iv.Lo.BitLen() == 128 {
		return l.unsignedConst(iv.Lo), true // finding #722
	}
	if iv.Lo.BitLen() > 127 {
		return "", false
	}
	return iv.Lo.String(), true
}

// isIntegerExpr reports whether e is an integer-valued expression (an
// integer literal, or of an integer range, Byte or Integral type).
func (l *lowerer) isIntegerExpr(e parse.Expr) bool {
	if _, ok := e.(*parse.IntLiteral); ok {
		return true
	}
	ti := l.cr.TypeOf[e]
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case check.TkRange, check.TkByte, check.TkIntegral, check.TkCountable:
		return true
	}
	return false
}

// wideValue brings v, the value of src (nil when unknown), to the i128
// storage of a wide range (finding #514): an i128 stays, an unsigned 64-bit
// word zero-extends, anything else sign-extends.
func (l *lowerer) wideValue(v value, src parse.Expr) value {
	if v.ty == "i128" {
		return v
	}
	if v.ty == "ptr" && v.reg != "null" {
		return value{reg: coerce(l.b, v, "i128"), ty: "i128"}
	}
	unsigned := src != nil && l.isWordExpr(src)
	if !unsigned && src != nil && v.ty != "i64" {
		if slo, _, ok := boundsOf(l.cr.TypeOf[src]); ok && slo >= 0 {
			unsigned = true
		}
	}
	return value{reg: l.liftI128(v, unsigned), ty: "i128"}
}

// wideToString formats the i128 in reg in decimal through the module's
// internal helper @brava_wide_to_string (emitted once per module).
func (l *lowerer) wideToString(reg string) value {
	l.ensureWideToString()
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_wide_to_string(i128 %s)", r, reg)
	return value{reg: r, ty: "ptr"}
}

// wideWriteHelper adds the sign to the shared unsigned magnitude writer.
// Wrapping subtraction also yields the unsigned magnitude of the signed minimum.
const wideWriteHelper = `define internal i64 @brava_wide_write(i128 %v, ptr %buf) {
entry:
  %neg = icmp slt i128 %v, 0
  %nv = sub i128 0, %v
  %magnitude = select i1 %neg, i128 %nv, i128 %v
  %start = call i64 @brava_uwide_write(i128 %magnitude, ptr %buf)
  br i1 %neg, label %minus, label %done
minus:
  %sign = sub i64 %start, 1
  %sp = getelementptr [48 x i8], ptr %buf, i64 0, i64 %sign
  store i8 45, ptr %sp
  br label %done
done:
  %first = phi i64 [%start, %entry], [%sign, %minus]
  ret i64 %first
}`

const wideToStringHelper = `define internal ptr @brava_wide_to_string(i128 %v) {
entry:
  %buf = alloca [48 x i8]
  %start = call i64 @brava_wide_write(i128 %v, ptr %buf)
  %sp = getelementptr [48 x i8], ptr %buf, i64 0, i64 %start
  %len = sub i64 48, %start
  %s = call ptr @brava_rt_text_of_ascii(ptr %sp, i64 %len)
  ret ptr %s
}`

func (l *lowerer) ensureWideWriter() {
	for _, g := range l.b.Mod.Globals {
		if g == wideWriteHelper {
			return
		}
	}
	l.ensureUwideWriter()
	l.b.Mod.AddGlobal(wideWriteHelper)
}

func (l *lowerer) wideWrite(reg, buf string) (string, string) {
	l.ensureWideWriter()
	return l.wideDigits(reg, buf, "@brava_wide_write")
}

// ensureWideToString emits @brava_wide_to_string into the module once.
func (l *lowerer) ensureWideToString() {
	for _, g := range l.b.Mod.Globals {
		if g == wideToStringHelper {
			return
		}
	}
	l.ensureWideWriter()
	l.ensureExtern("@brava_rt_text_of_ascii")
	l.b.Mod.AddGlobal(wideToStringHelper)
}

var (
	minI64 = big.NewInt(-1 << 63)
	maxU64 = new(big.Int).SetUint64(1<<64 - 1)
)

// staticWide returns the i128 immediate of a static integer expression
// (a literal, named-number arithmetic) whose value lies outside both the
// signed and the unsigned 64-bit word, so only 128-bit storage holds it
// (finding #514). ok is false for anything else, including every value a
// 64-bit register holds.
func (l *lowerer) staticWide(e parse.Expr) (string, bool) {
	if !l.staticIntShape(e) {
		return "", false
	}
	if ti := l.cr.TypeOf[e]; ti != nil && (ti.Kind == check.TkDecimal || ti.Kind == check.TkReal) {
		return "", false
	}
	var v *big.Int
	if iv, ok := check.IntIntervalOf(l.cr, e); ok && !iv.Runtime && iv.Lo.Cmp(iv.Hi) == 0 {
		v = iv.Lo
	} else if f, ok := l.foldStaticInt(e, 0); ok {
		// An imported named number's initialiser carries no intervals
		// in its package's CheckResult: fold it structurally.
		v = f
	} else {
		return "", false
	}
	if v.Sign() > 0 && v.BitLen() == 128 {
		return l.unsignedConst(v), true // finding #722
	}
	if v.BitLen() > 127 || (v.Cmp(minI64) >= 0 && v.Cmp(maxU64) <= 0) {
		return "", false
	}
	return v.String(), true
}

// foldStaticInt evaluates a staticIntShape expression exactly: literals,
// named constants (through their initialisers), unary minus, + - * **.
func (l *lowerer) foldStaticInt(e parse.Expr, depth int) (*big.Int, bool) {
	if depth > 32 {
		return nil, false
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		return new(big.Int).SetString(strings.ReplaceAll(x.Text, "_", ""), 0)
	case *parse.IdentExpr:
		sym := l.cr.Refs[x]
		if sym == nil || sym.Kind != check.SymConstant {
			return nil, false
		}
		cd, ok := sym.Decl.(*parse.ConstDecl)
		if !ok || cd.Init == nil || cd.Typ != nil {
			return nil, false
		}
		return l.foldStaticInt(cd.Init, depth+1)
	case *parse.UnaryExpr:
		if x.Op != scan.MINUS {
			return nil, false
		}
		v, ok := l.foldStaticInt(x.X, depth+1)
		if !ok {
			return nil, false
		}
		return v.Neg(v), true
	case *parse.BinaryExpr:
		a, ok1 := l.foldStaticInt(x.Left, depth+1)
		b, ok2 := l.foldStaticInt(x.Right, depth+1)
		if !ok1 || !ok2 {
			return nil, false
		}
		switch x.Op {
		case scan.PLUS:
			return a.Add(a, b), true
		case scan.MINUS:
			return a.Sub(a, b), true
		case scan.STAR:
			return a.Mul(a, b), true
		case scan.STARSTAR:
			if b.Sign() >= 0 && b.IsInt64() && int64(a.BitLen())*b.Int64() <= 256 {
				return a.Exp(a, b, nil), true
			}
		}
	}
	return nil, false
}

// isWideTyped reports whether e has a wide range type (finding #514): its
// value is an i128.
func (l *lowerer) isWideTyped(e parse.Expr) bool {
	return check.IsWide(l.cr.TypeOf[e])
}

// isBoxedElem reports whether a collection element, Map key or value of
// type ti is a 128-bit value — a wide range (finding #514) or a delta —
// stored in its i64 collection slot as a pointer to a 16-byte box.
// Equality and ordering of such slots compare the boxed values, through
// @brava_box128_eq / @brava_box128_lt (groupEqMangled / groupLtMangled)
// and sort kind 6.
func isBoxedElem(ti *check.TypeInfo) bool {
	return ti != nil && (check.IsWide(ti) || ti.Kind == check.TkDecimal || check.IsRangeValue(ti))
}

// isOptElem reports whether a collection slot of element type ti holds an
// optional scalar `@T` (the inline option `{i1, T}`, ir.LLVMType): it does
// not fit the i64 slot either, so the slot holds a pointer to its Wide box
// (slotEncode), read back by slotDecode; the box keeps the present flag, so
// a present 0 is never NONE (finding #1005). A null slot reads as NONE.
func isOptElem(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkRef && isInlineOpt(ir.LLVMType(ti))
}

// toSlotForm gives v, stored into a slot of element type ti, the slot's
// form: an optional element its option `{i1, T}` (a bare present value,
// or NONE's null), which slotEncode then boxes (finding #1005).
func (l *lowerer) toSlotForm(v value, ti *check.TypeInfo) value {
	if !isOptElem(ti) {
		return v
	}
	opt := ir.LLVMType(ti)
	if v.ty == opt {
		return v
	}
	return value{reg: coerce(l.b, v, opt), ty: opt}
}

// isInlineOpt reports whether the LLVM type ty is an inline option {i1, T}.
func isInlineOpt(ty string) bool {
	return strings.HasPrefix(ty, "{i1, ") && strings.HasSuffix(ty, "}")
}

// byContent reports whether collection slots of element type ti compare
// by content through an equality function (a group, a class, a boxed
// 128-bit value) rather than as raw i64 slots.
func byContent(ti *check.TypeInfo) bool {
	return ti != nil && (ti.Kind == check.TkGroup || ti.Kind == check.TkClass || isBoxedElem(ti) || isOptElem(ti))
}

// box128Fn returns @brava_box128_eq, @brava_box128_lt or @brava_box128_ult
// (op "eq" / "lt" / "ult", the last for values read unsigned),
// `i1 (ptr, ptr)` over two boxed i128 values, or @brava_box128_raw (the
// two slots compared as they are), emitted once per module.
func (l *lowerer) box128Fn(op string) string {
	name := "@brava_box128_" + op
	if l.closures == nil {
		l.closures = map[string]bool{}
	}
	if l.closures[name] {
		return name
	}
	l.closures[name] = true
	pred := "eq"
	switch op {
	case "lt":
		pred = "slt"
	case "ult":
		pred = "ult" // unsigned wide values (finding #722)
	}
	fn := &ir.Function{
		Name: name,
		Sig:  ir.MustSignature(fmt.Sprintf("internal i1 %s(ptr %%a, ptr %%b)", name)),
	}
	lines := []string{
		"  %x = load i128, ptr %a",
		"  %y = load i128, ptr %b",
		fmt.Sprintf("  %%r = icmp %s i128 %%x, %%y", pred),
		"  ret i1 %r",
	}
	if op == "raw" {
		// The slots themselves (a scalar Map key beside boxed values).
		lines = []string{"  %r = icmp eq ptr %a, %b", "  ret i1 %r"}
	}
	fn.Blocks = append(fn.Blocks, &ir.BasicBlock{Label: "entry", Lines: lines})
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	return name
}

// optBoxEqFn returns the function `i1 (ptr, ptr)` comparing two boxed
// optional scalars of LLVM type ty ({i1, T}, isOptElem) by content: equal
// when both are NONE, or both present with equal values. A null box is
// NONE. Emitted once per module and type.
func (l *lowerer) optBoxEqFn(ty string) string {
	payload := ty[len("{i1, ") : len(ty)-1]
	name := "@brava_optbox_eq." + sanitizeTypeName(payload)
	if l.closures == nil {
		l.closures = map[string]bool{}
	}
	if l.closures[name] {
		return name
	}
	l.closures[name] = true
	cmp := "icmp eq " + payload
	if payload == "double" || payload == "float" {
		cmp = "fcmp oeq " + payload
	}
	load := func(p, out string) []string {
		return []string{
			fmt.Sprintf("  %%%s.null = icmp eq ptr %%%s, null", out, p),
			fmt.Sprintf("  br i1 %%%s.null, label %%%s.join, label %%%s.load", out, out, out),
			fmt.Sprintf("%s.load:", out),
			fmt.Sprintf("  %%%s.v = load %s, ptr %%%s", out, ty, p),
			fmt.Sprintf("  br label %%%s.join", out),
			fmt.Sprintf("%s.join:", out),
			fmt.Sprintf("  %%%s = phi %s [zeroinitializer, %%%s], [%%%s.v, %%%s.load]", out, ty, map[string]string{"x": "entry", "y": "x.join"}[out], out, out),
		}
	}
	lines := append(load("a", "x"), load("b", "y")...)
	lines = append(lines,
		"  %xp = extractvalue "+ty+" %x, 0",
		"  %yp = extractvalue "+ty+" %y, 0",
		"  %xv = extractvalue "+ty+" %x, 1",
		"  %yv = extractvalue "+ty+" %y, 1",
		"  %same = icmp eq i1 %xp, %yp",
	)
	if ir.IsRangeRep(payload) {
		// A range payload: equal bounds (finding #1075).
		lines = append(lines,
			"  %xl = extractvalue "+payload+" %xv, 0",
			"  %yl = extractvalue "+payload+" %yv, 0",
			"  %xh = extractvalue "+payload+" %xv, 1",
			"  %yh = extractvalue "+payload+" %yv, 1",
			"  %leq = icmp eq "+ir.RangeBoundTy(payload)+" %xl, %yl",
			"  %heq = icmp eq "+ir.RangeBoundTy(payload)+" %xh, %yh",
			"  %veq = and i1 %leq, %heq",
		)
	} else {
		lines = append(lines, "  %veq = "+cmp+" %xv, %yv")
	}
	lines = append(lines,
		"  %both = and i1 %xp, %veq",
		"  %absent = xor i1 %xp, true",
		"  %match = or i1 %both, %absent",
		"  %r = and i1 %same, %match",
		"  ret i1 %r",
	)
	fn := &ir.Function{
		Name: name,
		Sig:  ir.MustSignature(fmt.Sprintf("internal i1 %s(ptr %%a, ptr %%b)", name)),
	}
	fn.Blocks = append(fn.Blocks, &ir.BasicBlock{Label: "entry", Lines: lines})
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	return name
}

// toBindStorage brings v, the value of e, to the storage of a slot of type
// dst across the 128-bit boundary (check.WideBinds, finding #514): into a
// wide range it widens by its own reading; from a wide value into a
// narrower integer it is range-checked (RangeOverflow, R-02-ARITH-4) and
// truncated to the slot's storage.
func (l *lowerer) toBindStorage(v value, e parse.Expr, dst *check.TypeInfo) value {
	if check.IsWide(dst) {
		if v.ty == "i128" || !isIntType(v.ty) && v.ty != "ptr" {
			return v
		}
		return l.wideValue(v, e)
	}
	if v.ty != "i128" {
		return v
	}
	lo, hi, ok := boundsI128(dst)
	if !ok {
		lo, hi = minI64, big.NewInt(1<<63-1) // Integral: the signed 64-bit word
	}
	if iv, known := check.IntIntervalOf(l.cr, e); !known || (l.debugMode && iv.Runtime) || iv.Lo.Cmp(lo) < 0 || iv.Hi.Cmp(hi) > 0 {
		if l.exprReadsUnsigned(e) {
			l.emitI136BoundCheck(v.reg, true, lo, hi, "RangeOverflow") // finding #722
		} else {
			l.emitI128BoundCheck(v.reg, lo, hi, "RangeOverflow")
		}
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to i64", r, v.reg)
	out := value{reg: r, ty: "i64"}
	if want := ir.LLVMType(dst); want != "i64" && isIntType(want) {
		out = value{reg: coerce(l.b, out, want), ty: want}
	}
	return out
}

// collValueType returns a Map's value type (nil when unknown).
func collValueType(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	if ti.Value != nil {
		return ti.Value
	}
	if len(ti.Params) >= 2 {
		return ti.Params[1]
	}
	return nil
}

// widenElemArgs brings each argument of a generic collection operation
// bound to the collection's element, key or value type parameter to that
// type's storage when the type is a wide range (finding #514):
// `prepend(xs, s)` with xs: List(Wide) and s: Small. argBase is the
// position of x.Args[0] in args (1 for a method call's receiver).
func (l *lowerer) widenElemArgs(x *parse.CallExpr, args []value, argBase int) {
	var collExpr parse.Expr
	var sym *check.Symbol
	first := 1 // the first x.Args index after the collection
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		if len(x.Args) < 2 {
			return
		}
		collExpr = x.Args[0].Value
		sym = l.cr.Refs[fn]
	case *parse.MemberExpr:
		if len(x.Args) < 1 {
			return
		}
		collExpr = fn.Object
		sym = l.cr.MethodOverload[x]
		first = 0
	default:
		return
	}
	if ov := l.cr.Overload[x]; ov != nil {
		sym = ov
	}
	collTI := l.cr.TypeOf[collExpr]
	if collTI == nil {
		return
	}
	var fd *parse.FunctionDecl
	if sym != nil {
		fd, _ = sym.Decl.(*parse.FunctionDecl)
	}
	var concrete []*check.TypeInfo
	switch collTI.Kind {
	case check.TkSequence, check.TkSet:
		concrete = []*check.TypeInfo{setElemType(collTI)}
	case check.TkCollection:
		concrete = []*check.TypeInfo{collOrderKeyType(collTI), collValueType(collTI)}
	default:
		return
	}
	anyWide := false
	for _, c := range concrete {
		anyWide = anyWide || check.IsWide(c) || isOptElem(c)
	}
	if !anyWide {
		return
	}
	// adapt gives an element argument the slot's form: a wide one its
	// 128-bit value, an optional one its option (finding #1005: a bare
	// `append(xs, 0)` on a List(@T) stored 0, read back as NONE).
	adapt := func(ai, i int, c *check.TypeInfo) {
		switch {
		case check.IsWide(c) && args[ai].ty != "i128" && isIntType(args[ai].ty):
			args[ai] = l.wideValue(args[ai], x.Args[i].Value)
		case isOptElem(c):
			if opt := ir.LLVMType(c); args[ai].ty != opt {
				args[ai] = value{reg: coerce(l.b, args[ai], opt), ty: opt}
			}
		}
	}
	if fd == nil || len(fd.Params) == 0 {
		// A library operation bound without its declaration: its
		// element / key / value parameters by name.
		name := ""
		switch fn := x.Func.(type) {
		case *parse.IdentExpr:
			name = fn.Name.Name
		case *parse.MemberExpr:
			name = fn.Member.Name
		}
		for pi, slot := range libElemParams[collTI.Kind][name] {
			ai, i := argBase+pi-1+first, pi-1+first
			if i < len(x.Args) && ai < len(args) && slot < len(concrete) {
				adapt(ai, i, concrete[slot])
			}
		}
		return
	}
	// The collection parameter's type arguments name the type
	// parameters: `s: List(T)`, `m: Map(K, V)`.
	bind := map[string]*check.TypeInfo{}
	if pt, ok := fd.Params[0].Typ.(*parse.ParamType); ok {
		for j, a := range pt.Args {
			if n := typeParamName(a); n != "" && j < len(concrete) {
				bind[n] = concrete[j]
			}
		}
	}
	for i := first; i < len(x.Args); i++ {
		pi := i - first + 1 // parameter index (the collection is parameter 0)
		ai := argBase + i
		if pi >= len(fd.Params) || ai >= len(args) {
			break
		}
		if c := bind[typeParamName(fd.Params[pi].Typ)]; c != nil {
			adapt(ai, i, c)
		}
	}
}

// typeParamName returns the name a type expression gives a type
// parameter (`T`, `T: Comparable`), or "".
func typeParamName(t parse.TypeExpr) string {
	switch x := t.(type) {
	case *parse.NamedType:
		if len(x.Name) == 1 {
			return x.Name[0].Name
		}
	case *parse.ConstrainedType:
		return x.Name.Name
	}
	return ""
}

// libElemParams maps a library collection operation, per collection kind,
// to its parameters (by position, the collection being 0) that take the
// element or key (slot 0) or the Map value (slot 1).
var libElemParams = map[check.TypeKind]map[string]map[int]int{
	check.TkSequence: {
		"append": {1: 0}, "prepend": {1: 0}, "insert": {2: 0},
		"contains": {1: 0}, "index_of": {1: 0},
	},
	check.TkSet: {
		"add": {1: 0}, "remove": {1: 0}, "contains": {1: 0},
	},
	check.TkCollection: {
		"put": {1: 0, 2: 1}, "get": {1: 0}, "remove": {1: 0},
		"contains": {1: 0}, "contains_key": {1: 0},
	},
}

// staticIntShape reports whether e is built from integer literals and
// named constants by unary minus and + - * ** alone: the shapes whose
// value may be static (a cheap filter before the interval analysis).
func (l *lowerer) staticIntShape(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral:
		return true
	case *parse.IdentExpr:
		sym := l.cr.Refs[x]
		return sym != nil && sym.Kind == check.SymConstant
	case *parse.UnaryExpr:
		return x.Op == scan.MINUS && l.staticIntShape(x.X)
	case *parse.BinaryExpr:
		switch x.Op {
		case scan.PLUS, scan.MINUS, scan.STAR, scan.STARSTAR:
			return l.staticIntShape(x.Left) && l.staticIntShape(x.Right)
		}
	}
	return false
}

// emitSeqIndexOfEq returns the 1-based position (i64) of the first element
// of the List seq equal to probe under eqFn (`i1 (ptr, ptr)` on the slot
// pointers), or 0 when there is none.
func (l *lowerer) emitSeqIndexOfEq(seq, probe, eqFn string) string {
	n := l.seqCount(seq)
	res := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", res)
	l.b.Emit("store i64 0, ptr %s", res)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)
	head := l.b.FreshLabel("idx_head")
	body := l.b.FreshLabel("idx_body")
	match := l.b.FreshLabel("idx_match")
	next := l.b.FreshLabel("idx_next")
	done := l.b.FreshLabel("idx_done")
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(head)
	i := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, body, done)
	l.b.StartBlock(body)
	raw := l.seqAt(seq, i)
	p := l.b.FreshReg()
	l.b.Emit("%s = inttoptr i64 %s to ptr", p, raw)
	eq := l.b.FreshReg()
	l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", eq, eqFn, p, probe)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, match, next)
	l.b.StartBlock(match)
	one := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", one, i)
	l.b.Emit("store i64 %s, ptr %s", one, res)
	l.b.Emit("br label %%%s", done)
	l.b.StartBlock(next)
	i2 := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", i2, i)
	l.b.Emit("store i64 %s, ptr %s", i2, iSlot)
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(done)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "i64", Addr: res})
	return r
}

// lowerBoxedMembership lowers `contains(c, v)` and `index_of(xs, v)` on a
// collection of boxed 128-bit values (isBoxedElem, finding #514) by
// comparing the boxed values, whichever library function the call
// resolved to: a consumed package's erased generic body (Query's
// `contains`) would compare the boxes by identity.
func (l *lowerer) lowerBoxedMembership(x *parse.CallExpr) (value, bool) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || len(x.Args) != 2 || (id.Name.Name != "contains" && id.Name.Name != "index_of") {
		return value{}, false
	}
	ti := l.cr.TypeOf[x.Args[0].Value]
	if ti == nil {
		return value{}, false
	}
	var elem *check.TypeInfo
	switch ti.Kind {
	case check.TkSequence, check.TkSet:
		elem = setElemType(ti)
	case check.TkCollection:
		elem = collOrderKeyType(ti)
	}
	if !isBoxedElem(elem) && !isOptElem(elem) || (id.Name.Name == "index_of" && ti.Kind != check.TkSequence) {
		return value{}, false
	}
	args := []value{l.lowerExprV(x.Args[0].Value), l.lowerExprV(x.Args[1].Value)}
	if check.IsWide(elem) {
		args[1] = l.wideValue(args[1], x.Args[1].Value)
	}
	args[1] = l.toSlotForm(args[1], elem) // an optional probe's option (finding #1005)
	// The probe's box is freed after the search (probing).
	return l.probing(func() (value, bool) {
		if id.Name.Name == "index_of" {
			return l.lowerListIndexOf(x, "index_of", args)
		}
		if ti.Kind != check.TkSequence {
			return l.lowerCollContains(x, "contains", args)
		}
		eqFn, _ := l.groupEqMangled(elem)
		pos := l.emitSeqIndexOfEq(coerce(l.b, args[0], "ptr"), coerce(l.b, args[1], "ptr"), eqFn)
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, 0", r, pos)
		return value{reg: r, ty: "i1"}, true
	})
}

// hasWideOperand reports whether e is integer `+ - *` with a wide-range
// operand (finding #514), directly or through nested `+ - *`. Such
// arithmetic is evaluated at 128 bits even when an operand (an Integral
// parameter) has no known interval.
func (l *lowerer) hasWideOperand(e parse.Expr) bool {
	b, ok := check.IsIntArith(e)
	if !ok || !l.isIntOperand(b.Left) || !l.isIntOperand(b.Right) {
		return false // a class operator (`period * k` on a Duration)
	}
	for _, o := range []parse.Expr{b.Left, b.Right} {
		if l.isWideTyped(o) || l.hasWideOperand(o) || l.isStaticBeyondI64(o) {
			return true
		}
	}
	return false
}

// isIntOperand: an integer-valued operand, or a static integer
// expression over literals (`2 ** 90`, which carries no range type).
func (l *lowerer) isIntOperand(e parse.Expr) bool {
	if l.isIntegerExpr(e) {
		return true
	}
	iv, ok := check.IntIntervalOf(l.cr, e)
	return ok && !iv.Runtime
}

// isStaticBeyondI64 reports whether e is a static integer expression over
// literals whose value is past the signed 64-bit word (`2 ** 90`,
// `1237940039285380274899124224`): arithmetic beside it is evaluated at
// 128 bits whatever the other operand's width (finding #548).
func (l *lowerer) isStaticBeyondI64(e parse.Expr) bool {
	iv, ok := check.IntIntervalOf(l.cr, e)
	return ok && !iv.Runtime && !iv.FitsI64()
}

// keyFor brings a Set element or Map key value to the representation of
// coll's element / key type: a 128-bit value (an `Integral` parameter
// carried at 128 bits) bound for a 64-bit key is range-checked and
// narrowed, so the slot holds the key itself, not a box compared by
// address (finding #711). A named range key (`Map(Small, V)`) is a
// binding of the key to that range (R-02-SUBTYPE_ASSIGN-4): the value is
// checked against the range's bounds before it is narrowed (finding #842).
func (l *lowerer) keyFor(v value, coll *check.TypeInfo) value {
	if v.ty != "i128" || coll == nil {
		return v
	}
	kt := collOrderKeyType(coll)
	if kt == nil || isBoxedElem(kt) {
		return v
	}
	switch kt.Kind {
	case check.TkIntegral:
	case check.TkRange:
		if !check.IsWide(kt) && !check.IsWord(kt) {
			if lo, hi, ok := boundsI128(kt); ok {
				l.emitI128BoundCheck(v.reg, lo, hi, "RangeOverflow")
			}
		}
	default:
		return v
	}
	return l.narrowWideTo(v.reg, kt)
}

// decWideWriteHelper writes the digits of a scaled delta at the end of
// an 80-byte buffer and returns their start offset. The k fractional
// places are zero-padded as needed. A zero scale emits no decimal point.
const decWideWriteHelper = `define internal i64 @brava_dec_wide_write(i128 %v, i64 %k, ptr %buf) {
entry:
  %neg = icmp slt i128 %v, 0
  %nv = sub i128 0, %v
  %a = select i1 %neg, i128 %nv, i128 %v
  %pt = icmp ne i64 %k, 0
  br label %loop
loop:
  %n = phi i128 [%a, %entry], [%q, %cont]
  %i = phi i64 [80, %entry], [%i2, %cont]
  %cnt = phi i64 [0, %entry], [%cnt1, %cont]
  %atk = icmp eq i64 %cnt, %k
  %dot = and i1 %atk, %pt
  br i1 %dot, label %putdot, label %digit
putdot:
  %id = sub i64 %i, 1
  %pd = getelementptr [80 x i8], ptr %buf, i64 0, i64 %id
  store i8 46, ptr %pd
  br label %digit
digit:
  %ii = phi i64 [%i, %loop], [%id, %putdot]
  %q = udiv i128 %n, 10
  %d = urem i128 %n, 10
  %d8 = trunc i128 %d to i8
  %c = add i8 %d8, 48
  %i1 = sub i64 %ii, 1
  %p = getelementptr [80 x i8], ptr %buf, i64 0, i64 %i1
  store i8 %c, ptr %p
  %cnt1 = add i64 %cnt, 1
  %i2 = add i64 %i1, 0
  br label %cont
cont:
  %more = icmp ne i128 %q, 0
  %short = icmp ule i64 %cnt1, %k
  %again = or i1 %more, %short
  br i1 %again, label %loop, label %sign
sign:
  %is = sub i64 %i2, 1
  %ps = getelementptr [80 x i8], ptr %buf, i64 0, i64 %is
  br i1 %neg, label %minus, label %done
minus:
  store i8 45, ptr %ps
  br label %done
done:
  %start = phi i64 [%i2, %sign], [%is, %minus]
  ret i64 %start
}`

const decWideToStringHelper = `define internal ptr @brava_dec_wide_to_string(i128 %v, i64 %k) {
entry:
  %buf = alloca [80 x i8]
  %start = call i64 @brava_dec_wide_write(i128 %v, i64 %k, ptr %buf)
  %sp = getelementptr [80 x i8], ptr %buf, i64 0, i64 %start
  %len = sub i64 80, %start
  %s = call ptr @brava_rt_text_of_ascii(ptr %sp, i64 %len)
  ret ptr %s
}`

func (l *lowerer) ensureDecWideWriter() {
	for _, g := range l.b.Mod.Globals {
		if g == decWideWriteHelper {
			return
		}
	}
	l.b.Mod.AddGlobal(decWideWriteHelper)
}

// decWideWrite returns the start and length of the formatted scaled delta
// in caller-owned frame scratch.
func (l *lowerer) decWideWrite(reg string, k int64, buf string) (string, string) {
	l.ensureDecWideWriter()
	start, ptr, length := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = call i64 @brava_dec_wide_write(i128 %s, i64 %d, ptr %s)", start, reg, k, buf)
	l.b.Emit("%s = getelementptr [80 x i8], ptr %s, i64 0, i64 %s", ptr, buf, start)
	l.b.Emit("%s = sub i64 80, %s", length, start)
	return ptr, length
}

// decWideToString formats the scaled i128 in reg as a decimal with k
// fractional digits (decWideToStringHelper, emitted once per module).
func (l *lowerer) decWideToString(reg string, k int64) value {
	found := false
	for _, g := range l.b.Mod.Globals {
		if g == decWideToStringHelper {
			found = true
		}
	}
	if !found {
		l.ensureDecWideWriter()
		l.ensureExtern("@brava_rt_text_of_ascii")
		l.b.Mod.AddGlobal(decWideToStringHelper)
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_dec_wide_to_string(i128 %s, i64 %d)", r, reg, k)
	return value{reg: r, ty: "ptr"}
}
