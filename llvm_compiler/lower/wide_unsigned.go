package lower

// wide_unsigned.go — unsigned 128-bit ranges (finding #722).
//
// A range inside 0 .. 2 ** 128 - 1 whose upper bound passes the signed
// 128-bit word (check.IsWideUnsigned) is stored as i128 read unsigned.
// Integer arithmetic stays exact (R-02-INT_RANGE-3): the 128-bit ceiling
// (R-02-INT_RANGE-5) admits a sub-expression whose worst case lies in
// the signed or in the unsigned 128-bit word, so each i128 value has one
// reading, and an operation mixing readings is evaluated at 136 bits,
// each operand extended by its own reading, then brought back to the
// 128 bits of its result's reading (RangeOverflow when an unknown worst
// case does not fit, never a silent wrap).
//
// The reading of an i128 register travels with the register: a value
// produced for an unsigned-reading expression is marked (markUnsigned),
// and the consumers — comparisons, bound checks, narrowing, printing —
// read a marked register unsigned.

import (
	"bravac/lower/facts"
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

var (
	maxI128 = new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1))
	twoP128 = new(big.Int).Lsh(big.NewInt(1), 128)
)

// markUnsigned records that the i128 register reg reads unsigned.
func (l *lowerer) markUnsigned(reg string) {
	if l.unsignedRegs == nil {
		l.unsignedRegs = map[string]bool{}
	}
	l.unsignedRegs[l.regKey(reg)] = true
}

// regUnsigned reports whether the i128 register reg reads unsigned.
func (l *lowerer) regUnsigned(reg string) bool {
	return l.unsignedRegs != nil && l.unsignedRegs[l.regKey(reg)]
}

func (l *lowerer) regKey(reg string) string {
	return fmt.Sprintf("%p/%s", l.b.Fn, reg)
}

// exprReadsUnsigned reports whether e's i128 value reads unsigned: e has
// an unsigned wide type, or its worst case lies in the unsigned 128-bit
// word past the signed one.
func (l *lowerer) exprReadsUnsigned(e parse.Expr) bool {
	if e == nil {
		return false
	}
	if check.IsWideUnsigned(l.cr.TypeOf[e]) {
		return true
	}
	iv, ok := check.IntIntervalOf(l.cr, e)
	return ok && iv.Lo.Sign() >= 0 && iv.Hi.Cmp(maxI128) > 0 && iv.Hi.BitLen() <= 128
}

// unsignedConst emits the static value v of the unsigned 128-bit word
// past the signed one as a marked register.
func (l *lowerer) unsignedConst(v *big.Int) string {
	bits := new(big.Int).Sub(v, twoP128) // the same 128 bits, signed
	r := l.b.FreshReg()
	l.b.Emit("%s = add i128 0, %s", r, bits.String())
	l.markUnsigned(r)
	return r
}

// ext136 extends the i128 register reg to i136 by its reading.
func (l *lowerer) ext136(reg string, unsigned bool) string {
	ext := "sext"
	if unsigned {
		ext = "zext"
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = %s i128 %s to i136", r, ext, reg)
	return r
}

// emitWideArithMixed emits a op c (+ - *) where a, c or the result reads
// unsigned: at 136 bits, then back to the result's 128-bit reading.
func (l *lowerer) emitWideArithMixed(op scan.TokenKind, a string, ua bool, c string, uc bool, ures bool) string {
	if op == scan.STARSTAR {
		r := l.emitIntPow(a, c) // exact under the ceiling, read by ures
		if ures {
			l.markUnsigned(r)
		}
		return r
	}
	// At 136 bits a sum or difference of two 128-bit values is exact,
	// and at 272 bits a product is: no overflow intrinsic is needed.
	w := "i136"
	if op != scan.PLUS && op != scan.MINUS {
		w = "i272"
	}
	ext := func(reg string, u bool) string {
		e := "sext"
		if u {
			e = "zext"
		}
		r := l.b.FreshReg()
		l.b.Emit("%s = %s i128 %s to %s", r, e, reg, w)
		return r
	}
	x, y := ext(a, ua), ext(c, uc)
	mn := map[scan.TokenKind]string{scan.PLUS: "add", scan.MINUS: "sub"}[op]
	if mn == "" {
		mn = "mul"
	}
	res := l.b.FreshReg()
	l.b.Emit("%s = %s %s %s, %s", res, mn, w, x, y)
	lo, hi := "-170141183460469231731687303715884105728", "170141183460469231731687303715884105727"
	if ures {
		lo, hi = "0", "340282366920938463463374607431768211455"
	}
	tooLow := l.b.FreshReg()
	l.b.Emit("%s = icmp slt %s %s, %s", tooLow, w, res, lo)
	tooHigh := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt %s %s, %s", tooHigh, w, res, hi)
	o2 := l.b.FreshReg()
	l.b.Emit("%s = or i1 %s, %s", o2, tooLow, tooHigh)
	bad := l.b.FreshLabel("wide_ov")
	ok := l.b.FreshLabel("wide_ok")
	l.checkBranch(facts.CheckRange, o2, false, ok, bad, panicWith("RangeOverflow"))
	l.b.StartBlock(ok)
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc %s %s to i128", r, w, res)
	if ures {
		l.markUnsigned(r)
	}
	return r
}

// emitI136BoundCheck panics panicKind when the i128 value reg, read
// unsigned or signed, lies outside [lo, hi].
func (l *lowerer) emitI136BoundCheck(reg string, unsigned bool, lo, hi *big.Int, panicKind string) {
	l.emitI136BoundCheckKind(boundsKind(lo, hi), reg, unsigned, lo, hi, panicKind)
}

// emitI136BoundCheckKind is emitI136BoundCheck with the check's kind given.
func (l *lowerer) emitI136BoundCheckKind(kind facts.CheckKind, reg string, unsigned bool, lo, hi *big.Int, panicKind string) {
	x := l.ext136(reg, unsigned)
	tooLow := l.b.FreshReg()
	tooHigh := l.b.FreshReg()
	out := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i136 %s, %s", tooLow, x, lo.String())
	l.b.Emit("%s = icmp sgt i136 %s, %s", tooHigh, x, hi.String())
	l.b.Emit("%s = or i1 %s, %s", out, tooLow, tooHigh)
	bad := l.b.FreshLabel("word_range_fail")
	ok := l.b.FreshLabel("word_range_ok")
	l.checkBranch(kind, out, false, ok, bad, panicWith(panicKind))
	l.b.StartBlock(ok)
}

// lowerMixedWideCompare lowers an integer comparison with an operand
// that reads unsigned at 128 bits: both sides at 136 bits, each by its
// own reading.
func (l *lowerer) lowerMixedWideCompare(x *parse.BinaryExpr) value {
	a := l.lowerWide(x.Left)
	ua := l.regUnsigned(a) || l.exprReadsUnsigned(x.Left)
	b := l.lowerWide(x.Right)
	ub := l.regUnsigned(b) || l.exprReadsUnsigned(x.Right)
	ea, eb := l.ext136(a, ua), l.ext136(b, ub)
	r := l.b.FreshReg()
	l.b.Emit("%s = icmp %s i136 %s, %s", r, intComparePred(x.Op), ea, eb)
	return value{reg: r, ty: "i1"}
}

// uwideWriteHelper writes decimal digits into caller scratch. It divides
// the wide value into nine-digit chunks, then writes each remainder with
// word arithmetic. Only chunks below the leading one need zero padding.
const uwideWriteHelper = `define internal i64 @brava_uwide_write(i128 %v, ptr %buf) {
entry:
  br label %chunk
chunk:
  %n = phi i128 [%v, %entry], [%quotient, %nextchunk]
  %start = phi i64 [48, %entry], [%next, %nextchunk]
  %quotient = udiv i128 %n, 1000000000
  %remainder = urem i128 %n, 1000000000
  %word = trunc i128 %remainder to i32
  %has_more = icmp ne i128 %quotient, 0
  br label %digit
digit:
  %part = phi i32 [%word, %chunk], [%q, %digit]
  %offset = phi i64 [%start, %chunk], [%next, %digit]
  %digits = phi i32 [0, %chunk], [%written, %digit]
  %q = udiv i32 %part, 10
  %d = urem i32 %part, 10
  %d8 = trunc i32 %d to i8
  %c = add i8 %d8, 48
  %next = sub i64 %offset, 1
  %p = getelementptr [48 x i8], ptr %buf, i64 0, i64 %next
  store i8 %c, ptr %p
  %written = add i32 %digits, 1
  %short = icmp ult i32 %written, 9
  %pad = and i1 %has_more, %short
  %nonzero = icmp ne i32 %q, 0
  %again = or i1 %pad, %nonzero
  br i1 %again, label %digit, label %nextchunk
nextchunk:
  br i1 %has_more, label %chunk, label %done
done:
  ret i64 %next
}`

const uwideToStringHelper = `define internal ptr @brava_uwide_to_string(i128 %v) {
entry:
  %buf = alloca [48 x i8]
  %start = call i64 @brava_uwide_write(i128 %v, ptr %buf)
  %sp = getelementptr [48 x i8], ptr %buf, i64 0, i64 %start
  %len = sub i64 48, %start
  %s = call ptr @brava_rt_text_of_ascii(ptr %sp, i64 %len)
  ret ptr %s
}`

func (l *lowerer) ensureUwideWriter() {
	for _, g := range l.b.Mod.Globals {
		if g == uwideWriteHelper {
			return
		}
	}
	l.b.Mod.AddGlobal(uwideWriteHelper)
}

// uwideWrite returns the pointer and length of the digits in caller scratch.
func (l *lowerer) uwideWrite(reg, buf string) (string, string) {
	l.ensureUwideWriter()
	return l.wideDigits(reg, buf, "@brava_uwide_write")
}

func (l *lowerer) wideDigits(reg, buf, writer string) (string, string) {
	start, ptr, length := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = call i64 %s(i128 %s, ptr %s)", start, writer, reg, buf)
	l.b.Emit("%s = getelementptr [48 x i8], ptr %s, i64 0, i64 %s", ptr, buf, start)
	l.b.Emit("%s = sub i64 48, %s", length, start)
	return ptr, length
}

// uwideToString formats the unsigned-reading i128 in reg in decimal.
func (l *lowerer) uwideToString(reg string) value {
	found := false
	for _, g := range l.b.Mod.Globals {
		if g == uwideToStringHelper {
			found = true
			break
		}
	}
	if !found {
		l.ensureUwideWriter()
		l.ensureExtern("@brava_rt_text_of_ascii")
		l.b.Mod.AddGlobal(uwideToStringHelper)
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr @brava_uwide_to_string(i128 %s)", r, reg)
	return value{reg: r, ty: "ptr"}
}

// isLocalReg reports whether s names an SSA register (not an immediate).
func isLocalReg(s string) bool {
	return len(s) > 0 && s[0] == '%'
}

// unboxWide reads the 128-bit value of type ti boxed behind the i64 slot
// raw, marked when it reads unsigned.
func (l *lowerer) unboxWide(raw string, ti *check.TypeInfo) value {
	v := unbox128(l.b, raw)
	if check.IsWideUnsigned(ti) {
		l.markUnsigned(v.reg)
	}
	return v
}
