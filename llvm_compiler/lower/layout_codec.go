package lower

import (
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Layout codecs (§16.11, §17.32; finding #570). `Layout.decode(T, bytes)`
// and `Layout.encode(value)` are lowered per concrete type: a laid-out
// group, class or union gets one decoder and one encoder function
// (`@__brava_layout_dec.N` / `_enc.N`, recursive types call themselves),
// and the other kinds are emitted inline. The bits move through the
// runtime helpers of runtime/layout.brava over a six-slot state block
// (position, length, first failure, its bit offset and field path).
//
// Decoding never panics (R-16-LAYOUT-9): a failure is recorded in the
// state block, every later read yields 0, a decoded value is clamped to
// a valid one, and the call returns Err(LayoutDecodeError) built from
// the block. Encoding writes the canonical form (R-16-LAYOUT-6): zero
// reserved bits and padding, minimal varints.
//
// Lowered: groups (explicit and default layouts), unions (default, own
// `tag(U)` / `variant` layout, and `tag(u)` in a group), ranges,
// enumerations with codes, Boolean, Byte, delta types with a scale,
// `signed`, `from`, per-line and layout byte order, `lsb_first`, wire
// constants, `reserved`, `align`, `peek`, `count(xs)`, `N times`,
// `present(v)` with a width or a sentinel, `@T`, `List`, `String`, and
// varints, `size(p)` (in a group's layout), lists ended `to end` or
// `until K`, and the Hardware.Raw forms (finding #572). Not lowered
// (finding #630): fields wider than 64 bits, `size(...)` lines of a
// union's own layout.

type layoutCodecKey struct {
	ti  *check.TypeInfo
	dir string
}

// LayoutFailure ordinals + 1, as the state block records them.
const (
	lyFailConstant    = 1
	lyFailReserved    = 2
	lyFailOutOfRange  = 3
	lyFailUnknownCode = 4
	lyFailUnknownTag  = 5
	lyFailSize        = 6
	lyFailTruncated   = 7
	lyFailCountTooBig = 9
)

// lyCtx is the codec context in the function being emitted.
type lyCtx struct {
	s, st  string // the message seq and the state block
	lsb    int    // 1 under lsb_first
	little bool   // the layout's default byte order is little_endian
}

func lyNotLowered(what string) {
	panic(fmt.Sprintf("layout: %s is not lowered yet (finding #630)", what))
}

// lyAlloca makes a named alloca at the top of the current function's
// entry block, so codecs inside loops reuse one slot.
func (l *lowerer) lyAlloca(ty string) string {
	l.layoutSlots++
	name := fmt.Sprintf("%%ly.slot%d", l.layoutSlots)
	entry := l.b.Fn.Blocks[0]
	entry.Lines = append([]string{fmt.Sprintf("  %s = alloca %s", name, ty)}, entry.Lines...)
	return name
}

func (l *lowerer) lyState(c lyCtx, idx int) string {
	r := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", r, c.st, idx)
	return r
}

func (l *lowerer) lyLoadState(c lyCtx, idx int) string {
	p := l.lyState(c, idx)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "i64", Addr: p})
	return r
}

func (l *lowerer) lyRead(c lyCtx, width int64, path string) string {
	p, n := l.lyPathText(path)
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "i64 @brava_rt_layout_read(ptr %s, ptr %s, i64 %d, i64 %d, ptr %s, i64 %d)", c.s, c.st, width, c.lsb, p, n)
	return r
}

func (l *lowerer) lyReadVarint(c lyCtx, path string) string {
	p, n := l.lyPathText(path)
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "i64 @brava_rt_layout_read_varint(ptr %s, ptr %s, i64 %d, ptr %s, i64 %d)", c.s, c.st, c.lsb, p, n)
	return r
}

func (l *lowerer) lyWrite(c lyCtx, width int64, v string) {
	l.emitRTCall("void @brava_rt_layout_write(ptr %s, ptr %s, i64 %d, i64 %s, i64 %d)", c.s, c.st, width, v, c.lsb)
}

func (l *lowerer) lyWriteVarint(c lyCtx, v string) {
	l.emitRTCall("void @brava_rt_layout_write_varint(ptr %s, ptr %s, i64 %s, i64 %d)", c.s, c.st, v, c.lsb)
}

// lyPosNow is the current bit position.
func (l *lowerer) lyPosNow(c lyCtx) string { return l.lyLoadState(c, 0) }

// lyFailIf records the failure reason, found at bit `at`, when cond (an
// i1) holds.
func (l *lowerer) lyFailIf(c lyCtx, cond string, reason int, path, at string) {
	failL := l.b.FreshLabel("ly_fail")
	contL := l.b.FreshLabel("ly_ok")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", cond, failL, contL)
	l.b.StartBlock(failL)
	p, n := l.lyPathText(path)
	l.emitRTCall("void @brava_rt_layout_fail(ptr %s, i64 %d, ptr %s, i64 %d, i64 %s)", c.st, reason, p, n, at)
	l.b.Emit("br label %%%s", contL)
	l.b.StartBlock(contL)
}

// lyInt renders v as an i64 immediate (two's complement for 2**63..).
func lyInt(v *big.Int) string {
	if v.BitLen() <= 63 || v.Sign() < 0 {
		return v.String()
	}
	t := new(big.Int).Sub(v, new(big.Int).Lsh(big.NewInt(1), 64))
	return t.String()
}

// lyScalar is the encoding of one scalar line (or List element).
type lyScalar struct {
	width  int64
	signed bool
	varint bool
	offset *big.Int
	codes  []*big.Int // an enumeration's code per member
	base   int64      // an enumeration subset's first ordinal
	mult   *big.Int   // a delta's scale, in delta steps
	little bool
	lsb    bool
	lo, hi *big.Int // the valid stored values (non-enumerations)
	ieee   bool     // the IEEE 754 bit pattern of a digits type (32 or 64 bits)
}

// lyScalarFor reads a scalar encoding from its line, or the type's
// default layout (R-16-LAYOUT-7) when sp is nil.
func lyScalarFor(ti *check.TypeInfo, sp *check.LayoutLineSpec, c lyCtx) lyScalar {
	var spec check.LayoutLineSpec
	if sp != nil {
		spec = *sp
	} else {
		spec = check.LayoutLineSpec{Width: -1, Times: -1}
		switch ti.Kind {
		case check.TkEnum:
		case check.TkReal:
			w, ok := check.IeeeLayoutWidth(ti)
			if !ok {
				lyNotLowered("a default layout for a Hardware float")
			}
			spec.Ieee, spec.Width = true, w
		case check.TkDecimal:
			// the minimal width of the span, offset from 'first, scaled
			// by the delta itself (R-16-LAYOUT-7)
			lo, hi, ok := check.LayoutDecimalBounds(ti)
			if !ok {
				lyNotLowered("a default layout for a delta type")
			}
			spec.Offset = lo
			spec.Width = int64(new(big.Int).Sub(hi, lo).BitLen())
			spec.Scale = new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(ti.DecScale)), nil))
		default:
			lo, hi, ok := check.LayoutScalarBounds(ti)
			if !ok {
				lyNotLowered(fmt.Sprintf("a default layout for %s", typeNameForLayout(ti)))
			}
			spec.Offset = lo
			spec.Width = int64(new(big.Int).Sub(hi, lo).BitLen())
		}
	}
	sc := lyScalar{width: spec.Width, signed: spec.Signed, varint: spec.Varint, offset: spec.Offset, little: c.little, lsb: c.lsb == 1}
	switch spec.Endian {
	case "little_endian":
		sc.little = true
	case "big_endian":
		sc.little = false
	}
	if sc.offset == nil {
		sc.offset = big.NewInt(0)
	}
	if ti.Kind == check.TkReal {
		sc.ieee = true
		return sc
	}
	if ti.Kind == check.TkEnum {
		names, defaults := check.EnumLayoutMembers(ti)
		codes, _ := check.LayoutCodesFor(spec, names, defaults)
		sc.codes = codes
		if ti.EnumSubset {
			sc.base = ti.Low
		}
		if sc.width < 0 {
			max := big.NewInt(0)
			for _, cd := range codes {
				if cd.Cmp(max) > 0 {
					max = cd
				}
			}
			sc.width = int64(max.BitLen())
		}
		return sc
	}
	if ti.Kind == check.TkDecimal {
		m, ok := check.LayoutScaleMultiple(spec.Scale, ti.DecScale)
		if !ok {
			lyNotLowered("an inexact scale")
		}
		sc.mult = m
	}
	dm, msg := check.LayoutStoredDomain(spec, ti)
	if msg == "" && dm.Lo != nil {
		sc.lo, sc.hi = dm.Lo, dm.Hi
	}
	if sc.width > 128 {
		lyNotLowered("a field wider than 128 bits")
	}
	return sc
}

// lyWide reports whether a scalar of ti in encoding sc goes through the
// 128-bit path: a field wider than 64 bits, or a value stored as i128
// (a wide range) that is not a delta (finding #630).
func lyWide(ti *check.TypeInfo, sc lyScalar) bool {
	if sc.varint || ti.Kind == check.TkEnum {
		return false
	}
	return sc.width > 64 || (ti.Kind != check.TkDecimal && ir.LLVMType(ti) == "i128")
}

// lyReadWide reads a field of up to 128 bits as an i128: two reads,
// the high part first in msb_first streams and the low 64 bits first in
// lsb_first ones, then the little_endian byte swap.
func (l *lowerer) lyReadWide(c lyCtx, sc lyScalar, path string) string {
	emit := func(format string, args ...any) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = "+format, append([]any{r}, args...)...)
		return r
	}
	if sc.width <= 64 {
		raw := l.lySwap(sc, l.lyRead(c, sc.width, path))
		return emit("zext i64 %s to i128", raw)
	}
	var hi, lo string
	if c.lsb == 1 {
		lo = l.lyRead(c, 64, path)
		hi = l.lyRead(c, sc.width-64, path)
	} else {
		hi = l.lyRead(c, sc.width-64, path)
		lo = l.lyRead(c, 64, path)
	}
	h := emit("zext i64 %s to i128", hi)
	hs := emit("shl i128 %s, 64", h)
	lz := emit("zext i64 %s to i128", lo)
	raw := emit("or i128 %s, %s", hs, lz)
	if sc.little != sc.lsb && sc.width%8 == 0 {
		l.addExtern("i128 @llvm.bswap.i128(i128)")
		sw := emit("call i128 @llvm.bswap.i128(i128 %s)", raw)
		if sc.width == 128 {
			return sw
		}
		raw = emit("lshr i128 %s, %d", sw, 128-sc.width)
	}
	return raw
}

// lyWriteWide writes the low sc.width bits of an i128 stored value, in
// the order lyReadWide reads them.
func (l *lowerer) lyWriteWide(c lyCtx, sc lyScalar, stored string) {
	emit := func(format string, args ...any) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = "+format, append([]any{r}, args...)...)
		return r
	}
	if sc.width <= 64 {
		t := emit("trunc i128 %s to i64", stored)
		l.lyWrite(c, sc.width, l.lySwap(sc, t))
		return
	}
	v := stored
	if sc.little != sc.lsb && sc.width%8 == 0 {
		l.addExtern("i128 @llvm.bswap.i128(i128)")
		if sc.width < 128 {
			v = emit("shl i128 %s, %d", v, 128-sc.width)
		}
		v = emit("call i128 @llvm.bswap.i128(i128 %s)", v)
	}
	lo := emit("trunc i128 %s to i64", v)
	hs := emit("lshr i128 %s, 64", v)
	hi := emit("trunc i128 %s to i64", hs)
	if c.lsb == 1 {
		l.lyWrite(c, 64, lo)
		l.lyWrite(c, sc.width-64, hi)
	} else {
		l.lyWrite(c, sc.width-64, hi)
		l.lyWrite(c, 64, lo)
	}
}

// lyDecodeWide decodes a scalar on the 128-bit path: sign extension,
// the OutOfRange check and clamp, the offset, then a delta's scale or
// the value's own storage.
func (l *lowerer) lyDecodeWide(c lyCtx, ti *check.TypeInfo, sc lyScalar, path string) value {
	emit := func(format string, args ...any) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = "+format, append([]any{r}, args...)...)
		return r
	}
	at := l.lyPosNow(c)
	stored := l.lyReadWide(c, sc, path)
	if sc.signed && sc.width < 128 {
		a := emit("shl i128 %s, %d", stored, 128-sc.width)
		stored = emit("ashr i128 %s, %d", a, 128-sc.width)
	}
	if sc.lo != nil && !lyCoversWidth(sc) {
		cmpLo, cmpHi := "slt", "sgt"
		if !sc.signed && sc.lo.Sign() >= 0 {
			cmpLo, cmpHi = "ult", "ugt"
		}
		lt := emit("icmp %s i128 %s, %s", cmpLo, stored, sc.lo.String())
		gt := emit("icmp %s i128 %s, %s", cmpHi, stored, sc.hi.String())
		bad := emit("or i1 %s, %s", lt, gt)
		l.lyFailIf(c, bad, lyFailOutOfRange, path, at)
		stored = emit("select i1 %s, i128 %s, i128 %s", bad, sc.lo.String(), stored)
	}
	v := stored
	if sc.offset.Sign() != 0 {
		v = emit("add i128 %s, %s", stored, sc.offset.String())
	}
	if ti.Kind == check.TkDecimal {
		return value{reg: emit("mul i128 %s, %s", v, sc.mult.String()), ty: "i128"}
	}
	llt := ir.LLVMType(ti)
	if llt == "i128" {
		return value{reg: v, ty: "i128"}
	}
	return value{reg: emit("trunc i128 %s to %s", v, llt), ty: llt}
}

// lyEncodeWide encodes a scalar on the 128-bit path.
func (l *lowerer) lyEncodeWide(c lyCtx, ti *check.TypeInfo, sc lyScalar, v value, path string) {
	emit := func(format string, args ...any) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = "+format, append([]any{r}, args...)...)
		return r
	}
	var w string
	switch {
	case ti.Kind == check.TkDecimal:
		x := coerce(l.b, v, "i128")
		w = emit("sdiv i128 %s, %s", x, sc.mult.String())
		if sc.mult.Cmp(big.NewInt(1)) != 0 {
			r := emit("srem i128 %s, %s", x, sc.mult.String())
			off := emit("icmp ne i128 %s, 0", r)
			l.lyFailIf(c, off, lyFailOutOfRange, path, l.lyPosNow(c))
		}
	case v.ty == "i128":
		w = v.reg
	case check.IsWord(ti):
		w = emit("zext %s %s to i128", v.ty, v.reg)
	default:
		w = emit("sext %s %s to i128", v.ty, v.reg)
	}
	if sc.offset.Sign() != 0 {
		w = emit("sub i128 %s, %s", w, sc.offset.String())
	}
	if sc.width < 128 {
		mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(sc.width)), big.NewInt(1))
		w = emit("and i128 %s, %s", w, mask.String())
	}
	l.lyWriteWide(c, sc, w)
}

func typeNameForLayout(ti *check.TypeInfo) string {
	if ti == nil {
		return "a type"
	}
	return fmt.Sprintf("kind %d", ti.Kind)
}

// lyRaw reads a scalar's stored bits (before sign extension).
func (l *lowerer) lyRaw(c lyCtx, sc lyScalar, path string) string {
	if sc.varint {
		return l.lyReadVarint(c, path)
	}
	raw := l.lyRead(c, sc.width, path)
	return l.lySwap(sc, raw)
}

// lySwap reverses the bytes of a whole-byte field under little_endian.
// The stream already carries a field low byte first under lsb_first and
// high byte first under msb_first; the bytes are reversed when the byte
// order asked for is the other one.
func (l *lowerer) lySwap(sc lyScalar, raw string) string {
	if sc.little == sc.lsb || sc.varint || sc.width < 16 || sc.width%8 != 0 {
		return raw
	}
	l.addExtern("i64 @llvm.bswap.i64(i64)")
	r := l.b.FreshReg()
	l.b.Emit("%s = call i64 @llvm.bswap.i64(i64 %s)", r, raw)
	if sc.width == 64 {
		return r
	}
	s := l.b.FreshReg()
	l.b.Emit("%s = lshr i64 %s, %d", s, r, 64-sc.width)
	return s
}

// lyDecodeScalar turns stored bits into a value of ti, recording
// OutOfRange / UnknownCode and clamping to a valid value.
func (l *lowerer) lyDecodeScalar(c lyCtx, ti *check.TypeInfo, sc lyScalar, raw, at, path string) value {
	stored := raw
	if sc.signed && !sc.varint && sc.width < 64 && sc.width > 0 {
		a := l.b.FreshReg()
		l.b.Emit("%s = shl i64 %s, %d", a, raw, 64-sc.width)
		b := l.b.FreshReg()
		l.b.Emit("%s = ashr i64 %s, %d", b, a, 64-sc.width)
		stored = b
	}
	llt := ir.LLVMType(ti)
	if ti.Kind == check.TkEnum {
		ord := "0"
		found := "false"
		for i, cd := range sc.codes {
			eq := l.b.FreshReg()
			l.b.Emit("%s = icmp eq i64 %s, %s", eq, stored, lyInt(cd))
			o := l.b.FreshReg()
			l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", o, eq, int64(i)+sc.base, ord)
			ord = o
			f := l.b.FreshReg()
			l.b.Emit("%s = or i1 %s, %s", f, found, eq)
			found = f
		}
		if len(sc.codes) == 0 {
			ord = fmt.Sprintf("%d", sc.base)
		}
		miss := l.b.FreshReg()
		l.b.Emit("%s = xor i1 %s, true", miss, found)
		l.lyFailIf(c, miss, lyFailUnknownCode, path, at)
		r := l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to %s", r, ord, llt)
		return value{reg: r, ty: llt}
	}
	if sc.lo != nil && !lyCoversWidth(sc) {
		cmpLo, cmpHi := "slt", "sgt"
		if !sc.signed && sc.lo.Sign() >= 0 {
			cmpLo, cmpHi = "ult", "ugt"
		}
		lt := l.b.FreshReg()
		l.b.Emit("%s = icmp %s i64 %s, %s", lt, cmpLo, stored, lyInt(sc.lo))
		gt := l.b.FreshReg()
		l.b.Emit("%s = icmp %s i64 %s, %s", gt, cmpHi, stored, lyInt(sc.hi))
		bad := l.b.FreshReg()
		l.b.Emit("%s = or i1 %s, %s", bad, lt, gt)
		l.lyFailIf(c, bad, lyFailOutOfRange, path, at)
		cl := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", cl, bad, lyInt(sc.lo), stored)
		stored = cl
	}
	if ti.Kind == check.TkChar {
		// A CodePoint is a code enumeration (R-02-CODE-1): the stored
		// number of a surrogate, or of a hole of a glyph subset, names
		// no member (finding #630).
		holes := append([]int64{}, ti.CharHoles...)
		bad := "false"
		if !ti.CharSubset || (ti.Low <= 0xDFFF && ti.High >= 0xD800) {
			ge := l.b.FreshReg()
			l.b.Emit("%s = icmp uge i64 %s, 55296", ge, stored)
			le := l.b.FreshReg()
			l.b.Emit("%s = icmp ule i64 %s, 57343", le, stored)
			bad = l.b.FreshReg()
			l.b.Emit("%s = and i1 %s, %s", bad, ge, le)
		}
		for _, h := range holes {
			eq := l.b.FreshReg()
			l.b.Emit("%s = icmp eq i64 %s, %d", eq, stored, h)
			o := l.b.FreshReg()
			l.b.Emit("%s = or i1 %s, %s", o, bad, eq)
			bad = o
		}
		if bad != "false" {
			l.lyFailIf(c, bad, lyFailUnknownCode, path, at)
			cl := l.b.FreshReg()
			fallback := int64(0)
			if ti.CharSubset {
				fallback = ti.Low
			}
			l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", cl, bad, fallback, stored)
			stored = cl
		}
	}
	if ti.Kind == check.TkDecimal {
		w := l.b.FreshReg()
		l.b.Emit("%s = sext i64 %s to i128", w, stored)
		o := l.b.FreshReg()
		l.b.Emit("%s = add i128 %s, %s", o, w, sc.offset.String())
		m := l.b.FreshReg()
		l.b.Emit("%s = mul i128 %s, %s", m, o, sc.mult.String())
		return value{reg: m, ty: "i128"}
	}
	v := stored
	if sc.offset.Sign() != 0 {
		a := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, %s", a, stored, lyInt(sc.offset))
		v = a
	}
	switch llt {
	case "i64":
		return value{reg: v, ty: "i64"}
	case "i1":
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, 0", r, v)
		return value{reg: r, ty: "i1"}
	case "i8", "i16", "i32":
		r := l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to %s", r, v, llt)
		return value{reg: r, ty: llt}
	}
	lyNotLowered("a scalar of LLVM type " + llt)
	return vZero
}

// lyCoversWidth reports whether every stored bit pattern is valid.
func lyCoversWidth(sc lyScalar) bool {
	if sc.varint {
		return false
	}
	var min, max big.Int
	if sc.signed {
		min.Lsh(big.NewInt(1), uint(sc.width-1))
		min.Neg(&min)
		max.Lsh(big.NewInt(1), uint(sc.width-1))
		max.Sub(&max, big.NewInt(1))
	} else {
		max.Lsh(big.NewInt(1), uint(sc.width))
		max.Sub(&max, big.NewInt(1))
	}
	return sc.lo.Cmp(&min) <= 0 && sc.hi.Cmp(&max) >= 0
}

// lyStoredOf turns a value of ti into its stored bits (masked to width).
func (l *lowerer) lyStoredOf(c lyCtx, ti *check.TypeInfo, sc lyScalar, v value, path string) string {
	var stored string
	switch {
	case ti.Kind == check.TkEnum:
		ord := l.b.FreshReg()
		l.b.Emit("%s = zext %s %s to i64", ord, v.ty, v.reg)
		code := "0"
		for i, cd := range sc.codes {
			eq := l.b.FreshReg()
			l.b.Emit("%s = icmp eq i64 %s, %d", eq, ord, int64(i)+sc.base)
			s := l.b.FreshReg()
			l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", s, eq, lyInt(cd), code)
			code = s
		}
		stored = code
	case ti.Kind == check.TkDecimal:
		q := l.b.FreshReg()
		l.b.Emit("%s = sdiv i128 %s, %s", q, coerce(l.b, v, "i128"), sc.mult.String())
		if sc.mult.Cmp(big.NewInt(1)) != 0 {
			r := l.b.FreshReg()
			l.b.Emit("%s = srem i128 %s, %s", r, coerce(l.b, v, "i128"), sc.mult.String())
			off := l.b.FreshReg()
			l.b.Emit("%s = icmp ne i128 %s, 0", off, r)
			l.lyFailIf(c, off, lyFailOutOfRange, path, l.lyPosNow(c))
		}
		o := l.b.FreshReg()
		l.b.Emit("%s = sub i128 %s, %s", o, q, sc.offset.String())
		t := l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to i64", t, o)
		stored = t
	default:
		w := v.reg
		switch v.ty {
		case "i1", "i8", "i16", "i32":
			z := l.b.FreshReg()
			l.b.Emit("%s = zext %s %s to i64", z, v.ty, v.reg)
			w = z
		case "i64":
		default:
			w = coerce(l.b, v, "i64")
		}
		stored = w
		if sc.offset.Sign() != 0 {
			s := l.b.FreshReg()
			l.b.Emit("%s = sub i64 %s, %s", s, w, lyInt(sc.offset))
			stored = s
		}
	}
	if !sc.varint && sc.width < 64 {
		m := l.b.FreshReg()
		l.b.Emit("%s = and i64 %s, %s", m, stored, lyInt(new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(sc.width)), big.NewInt(1))))
		stored = m
	}
	return stored
}

func (l *lowerer) lyWriteScalar(c lyCtx, sc lyScalar, stored string) {
	if sc.varint {
		l.lyWriteVarint(c, stored)
		return
	}
	l.lyWrite(c, sc.width, l.lySwap(sc, stored))
}

// lyExtras carries what earlier derived lines of the layout decoded for
// the field being placed.
type lyExtras struct {
	count    string   // count(xs): an i64 register
	present  string   // present(v) with a width: an i64 register
	sentinel *big.Int // present(v): unless K
	tag      string   // tag(u): the stored code register
	tagAt    string   // the bit position the tag starts at
	tagSpec  *check.LayoutLineSpec
	size     string // size(p), decoding: the field's extent in bits
	sizeAt   string // size(p), encoding: where its placeholder starts
	sizeSpec *check.LayoutLineSpec
}

// lyDecodeValue decodes one value of ti in the current function.
// lyIsString reports whether ti is a String, List(CodePoint) or its bounded
// form, the one default layout not derived element-wise (R-16-LAYOUT-7). A
// List of a subset of CodePoint (an Ascii, List(AsciiChar)) is a different
// type: its elements are the subset's members, so its layout is derived
// element-wise like every other List's (R-17-ASCII-7).
func lyIsString(ti *check.TypeInfo) bool {
	al := check.AsList(ti)
	if !check.IsCodePointList(al) {
		return false
	}
	var el *check.TypeInfo
	if al.Elem != nil {
		el = al.Elem
	} else if len(al.Params) >= 1 {
		el = al.Params[0]
	}
	return el != nil && !el.CharSubset
}

func (l *lowerer) lyDecodeValue(c lyCtx, ti *check.TypeInfo, sp *check.LayoutLineSpec, ex lyExtras, path string) value {
	if ti == nil {
		lyNotLowered("an untyped field")
	}
	if lyIsString(ti) {
		// a String's default layout (R-16-LAYOUT-7): its UTF-8 encoding
		// (the bytes of an encoding, R-03-STRING-4 item 3)
		p, n := l.lyPathText(path)
		given, cnt := 0, "0"
		if ex.count != "" {
			given, cnt = 1, ex.count
		}
		capacity := check.AsList(ti).BoundedCap
		var at string
		if ex.count == "" && capacity > 0 {
			// BoundedString(N) counts code points but is written as bytes:
			// its count is the byte count in the minimal width for 4 * N
			// (finding #1317); a larger count is out of range.
			at = l.lyPosNow(c)
			raw := l.lyRead(c, lyCapWidth(4*capacity), path)
			over := l.b.FreshReg()
			l.b.Emit("%s = icmp ugt i64 %s, %d", over, raw, 4*capacity)
			l.lyFailIf(c, over, lyFailOutOfRange, path, at)
			clamped := l.b.FreshReg()
			l.b.Emit("%s = select i1 %s, i64 0, i64 %s", clamped, over, raw)
			given, cnt = 1, clamped
		}
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_layout_read_string(ptr %s, ptr %s, i64 %d, i64 %s, i64 %d, ptr %s, i64 %d)", c.s, c.st, given, cnt, c.lsb, p, n)
		if at != "" {
			// more than N code points is out of range
			cps := l.seqCount(r)
			many := l.b.FreshReg()
			l.b.Emit("%s = icmp ugt i64 %s, %d", many, cps, capacity)
			l.lyFailIf(c, many, lyFailOutOfRange, path, at)
			kept := l.b.FreshReg()
			l.emitRTCallAssign(kept, "ptr @brava_rt_layout_clamp_string(ptr %s, i64 %d)", r, capacity)
			r = kept
		}
		return value{reg: r, ty: "ptr"}
	}
	switch ti.Kind {
	case check.TkRef:
		return l.lyDecodeOptional(c, ti, sp, ex, path)
	case check.TkSequence:
		return l.lyDecodeList(c, ti, sp, ex, path)
	case check.TkGroup, check.TkClass:
		fn := l.lyCodecFn(ti, "dec")
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(ptr %s, ptr %s)", r, fn, c.s, c.st)
		return value{reg: r, ty: "ptr"}
	case check.TkUnion:
		if ex.tag != "" {
			return l.lyDecodeVariant(c, ti, ex.tag, ex.tagAt, ex.tagSpec, path)
		}
		fn := l.lyCodecFn(ti, "dec")
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(ptr %s, ptr %s)", r, fn, c.s, c.st)
		return value{reg: r, ty: "ptr"}
	}
	sc := lyScalarFor(ti, sp, c)
	if sc.ieee {
		return l.lyDecodeIeee(c, ti, sc, path)
	}
	if lyWide(ti, sc) {
		return l.lyDecodeWide(c, ti, sc, path)
	}
	at := l.lyPosNow(c)
	return l.lyDecodeScalar(c, ti, sc, l.lyRaw(c, sc, path), at, path)
}

// lyDecodeIeee reads a digits type's IEEE 754 bit pattern and rejects,
// as OutOfRange, every pattern that is a NaN, an infinity, -0.0 or
// outside the type's range (R-16-LAYOUT-7); a rejected value is clamped
// to the type's first value.
func (l *lowerer) lyDecodeIeee(c lyCtx, ti *check.TypeInfo, sc lyScalar, path string) value {
	at := l.lyPosNow(c)
	raw := l.lyRaw(c, sc, path)
	var d, negZero string
	if sc.width == 32 {
		t := l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to i32", t, raw)
		f := l.b.FreshReg()
		l.b.Emit("%s = bitcast i32 %s to float", f, t)
		d = l.b.FreshReg()
		l.b.Emit("%s = fpext float %s to double", d, f)
		negZero = "2147483648"
	} else {
		d = l.b.FreshReg()
		l.b.Emit("%s = bitcast i64 %s to double", d, raw)
		negZero = "-9223372036854775808"
	}
	nan := l.b.FreshReg()
	l.b.Emit("%s = fcmp uno double %s, %s", nan, d, d)
	nz := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, %s", nz, raw, negZero)
	lt := l.b.FreshReg()
	l.b.Emit("%s = fcmp olt double %s, 0x%016X", lt, d, math.Float64bits(ti.RealLow))
	gt := l.b.FreshReg()
	l.b.Emit("%s = fcmp ogt double %s, 0x%016X", gt, d, math.Float64bits(ti.RealHigh))
	b1 := l.b.FreshReg()
	l.b.Emit("%s = or i1 %s, %s", b1, nan, nz)
	b2 := l.b.FreshReg()
	l.b.Emit("%s = or i1 %s, %s", b2, lt, gt)
	bad := l.b.FreshReg()
	l.b.Emit("%s = or i1 %s, %s", bad, b1, b2)
	l.lyFailIf(c, bad, lyFailOutOfRange, path, at)
	r := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, double 0x%016X, double %s", r, bad, math.Float64bits(ti.RealLow), d)
	return value{reg: r, ty: "double"}
}

// lyIeeeBits is the IEEE 754 bit pattern of v, zero-extended to i64. A
// value of a 32-bit type is a binary32 value held in a double (finding
// #606), so the narrowing is exact.
func (l *lowerer) lyIeeeBits(sc lyScalar, v value) string {
	d := coerce(l.b, v, "double")
	if sc.width == 32 {
		f := l.b.FreshReg()
		l.b.Emit("%s = fptrunc double %s to float", f, d)
		i := l.b.FreshReg()
		l.b.Emit("%s = bitcast float %s to i32", i, f)
		z := l.b.FreshReg()
		l.b.Emit("%s = zext i32 %s to i64", z, i)
		return z
	}
	i := l.b.FreshReg()
	l.b.Emit("%s = bitcast double %s to i64", i, d)
	return i
}

// lyEncodeValue encodes v, a value of ti, in the current function.
func (l *lowerer) lyEncodeValue(c lyCtx, ti *check.TypeInfo, sp *check.LayoutLineSpec, ex lyExtras, v value, path string) {
	if lyIsString(ti) {
		// a String's default layout (R-16-LAYOUT-7): its UTF-8 encoding
		given := 0
		if ex.count != "" {
			given = 1
		}
		if capacity := check.AsList(ti).BoundedCap; ex.count == "" && capacity > 0 {
			// the byte count in the minimal width for 4 * N (finding #1317)
			nb := l.b.FreshReg()
			l.emitRTCallAssign(nb, "i64 @brava_rt_layout_string_bytes(ptr %s)", coerce(l.b, v, "ptr"))
			l.lyWrite(c, lyCapWidth(4*capacity), nb)
			given = 1
		}
		l.emitRTCall("void @brava_rt_layout_write_string(ptr %s, ptr %s, ptr %s, i64 %d, i64 %d)", c.s, c.st, coerce(l.b, v, "ptr"), given, c.lsb)
		return
	}
	switch ti.Kind {
	case check.TkRef:
		l.lyEncodeOptional(c, ti, sp, ex, v, path)
		return
	case check.TkSequence:
		l.lyEncodeList(c, ti, sp, ex, v, path)
		return
	case check.TkGroup, check.TkClass:
		fn := l.lyCodecFn(ti, "enc")
		l.b.Emit("call void %s(ptr %s, ptr %s, ptr %s)", fn, c.s, c.st, coerce(l.b, v, "ptr"))
		return
	case check.TkUnion:
		if ex.tag != "" {
			l.lyEncodeVariant(c, ti, coerce(l.b, v, "ptr"), path)
			return
		}
		fn := l.lyCodecFn(ti, "enc")
		l.b.Emit("call void %s(ptr %s, ptr %s, ptr %s)", fn, c.s, c.st, coerce(l.b, v, "ptr"))
		return
	}
	sc := lyScalarFor(ti, sp, c)
	if sc.ieee {
		l.lyWriteScalar(c, sc, l.lyIeeeBits(sc, v))
		return
	}
	if lyWide(ti, sc) {
		l.lyEncodeWide(c, ti, sc, v, path)
		return
	}
	l.lyWriteScalar(c, sc, l.lyStoredOf(c, ti, sc, v, path))
}

// lyDecodeOptional decodes an @T: a presence bit (default), an earlier
// present(v) field, or a sentinel sharing the value's bits.
func (l *lowerer) lyDecodeOptional(c lyCtx, ti *check.TypeInfo, sp *check.LayoutLineSpec, ex lyExtras, path string) value {
	inner := ti.Elem
	llt := ir.LLVMType(ti)
	slot := l.lyAlloca(llt)
	var present, raw, at string
	var sc lyScalar
	switch {
	case ex.sentinel != nil:
		sc = lyScalarFor(inner, sp, c)
		at = l.lyPosNow(c)
		raw = l.lyRaw(c, sc, path)
		p := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, %s", p, raw, lyInt(ex.sentinel))
		present = p
	case ex.present != "":
		bad := l.b.FreshReg()
		l.b.Emit("%s = icmp ugt i64 %s, 1", bad, ex.present)
		l.lyFailIf(c, bad, lyFailOutOfRange, path, l.lyPosNow(c))
		p := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, 1", p, ex.present)
		present = p
	default:
		bit := l.lyRead(c, 1, path)
		p := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, 0", p, bit)
		present = p
	}
	yesL := l.b.FreshLabel("ly_some")
	noL := l.b.FreshLabel("ly_none")
	endL := l.b.FreshLabel("ly_opt")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", present, yesL, noL)
	l.b.StartBlock(yesL)
	var iv value
	if raw != "" {
		iv = l.lyDecodeScalar(c, inner, sc, raw, at, path)
	} else {
		iv = l.lyDecodeValue(c, inner, sp, lyExtras{count: ex.count}, path)
	}
	if llt == "ptr" {
		l.b.Emit("store ptr %s, ptr %s", coerce(l.b, iv, "ptr"), slot)
	} else {
		a := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s zeroinitializer, i1 true, 0", a, llt)
		b := l.b.FreshReg()
		l.b.Emit("%s = insertvalue %s %s, %s %s, 1", b, llt, a, iv.ty, iv.reg)
		l.b.Emit("store %s %s, ptr %s", llt, b, slot)
	}
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(noL)
	if llt == "ptr" {
		l.b.Emit("store ptr null, ptr %s", slot)
	} else {
		l.b.Emit("store %s zeroinitializer, ptr %s", llt, slot)
	}
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: llt, Addr: slot})
	return value{reg: r, ty: llt}
}

// lyPresentFlag is the i1 presence of an @T value.
func (l *lowerer) lyPresentFlag(v value) string {
	if v.ty == "ptr" {
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp ne ptr %s, null", r, v.reg)
		return r
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = extractvalue %s %s, 0", r, v.ty, v.reg)
	return r
}

func (l *lowerer) lyEncodeOptional(c lyCtx, ti *check.TypeInfo, sp *check.LayoutLineSpec, ex lyExtras, v value, path string) {
	inner := ti.Elem
	present := l.lyPresentFlag(v)
	if ex.sentinel == nil && ex.present == "" {
		z := l.b.FreshReg()
		l.b.Emit("%s = zext i1 %s to i64", z, present)
		l.lyWrite(c, 1, z)
	}
	yesL := l.b.FreshLabel("ly_some")
	noL := l.b.FreshLabel("ly_none")
	endL := l.b.FreshLabel("ly_opt")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", present, yesL, noL)
	l.b.StartBlock(yesL)
	var iv value
	if v.ty == "ptr" {
		iv = value{reg: v.reg, ty: "ptr"}
	} else {
		r := l.b.FreshReg()
		pt := v.ty[len("{i1, ") : len(v.ty)-1]
		l.b.Emit("%s = extractvalue %s %s, 1", r, v.ty, v.reg)
		iv = value{reg: r, ty: pt}
	}
	l.lyEncodeValue(c, inner, sp, lyExtras{count: ex.count}, iv, path)
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(noL)
	if ex.sentinel != nil {
		sc := lyScalarFor(inner, sp, c)
		l.lyWriteScalar(c, sc, lyInt(ex.sentinel))
	}
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
}

// lyCapWidth is the minimal width holding 0..capacity (R-17-BOUNDED-4,
// R-16-LAYOUT-7): the default layout's count of a bounded collection.
func lyCapWidth(capacity int64) int64 {
	return int64(bits.Len64(uint64(capacity)))
}

// lyElemMinBits is a lower bound of the bits one element takes.
func lyElemMinBits(ti *check.TypeInfo, sp *check.LayoutLineSpec) int64 {
	if sp != nil && sp.Each && sp.Width > 0 {
		return sp.Width
	}
	if ti == nil {
		return 0
	}
	switch check.AsList(ti).Kind {
	case check.TkRef, check.TkSequence:
		return 1
	case check.TkBoolean:
		return 1
	case check.TkByte:
		return 8
	}
	return 0
}

func (l *lowerer) lyDecodeList(c lyCtx, ti *check.TypeInfo, sp *check.LayoutLineSpec, ex lyExtras, path string) value {
	elem := seqElemTI(ti)
	if sp != nil && (sp.ToEnd || sp.Until != nil) {
		return l.lyDecodeOpenList(c, elem, sp, path)
	}
	var n string
	switch {
	case ex.count != "":
		n = ex.count
	case sp != nil && sp.Times >= 0:
		n = fmt.Sprintf("%d", sp.Times)
	case ti.BoundedCap > 0:
		// R-17-BOUNDED-4: a bounded list's count in the minimal width
		// for its capacity; a count above the capacity is out of range.
		at := l.lyPosNow(c)
		n = l.lyRead(c, lyCapWidth(ti.BoundedCap), path)
		over := l.b.FreshReg()
		l.b.Emit("%s = icmp ugt i64 %s, %d", over, n, ti.BoundedCap)
		l.lyFailIf(c, over, lyFailOutOfRange, path, at)
	default:
		n = l.lyReadVarint(c, path)
	}
	if mb := lyElemMinBits(elem, sp); mb > 0 {
		pos := l.lyLoadState(c, 0)
		nb := l.lyLoadState(c, 1)
		left := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, %s", left, nb, pos)
		// Compare against the available element count without overflowing
		// a bit-width multiplication on a large decoded count.
		available := l.b.FreshReg()
		l.b.Emit("%s = udiv i64 %s, %d", available, left, mb)
		short := l.b.FreshReg()
		l.b.Emit("%s = icmp ugt i64 %s, %s", short, n, available)
		huge := l.b.FreshReg()
		l.b.Emit("%s = icmp ugt i64 %s, 4611686018427387903", huge, n)
		bad := l.b.FreshReg()
		l.b.Emit("%s = or i1 %s, %s", bad, short, huge)
		l.lyFailIf(c, bad, lyFailTruncated, path, pos)
	}
	seq := l.b.FreshReg()
	l.emitSeqNewDesc(seq, l.collDescriptorOf(check.TkSequence, elem))
	iSlot := l.lyAlloca("i64")
	l.b.Emit("store i64 0, ptr %s", iSlot)
	headL := l.b.FreshLabel("ly_list")
	bodyL := l.b.FreshLabel("ly_elem")
	doneL := l.b.FreshLabel("ly_list_end")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	i := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp ult i64 %s, %s", more, i, n)
	e := l.lyLoadState(c, 2)
	ok := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 0", ok, e)
	go_ := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", go_, more, ok)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", go_, bodyL, doneL)
	l.b.StartBlock(bodyL)
	var ev value
	if sp != nil && sp.Each {
		ev = l.lyDecodeValue(c, elem, sp, lyExtras{}, path)
	} else {
		ev = l.lyDecodeValue(c, elem, nil, lyExtras{}, path)
	}
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", seq, slotEncode(l.b, ev))
	i2 := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i2, Ty: "i64", Addr: iSlot})
	inc := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", inc, i2)
	l.b.Emit("store i64 %s, ptr %s", inc, iSlot)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
	return value{reg: seq, ty: "ptr"}
}

func (l *lowerer) lyEncodeList(c lyCtx, ti *check.TypeInfo, sp *check.LayoutLineSpec, ex lyExtras, v value, path string) {
	elem := seqElemTI(ti)
	open := sp != nil && (sp.ToEnd || sp.Until != nil)
	if open && sp.Until != nil && !sp.Each {
		lyNotLowered("`until K` after elements without a width (`W bits each`)")
	}
	seq := coerce(l.b, v, "ptr")
	n := l.seqCount(seq)
	switch {
	case open:
	case ex.count != "":
	case sp != nil && sp.Times >= 0:
		ne := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, %d", ne, n, sp.Times)
		l.lyFailIf(c, ne, lyFailSize, path, l.lyPosNow(c))
	case ti.BoundedCap > 0:
		l.lyWrite(c, lyCapWidth(ti.BoundedCap), n)
	default:
		l.lyWriteVarint(c, n)
	}
	iSlot := l.lyAlloca("i64")
	l.b.Emit("store i64 0, ptr %s", iSlot)
	headL := l.b.FreshLabel("ly_list")
	bodyL := l.b.FreshLabel("ly_elem")
	doneL := l.b.FreshLabel("ly_list_end")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	i := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, doneL)
	l.b.StartBlock(bodyL)
	raw := l.seqAt(seq, i)
	ev := slotDecode(l.b, raw, ir.LLVMType(elem))
	if sp != nil && sp.Each {
		l.lyEncodeValue(c, elem, sp, lyExtras{}, ev, path)
	} else {
		l.lyEncodeValue(c, elem, nil, lyExtras{}, ev, path)
	}
	inc := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", inc, i)
	l.b.Emit("store i64 %s, ptr %s", inc, iSlot)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
	if open && sp.Until != nil {
		// The terminator follows the elements; the checker keeps K out
		// of the elements' encoded domain (R-16-LAYOUT-4).
		l.lyWriteScalar(c, lyScalarFor(elem, sp, c), lyInt(sp.Until))
	}
}

// lyDecodeOpenList decodes a List ended `to end` (elements up to the end
// of the enclosing extent: the field's size(p), else the message) or
// `until K` (elements up to the first element whose stored bits are K;
// the terminator is consumed and not an element). R-16-LAYOUT-13.
func (l *lowerer) lyDecodeOpenList(c lyCtx, elem *check.TypeInfo, sp *check.LayoutLineSpec, path string) value {
	if sp.Until != nil && !sp.Each {
		lyNotLowered("`until K` after elements without a width (`W bits each`)")
	}
	seq := l.b.FreshReg()
	l.emitSeqNewDesc(seq, l.collDescriptorOf(check.TkSequence, elem))
	headL := l.b.FreshLabel("ly_open")
	testL := l.b.FreshLabel("ly_open_test")
	bodyL := l.b.FreshLabel("ly_open_elem")
	doneL := l.b.FreshLabel("ly_open_end")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	e := l.lyLoadState(c, 2)
	ok := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 0", ok, e)
	if sp.ToEnd {
		pos := l.lyLoadState(c, 0)
		nb := l.lyLoadState(c, 1)
		more := l.b.FreshReg()
		l.b.Emit("%s = icmp ult i64 %s, %s", more, pos, nb)
		go_ := l.b.FreshReg()
		l.b.Emit("%s = and i1 %s, %s", go_, more, ok)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", go_, bodyL, doneL)
	} else {
		l.b.Emit("br i1 %s, label %%%s, label %%%s", ok, testL, doneL)
		l.b.StartBlock(testL)
		sc := lyScalarFor(elem, sp, c)
		at := l.lyPosNow(c)
		raw := l.lyRaw(c, sc, path)
		term := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %s", term, raw, lyInt(sp.Until))
		// A truncated terminator read ends the loop with the failure set.
		e2 := l.lyLoadState(c, 2)
		bad := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, 0", bad, e2)
		stop := l.b.FreshReg()
		l.b.Emit("%s = or i1 %s, %s", stop, term, bad)
		rewindL := l.b.FreshLabel("ly_open_rewind")
		l.b.Emit("br i1 %s, label %%%s, label %%%s", stop, doneL, rewindL)
		l.b.StartBlock(rewindL)
		l.b.Emit("store i64 %s, ptr %s", at, l.lyState(c, 0))
		l.b.Emit("br label %%%s", bodyL)
	}
	l.b.StartBlock(bodyL)
	var ev value
	if sp.Each {
		ev = l.lyDecodeValue(c, elem, sp, lyExtras{}, path)
	} else {
		ev = l.lyDecodeValue(c, elem, nil, lyExtras{}, path)
	}
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", seq, slotEncode(l.b, ev))
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
	return value{reg: seq, ty: "ptr"}
}

// seqElemTI is a List's element type.
func seqElemTI(ti *check.TypeInfo) *check.TypeInfo {
	if ti.Elem != nil {
		return ti.Elem
	}
	if len(ti.Params) > 0 {
		return ti.Params[0]
	}
	lyNotLowered("a List of unknown element type")
	return nil
}

// lyCtxFor is the codec context of a type's own layout.
func lyCtxFor(ti *check.TypeInfo, s, st string) lyCtx {
	c := lyCtx{s: s, st: st}
	if ti != nil && ti.Layout != nil {
		order := ""
		for _, o := range ti.Layout.Options {
			switch o.Name {
			case "lsb_first":
				c.lsb = 1
			case "little_endian", "big_endian":
				order = o.Name
			}
		}
		// A layout naming lsb_first and no byte order is little_endian.
		c.little = order == "little_endian" || (order == "" && c.lsb == 1)
	}
	return c
}

// lyCodecFn returns (emitting on first use) the decoder or encoder of a
// group, class or union.
func (l *lowerer) lyCodecFn(ti *check.TypeInfo, dir string) string {
	ti = l.lyCanon(ti)
	key := layoutCodecKey{ti: ti, dir: dir}
	if l.layoutCodecs == nil {
		l.layoutCodecs = map[layoutCodecKey]string{}
	}
	if name, ok := l.layoutCodecs[key]; ok {
		return name
	}
	name := fmt.Sprintf("@__brava_layout_%s.%d", dir, len(l.layoutCodecs))
	l.layoutCodecs[key] = name
	saveFn, saveBlk := l.b.Fn, l.b.Block
	if dir == "dec" {
		l.b.NewFunction(fmt.Sprintf("internal ptr %s(ptr %%ly.s, ptr %%ly.st)", name), name)
	} else {
		l.b.NewFunction(fmt.Sprintf("internal void %s(ptr %%ly.s, ptr %%ly.st, ptr %%ly.v)", name), name)
	}
	l.b.StartBlock("entry")
	c := lyCtxFor(ti, "%ly.s", "%ly.st")
	owner := l.lyTypeName(ti)
	switch {
	case ti.Kind == check.TkUnion && dir == "dec":
		l.b.Emit("ret ptr %s", l.lyDecodeUnion(c, ti, owner).reg)
	case ti.Kind == check.TkUnion:
		l.lyEncodeUnion(c, ti, "%ly.v", owner)
		l.b.Emit("ret void")
	case dir == "dec":
		l.b.Emit("ret ptr %s", l.lyDecodeGroup(c, ti, owner))
	default:
		l.lyEncodeGroup(c, ti, "%ly.v", owner)
		l.b.Emit("ret void")
	}
	l.b.Fn, l.b.Block = saveFn, saveBlk
	return name
}

func (l *lowerer) lyTypeName(ti *check.TypeInfo) string {
	if ti.Layout != nil {
		return ti.Layout.Name.Name
	}
	if sym := l.cr.SymbolForType(ti); sym != nil {
		return sym.Name
	}
	if gl, ok := l.layoutForTypeInfo(ti); ok {
		return strings.SplitN(gl.typeName, ".", 2)[0]
	}
	return "value"
}

// lyGroupLines returns a group's layout lines: its explicit layout, or
// one bare line per field in declaration order (R-16-LAYOUT-7).
func lyGroupLines(ti *check.TypeInfo) []check.LayoutLineSpec {
	var out []check.LayoutLineSpec
	if ti.Layout != nil {
		for _, line := range ti.Layout.Lines {
			out = append(out, check.ParseLayoutLine(line))
		}
		return out
	}
	for _, f := range ti.Fields {
		out = append(out, check.LayoutLineSpec{Kind: check.LyBare, Name: f.Name, Width: -1, Times: -1})
	}
	return out
}

func lyFieldType(ti *check.TypeInfo, name string) *check.TypeInfo {
	for _, f := range ti.Fields {
		if f.Name == name {
			return f.Type
		}
	}
	return nil
}

// lyConstStored is a wire constant's (or peek's) value as the stream
// carries it: a whole-byte constant follows the line's byte order like a
// field (`16 bits = 2` under little_endian is the bytes 2, 0), so its
// bytes are reversed exactly when lySwap would reverse a field's.
func lyConstStored(c lyCtx, sp check.LayoutLineSpec) *big.Int {
	little := c.little
	switch sp.Endian {
	case "little_endian":
		little = true
	case "big_endian":
		little = false
	}
	v := sp.Value
	if little == (c.lsb == 1) || sp.Width < 16 || sp.Width%8 != 0 || v.Sign() < 0 {
		return v
	}
	n := int(sp.Width / 8)
	be := v.Bytes()
	if len(be) > n {
		return v
	}
	full := make([]byte, n)
	copy(full[n-len(be):], be)
	for i, j := 0, n-1; i < j; i, j = i+1, j-1 {
		full[i], full[j] = full[j], full[i]
	}
	return new(big.Int).SetBytes(full)
}

// lyConstLine handles the wire constants shared by every layout.
func (l *lowerer) lyConstLine(c lyCtx, sp check.LayoutLineSpec, dec bool, path string) bool {
	switch sp.Kind {
	case check.LyConst:
		stored := lyConstStored(c, sp)
		if dec {
			at := l.lyPosNow(c)
			raw := l.lyRead(c, sp.Width, path)
			ne := l.b.FreshReg()
			l.b.Emit("%s = icmp ne i64 %s, %s", ne, raw, lyInt(stored))
			l.lyFailIf(c, ne, lyFailConstant, path, at)
		} else {
			l.lyWrite(c, sp.Width, lyInt(stored))
		}
	case check.LyReserved:
		if dec {
			at := l.lyPosNow(c)
			raw := l.lyRead(c, sp.Width, path)
			ne := l.b.FreshReg()
			l.b.Emit("%s = icmp ne i64 %s, 0", ne, raw)
			l.lyFailIf(c, ne, lyFailReserved, path, at)
		} else {
			l.lyWrite(c, sp.Width, "0")
		}
	case check.LyAlign:
		p, n := l.lyPathText(path)
		if dec {
			l.emitRTCall("void @brava_rt_layout_align_read(ptr %s, ptr %s, i64 %d, i64 %d, ptr %s, i64 %d)", c.s, c.st, sp.Width, c.lsb, p, n)
		} else {
			l.emitRTCall("void @brava_rt_layout_align_write(ptr %s, ptr %s, i64 %d, i64 %d)", c.s, c.st, sp.Width, c.lsb)
		}
	case check.LyPeek:
		if dec {
			posP := l.lyState(c, 0)
			pos := l.b.FreshReg()
			l.b.EmitLoad(ir.Load{Dst: pos, Ty: "i64", Addr: posP})
			raw := l.lyRead(c, sp.Width, path)
			l.b.Emit("store i64 %s, ptr %s", pos, posP)
			ne := l.b.FreshReg()
			l.b.Emit("%s = icmp ne i64 %s, %s", ne, raw, lyInt(lyConstStored(c, sp)))
			l.lyFailIf(c, ne, lyFailConstant, path, pos)
		}
	default:
		return false
	}
	return true
}

func (l *lowerer) lyGroupLayout(ti *check.TypeInfo) groupLayout {
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok {
		lyNotLowered("a group without a registered struct layout")
	}
	return gl
}

// lyDecodeGroup emits a group decoder body; it returns the object.
func (l *lowerer) lyDecodeGroup(c lyCtx, ti *check.TypeInfo, owner string) string {
	gl := l.lyGroupLayout(ti)
	obj := l.allocObject(gl)
	l.inlineFieldInit(gl, obj)
	lines := lyGroupLines(ti)
	ex := map[string]*lyExtras{}
	get := func(n string) *lyExtras {
		if ex[n] == nil {
			ex[n] = &lyExtras{}
		}
		return ex[n]
	}
	for i := range lines {
		sp := lines[i]
		path := owner + "." + sp.Name
		switch sp.Kind {
		case check.LyCount:
			if sp.Varint {
				get(sp.Name).count = l.lyReadVarint(c, path)
			} else {
				get(sp.Name).count = l.lyRead(c, sp.Width, path)
			}
		case check.LyPresent:
			if sp.Sentinel != nil {
				get(sp.Name).sentinel = sp.Sentinel
			} else {
				get(sp.Name).present = l.lyRead(c, sp.Width, path)
			}
		case check.LyTag:
			get(sp.Name).tagAt = l.lyPosNow(c)
			get(sp.Name).tag = l.lyRead(c, sp.Width, path)
			get(sp.Name).tagSpec = &lines[i]
		case check.LySize:
			sz := l.lyRead(c, sp.Width, path)
			if sp.InBytes {
				b := l.b.FreshReg()
				l.b.Emit("%s = shl i64 %s, 3", b, sz)
				sz = b
			}
			get(sp.Name).size = sz
		case check.LyField, check.LyBare:
			ft := lyFieldType(ti, sp.Name)
			var spp *check.LayoutLineSpec
			if sp.Kind == check.LyField {
				spp = &lines[i]
			}
			e := lyExtras{}
			if x := ex[sp.Name]; x != nil {
				e = *x
			}
			var v value
			if e.size != "" {
				v = l.lyDecodeSized(c, ft, spp, e, path)
			} else {
				v = l.lyDecodeValue(c, ft, spp, e, path)
			}
			idx, ok := gl.fieldIndex(sp.Name)
			if !ok {
				lyNotLowered("a field missing from its struct layout")
			}
			if l.inlineFieldStoreValue(gl, obj, idx, v) {
				// the field holds a copy in its inline block (a bounded
				// value of non-holding parts): the decoded List or String
				// is given back (finding #1940)
				l.dropSeq(v)
				continue
			}
			fp := l.fieldGEP(gl, obj, idx)
			l.storeField(gl, fp, idx, coerce(l.b, v, gl.fieldTypes[idx]))
		default:
			if !l.lyConstLine(c, sp, true, owner) {
				lyNotLowered("a layout line of this shape")
			}
		}
	}
	return obj
}

// lyEncodeGroup emits a group encoder body for the object in reg obj.
func (l *lowerer) lyEncodeGroup(c lyCtx, ti *check.TypeInfo, obj, owner string) {
	gl := l.lyGroupLayout(ti)
	load := func(name string) value {
		idx, ok := gl.fieldIndex(name)
		if !ok {
			lyNotLowered("a field missing from its struct layout")
		}
		fp := l.fieldGEP(gl, obj, idx)
		r := l.loadField(gl, fp, idx, nil)
		return value{reg: r, ty: gl.fieldTypes[idx]}
	}
	lines := lyGroupLines(ti)
	ex := map[string]*lyExtras{}
	get := func(n string) *lyExtras {
		if ex[n] == nil {
			ex[n] = &lyExtras{}
		}
		return ex[n]
	}
	for i := range lines {
		sp := lines[i]
		path := owner + "." + sp.Name
		switch sp.Kind {
		case check.LyCount:
			ft := lyFieldType(ti, sp.Name)
			fv := load(sp.Name)
			n := l.b.FreshReg()
			if lyIsString(ft) { // a String's count is its UTF-8 bytes (R-16-LAYOUT-7)
				l.emitRTCallAssign(n, "i64 @brava_rt_layout_string_bytes(ptr %s)", coerce(l.b, fv, "ptr"))
			} else {
				n = l.seqCount(coerce(l.b, fv, "ptr"))
			}
			if sp.Varint {
				l.lyWriteVarint(c, n)
			} else {
				limit := lyInt(new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(sp.Width)), big.NewInt(1)))
				over := l.b.FreshReg()
				l.b.Emit("%s = icmp ugt i64 %s, %s", over, n, limit)
				l.lyFailIf(c, over, lyFailCountTooBig, path, l.lyPosNow(c))
				l.lyWrite(c, sp.Width, n)
			}
			get(sp.Name).count = n
		case check.LyPresent:
			if sp.Sentinel != nil {
				get(sp.Name).sentinel = sp.Sentinel
			} else {
				p := l.lyPresentFlag(load(sp.Name))
				z := l.b.FreshReg()
				l.b.Emit("%s = zext i1 %s to i64", z, p)
				l.lyWrite(c, sp.Width, z)
				get(sp.Name).present = z
			}
		case check.LyTag:
			ut := lyFieldType(ti, sp.Name)
			u := coerce(l.b, load(sp.Name), "ptr")
			code := l.lyUnionCode(ut, u, &lines[i])
			l.lyWrite(c, sp.Width, code)
			get(sp.Name).tag = code
			get(sp.Name).tagSpec = &lines[i]
		case check.LySize:
			get(sp.Name).sizeAt = l.lyPosNow(c)
			get(sp.Name).sizeSpec = &lines[i]
			l.lyWrite(c, sp.Width, "0")
		case check.LyField, check.LyBare:
			ft := lyFieldType(ti, sp.Name)
			var spp *check.LayoutLineSpec
			if sp.Kind == check.LyField {
				spp = &lines[i]
			}
			e := lyExtras{}
			if x := ex[sp.Name]; x != nil {
				e = *x
			}
			start := ""
			if e.sizeAt != "" {
				start = l.lyPosNow(c)
			}
			l.lyEncodeValue(c, ft, spp, e, load(sp.Name), path)
			if e.sizeAt != "" {
				l.lyPatchSize(c, e, start, owner+"."+e.sizeSpec.Name)
			}
		default:
			if !l.lyConstLine(c, sp, false, owner) {
				lyNotLowered("a layout line of this shape")
			}
		}
	}
}

// lyDecodeSized decodes a field placed after its size(p) line: the
// field's bits are exactly the size read, so a `to end` list inside it
// ends there, a field shorter or longer than its size is SizeMismatch,
// and a size past the message end is Truncated.
func (l *lowerer) lyDecodeSized(c lyCtx, ft *check.TypeInfo, sp *check.LayoutLineSpec, ex lyExtras, path string) value {
	return l.lyDecodeSizedBy(c, ft, sp, ex, path, nil)
}

// lyDecodeSizedBy is lyDecodeSized with the bounded body given by body
// (a union's variant under size(U), finding #630) when non-nil.
func (l *lowerer) lyDecodeSizedBy(c lyCtx, ft *check.TypeInfo, sp *check.LayoutLineSpec, ex lyExtras, path string, body func() value) value {
	start := l.lyPosNow(c)
	nb := l.lyLoadState(c, 1)
	left := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, %s", left, nb, start)
	short := l.b.FreshReg()
	l.b.Emit("%s = icmp ugt i64 %s, %s", short, ex.size, left)
	l.lyFailIf(c, short, lyFailTruncated, path, start)
	end := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, %s", end, start, ex.size)
	bound := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", bound, short, nb, end)
	l.b.Emit("store i64 %s, ptr %s", bound, l.lyState(c, 1))
	var v value
	if body != nil {
		v = body()
	} else {
		v = l.lyDecodeValue(c, ft, sp, ex, path)
	}
	pos := l.lyPosNow(c)
	off := l.b.FreshReg()
	l.b.Emit("%s = icmp ne i64 %s, %s", off, pos, bound)
	l.lyFailIf(c, off, lyFailSize, path, pos)
	l.b.Emit("store i64 %s, ptr %s", nb, l.lyState(c, 1))
	return v
}

// lyPatchSize writes a size(p) field once p is encoded: the bits p took
// (in bytes under `in bytes`, SizeMismatch unless whole), CountTooLarge
// when the size does not fit the line's width.
func (l *lowerer) lyPatchSize(c lyCtx, ex lyExtras, start, path string) {
	sp := ex.sizeSpec
	end := l.lyPosNow(c)
	sz := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, %s", sz, end, start)
	if sp.InBytes {
		rem := l.b.FreshReg()
		l.b.Emit("%s = and i64 %s, 7", rem, sz)
		part := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, 0", part, rem)
		l.lyFailIf(c, part, lyFailSize, path, start)
		b := l.b.FreshReg()
		l.b.Emit("%s = lshr i64 %s, 3", b, sz)
		sz = b
	}
	limit := lyInt(new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(sp.Width)), big.NewInt(1)))
	over := l.b.FreshReg()
	l.b.Emit("%s = icmp ugt i64 %s, %s", over, sz, limit)
	l.lyFailIf(c, over, lyFailCountTooBig, path, ex.sizeAt)
	l.b.Emit("store i64 %s, ptr %s", ex.sizeAt, l.lyState(c, 0))
	l.lyWrite(c, sp.Width, sz)
	l.b.Emit("store i64 %s, ptr %s", end, l.lyState(c, 0))
}

// lyUnionTag returns a union's tag line (its own layout's, or tagSpec)
// and the code of each case.
func (l *lowerer) lyUnionCodes(ut *check.TypeInfo, tagSpec *check.LayoutLineSpec) (int64, []*big.Int) {
	var names []string
	for _, uc := range ut.Cases {
		names = append(names, uc.Name)
	}
	if tagSpec == nil && ut.Layout != nil {
		for _, line := range ut.Layout.Lines {
			if sp := check.ParseLayoutLine(line); sp.Kind == check.LyTag {
				s := sp
				tagSpec = &s
				break
			}
		}
	}
	spec := check.LayoutLineSpec{Width: -1, Times: -1}
	if tagSpec != nil {
		spec = *tagSpec
	}
	codes, _ := check.LayoutCodesFor(spec, names, nil)
	width := spec.Width
	if width < 0 {
		width = int64(big.NewInt(int64(len(names) - 1)).BitLen())
		if len(names) <= 1 {
			width = 0
		}
	}
	return width, codes
}

func (l *lowerer) lyVariants(ut *check.TypeInfo) []variantLayout {
	ut = l.lyCanon(ut)
	vls, ok := l.unionLayouts[ut]
	if !ok {
		if k := l.lyRegisteredUnion(ut); k != nil {
			vls, ok = l.unionLayouts[k]
		}
	}
	if !ok {
		lyNotLowered("a union without registered variant layouts")
	}
	var out []variantLayout
	for _, uc := range ut.Cases {
		vl, ok := vls[uc.Name]
		if !ok {
			lyNotLowered("a union variant without a layout")
		}
		out = append(out, vl)
	}
	return out
}

// lyCanon is the type a codec keys on. While a generic instance is
// lowered, each of its type-parameter nodes is overwritten in place with
// its type argument (lowerGenericInstance), so one node pointer stands
// for a different type in each instance: keying a codec or a union's
// variant layouts on it gives every instance the first instance's codec,
// or none (findings #2304, #2247). The key is the type argument itself.
func (l *lowerer) lyCanon(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil {
		return ti
	}
	if param, ok := l.instOrigParam[ti]; ok {
		if arg := l.instSubst[param]; arg != nil && arg != ti {
			return arg
		}
	}
	return ti
}

// lyRegisteredUnion is the union whose variant layouts were registered
// for ut, when ut is not that node itself: a type argument that is a
// copy of the union's TypeInfo sharing its cases, as a link's generic
// send or receive carries it (finding #2304).
func (l *lowerer) lyRegisteredUnion(ut *check.TypeInfo) *check.TypeInfo {
	if ut == nil || ut.Kind != check.TkUnion || len(ut.Cases) == 0 {
		return nil
	}
	for k := range l.unionLayouts {
		if len(k.Params) == 0 && len(k.Cases) == len(ut.Cases) && &k.Cases[0] == &ut.Cases[0] {
			return k
		}
	}
	if b := l.countedUnion(ut); b != nil {
		if _, ok := l.unionLayouts[b]; ok {
			return b
		}
	}
	return nil
}

// lyUnionCode is the stored tag code of the union value u.
func (l *lowerer) lyUnionCode(ut *check.TypeInfo, u string, tagSpec *check.LayoutLineSpec) string {
	_, codes := l.lyUnionCodes(ut, tagSpec)
	vls := l.lyVariants(ut)
	tag := l.unionTag(ut, u)
	code := "0"
	for i, vl := range vls {
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", eq, tag, vl.tag)
		s := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", s, eq, lyInt(codes[i]), code)
		code = s
	}
	return code
}

// lyDecodeUnion emits a union decoder body (its default or own layout).
func (l *lowerer) lyDecodeUnion(c lyCtx, ut *check.TypeInfo, owner string) value {
	width, _ := l.lyUnionCodes(ut, nil)
	if ut.Layout == nil {
		at := l.lyPosNow(c)
		tag := l.lyRead(c, width, owner)
		return l.lyDecodeVariant(c, ut, tag, at, nil, owner)
	}
	var out value
	tag, at := "0", "0"
	size := ""
	for _, line := range ut.Layout.Lines {
		sp := check.ParseLayoutLine(line)
		switch sp.Kind {
		case check.LyTag:
			at = l.lyPosNow(c)
			tag = l.lyRead(c, sp.Width, owner)
		case check.LySize:
			size = l.lyRead(c, sp.Width, owner)
			if sp.InBytes {
				b := l.b.FreshReg()
				l.b.Emit("%s = shl i64 %s, 3", b, size)
				size = b
			}
		case check.LyVariant:
			if size != "" {
				tg, a := tag, at
				out = l.lyDecodeSizedBy(c, nil, nil, lyExtras{size: size}, owner, func() value {
					return l.lyDecodeVariant(c, ut, tg, a, nil, owner)
				})
				continue
			}
			out = l.lyDecodeVariant(c, ut, tag, at, nil, owner)
		default:
			if !l.lyConstLine(c, sp, true, owner) {
				lyNotLowered("a union layout line of this shape")
			}
		}
	}
	return out
}

// lyDecodeVariant decodes the variant body the stored code tag selects.
func (l *lowerer) lyDecodeVariant(c lyCtx, ut *check.TypeInfo, tag, at string, tagSpec *check.LayoutLineSpec, owner string) value {
	_, codes := l.lyUnionCodes(ut, tagSpec)
	vls := l.lyVariants(ut)
	slot := l.lyAlloca("ptr")
	endL := l.b.FreshLabel("ly_variant_end")
	for i, vl := range vls {
		hitL := l.b.FreshLabel("ly_variant")
		nextL := l.b.FreshLabel("ly_variant_next")
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %s", eq, tag, lyInt(codes[i]))
		l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, hitL, nextL)
		l.b.StartBlock(hitL)
		obj := l.allocVariant(vl)
		tp := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 0", tp, vl.typeName, obj)
		l.b.Emit("store %s %d, ptr %s", vl.tagType(), vl.tag, tp)
		for j, fname := range vl.fieldNames {
			var fti *check.TypeInfo
			if j < len(vl.fieldTypeInfos) {
				fti = vl.fieldTypeInfos[j]
			}
			if fti == nil {
				fti = lyCaseFieldType(ut, i, j)
			}
			v := l.lyDecodeValue(c, fti, nil, lyExtras{}, owner+"."+ut.Cases[i].Name+"."+fname)
			fp := l.variantGEP(vl, obj, j)
			l.storePayload(vl, fp, j, coerce(l.b, v, vl.fieldTypes[j]))
		}
		l.b.Emit("store ptr %s, ptr %s", obj, slot)
		l.b.Emit("br label %%%s", endL)
		l.b.StartBlock(nextL)
	}
	p, n := l.lyPathText(owner)
	l.emitRTCall("void @brava_rt_layout_fail(ptr %s, i64 %d, ptr %s, i64 %d, i64 %s)", c.st, lyFailUnknownTag, p, n, at)
	// An unknown tag still yields a value of the union: its first
	// variant's body decoded from no further bits is not available, so
	// the decoder returns the first variant with zeroed payload.
	if len(vls) > 0 {
		vl := vls[0]
		obj := l.allocVariant(vl)
		tp := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 0", tp, vl.typeName, obj)
		l.b.Emit("store %s %d, ptr %s", vl.tagType(), vl.tag, tp)
		l.b.Emit("store ptr %s, ptr %s", obj, slot)
	} else {
		l.b.Emit("store ptr null, ptr %s", slot)
	}
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: slot})
	return value{reg: r, ty: "ptr"}
}

func lyCaseFieldType(ut *check.TypeInfo, i, j int) *check.TypeInfo {
	if i < len(ut.Cases) && j < len(ut.Cases[i].Fields) {
		return ut.Cases[i].Fields[j].Type
	}
	lyNotLowered("a union variant field of unknown type")
	return nil
}

// lyUnionLines reads a union's own layout lines, in order.
func lyUnionLines(ut *check.TypeInfo) []check.LayoutLineSpec {
	out := make([]check.LayoutLineSpec, len(ut.Layout.Lines))
	for i, line := range ut.Layout.Lines {
		out[i] = check.ParseLayoutLine(line)
	}
	return out
}

// lyEncodeUnion emits a union encoder body (default or own layout).
func (l *lowerer) lyEncodeUnion(c lyCtx, ut *check.TypeInfo, u, owner string) {
	width, _ := l.lyUnionCodes(ut, nil)
	if ut.Layout == nil {
		l.lyWrite(c, width, l.lyUnionCode(ut, u, nil))
		l.lyEncodeVariant(c, ut, u, owner)
		return
	}
	var sz lyExtras
	for i, line := range ut.Layout.Lines {
		sp := check.ParseLayoutLine(line)
		switch sp.Kind {
		case check.LyTag:
			l.lyWrite(c, sp.Width, l.lyUnionCode(ut, u, nil))
		case check.LySize:
			specs := lyUnionLines(ut)
			sz.sizeAt = l.lyPosNow(c)
			sz.sizeSpec = &specs[i]
			l.lyWrite(c, sp.Width, "0")
		case check.LyVariant:
			if sz.sizeAt != "" {
				start := l.lyPosNow(c)
				l.lyEncodeVariant(c, ut, u, owner)
				l.lyPatchSize(c, sz, start, owner)
				continue
			}
			l.lyEncodeVariant(c, ut, u, owner)
		default:
			if !l.lyConstLine(c, sp, false, owner) {
				lyNotLowered("a union layout line of this shape")
			}
		}
	}
}

// lyEncodeVariant encodes the body of the variant u holds.
func (l *lowerer) lyEncodeVariant(c lyCtx, ut *check.TypeInfo, u, owner string) {
	vls := l.lyVariants(ut)
	tag := l.unionTag(ut, u)
	endL := l.b.FreshLabel("ly_variant_end")
	for i, vl := range vls {
		hitL := l.b.FreshLabel("ly_variant")
		nextL := l.b.FreshLabel("ly_variant_next")
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", eq, tag, vl.tag)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, hitL, nextL)
		l.b.StartBlock(hitL)
		for j, fname := range vl.fieldNames {
			var fti *check.TypeInfo
			if j < len(vl.fieldTypeInfos) {
				fti = vl.fieldTypeInfos[j]
			}
			if fti == nil {
				fti = lyCaseFieldType(ut, i, j)
			}
			fp := l.variantGEP(vl, u, j)
			r := l.loadPayload(vl, fp, j, nil)
			l.lyEncodeValue(c, fti, nil, lyExtras{}, value{reg: r, ty: vl.fieldTypes[j]}, owner+"."+ut.Cases[i].Name+"."+fname)
		}
		l.b.Emit("br label %%%s", endL)
		l.b.StartBlock(nextL)
	}
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
}

// lowerLayoutCall lowers Layout.decode(T, bytes) / Layout.encode(value)
// (§17.32, R-16-LAYOUT-11).
func (l *lowerer) lowerLayoutCall(x *parse.CallExpr) (value, bool) {
	op := check.LayoutCallOp(l.cr, x)
	if op == "" {
		return value{}, false
	}
	return l.lyCodecCall(x, op, false)
}

// lowerHardwareRawCall lowers Hardware.Raw's constructors and operations
// (§17.21, R-17-HW-13/14). A Raw is a runtime seq: slot 0 holds the bit
// length, the later slots the bytes carrying the bits, numbered as in a
// Layout byte message (runtime/layout.brava).
func (l *lowerer) lowerHardwareRawCall(x *parse.CallExpr) (value, bool) {
	op := check.HardwareRawOp(l.cr, x)
	switch op {
	case "":
		return value{}, false
	case "decode", "encode":
		return l.lyCodecCall(x, op, true)
	case "to_bytes", "bit_length":
		raw := coerce(l.b, l.lowerExprV(x.Args[0].Value), "ptr")
		r := l.b.FreshReg()
		if op == "bit_length" {
			r = l.seqAt(raw, "0")
			return value{reg: r, ty: "i64"}, true
		}
		l.emitRTCallAssign(r, "ptr @brava_rt_layout_raw_bytes(ptr %s)", raw)
		return value{reg: r, ty: "ptr"}, true
	}
	// A constructor: Raw(bytes), Raw(bytes, bits), Raw(address, length).
	first := l.lowerExprV(x.Args[0].Value)
	if len(x.Args) == 1 {
		bytes := coerce(l.b, first, "ptr")
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_layout_raw_new(ptr %s, i64 -1)", bytes)
		return value{reg: r, ty: "ptr"}, true
	}
	second := coerce(l.b, l.lowerExprV(x.Args[1].Value), "i64")
	if at := l.cr.TypeOf[x.Args[0].Value]; at != nil && at.Kind == check.TkIntegral {
		n := coerce(l.b, first, "i64")
		addr := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", addr, n)
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_layout_raw_from_memory(ptr %s, i64 %s)", addr, second)
		return value{reg: r, ty: "ptr"}, true
	}
	bytes := coerce(l.b, first, "ptr")
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_layout_raw_new(ptr %s, i64 %s)", bytes, second)
	return value{reg: r, ty: "ptr"}, true
}

// lyCodecCall lowers decode / encode over List(Byte) (Layout) or, when
// raw, over Hardware.Raw: the same codec, with the message length the
// Raw's bit length instead of its bytes' and no whole-byte padding.
func (l *lowerer) lyCodecCall(x *parse.CallExpr, op string, raw bool) (value, bool) {
	t := check.LayoutCallType(l.cr, x, op)
	if (t == nil || t.Kind == check.TkBad) && (op == "encode" || op == "encode_checked") && len(x.Args) > 0 {
		t = l.exprTypeInfo(x.Args[0].Value)
	}
	if t == nil || t.Kind == check.TkBad {
		return value{}, false
	}
	if l.instSubst != nil && openTI(t, 0) {
		t = l.substInstance(t, l.instSubst, 0)
	}
	st := l.lyAlloca("[6 x i64]")
	owner := l.lyTypeName(t)
	if op == "decode" {
		if len(x.Args) < 2 {
			return value{}, false
		}
		bytes := coerce(l.b, l.lowerExprV(x.Args[1].Value), "ptr")
		var nb, rawBytes string
		if raw {
			nb = l.seqAt(bytes, "0")
			b2 := l.b.FreshReg()
			l.emitRTCallAssign(b2, "ptr @brava_rt_layout_raw_bytes(ptr %s)", bytes)
			bytes = b2
			rawBytes = b2
		} else {
			n := l.seqCount(bytes)
			nb = l.b.FreshReg()
			l.b.Emit("%s = mul i64 %s, 8", nb, n)
		}
		c := lyCtxFor(t, bytes, st)
		l.b.Emit("store i64 0, ptr %s", l.lyState(c, 0))
		l.b.Emit("store i64 %s, ptr %s", nb, l.lyState(c, 1))
		l.b.Emit("store i64 0, ptr %s", l.lyState(c, 2))
		v := l.lyDecodeValue(c, t, nil, lyExtras{}, owner)
		p, pn := l.lyPathText(owner)
		if raw {
			l.emitRTCall("void @brava_rt_layout_raw_finish(ptr %s, ptr %s, i64 %d)", st, p, pn)
			// the byte copy of the Raw is the codec's own: given back
			// once read (finding #1940)
			l.dropSeq(value{reg: rawBytes, ty: "ptr"})
		} else {
			l.emitRTCall("void @brava_rt_layout_finish(ptr %s, ptr %s, i64 %d, ptr %s, i64 %d)", bytes, st, c.lsb, p, pn)
		}
		return l.lyResult(c, x, v, t, "LayoutDecodeError"), true
	}
	v := l.lowerExprV(x.Args[0].Value)
	if lt := ir.LLVMType(t); lt != v.ty {
		v = value{reg: coerce(l.b, v, lt), ty: lt}
	}
	seq := l.b.FreshReg()
	l.emitSeqNewRawTag(seq, check.SlotTagU8)
	c := lyCtxFor(t, seq, st)
	l.b.Emit("store i64 0, ptr %s", l.lyState(c, 0))
	l.b.Emit("store i64 0, ptr %s", l.lyState(c, 1))
	l.b.Emit("store i64 0, ptr %s", l.lyState(c, 2))
	l.lyEncodeValue(c, t, nil, lyExtras{}, v, owner)
	out := seq
	if raw {
		bits := l.lyPosNow(c)
		out = l.b.FreshReg()
		l.emitRTCallAssign(out, "ptr @brava_rt_layout_raw_new(ptr %s, i64 %s)", seq, bits)
		// the encoder's byte List is copied into the Raw: given back
		// (finding #1940)
		l.dropSeq(value{reg: seq, ty: "ptr"})
	}
	if op != "encode_checked" && !check.LayoutEncodeIsPartial(t) {
		return value{reg: out, ty: "ptr"}, true
	}
	return l.lyResult(c, x, value{reg: out, ty: "ptr"}, nil, "LayoutEncodeError"), true
}

// lyResult builds Ok(v) when the state block holds no failure and
// Err(LayoutDecodeError / LayoutEncodeError) otherwise. The Ok result
// takes the value v; on a failure the value is not wanted and is given
// back here (a decoded type's own walk, ti; the encoder's byte List,
// ti == nil), so the partly built group does not outlive the call
// (finding #1773).
func (l *lowerer) lyResult(c lyCtx, x *parse.CallExpr, v value, ti *check.TypeInfo, errGroup string) value {
	rt := l.cr.TypeOf[x]
	var errTI *check.TypeInfo
	if rt != nil {
		for _, f := range rt.Fields {
			if f.Name == "error" {
				errTI = f.Type
			}
		}
	}
	if errTI == nil {
		lyNotLowered("a Layout call without its Result type")
	}
	gl, ok := l.layoutForTypeInfo(errTI)
	if !ok {
		gl, ok = l.groupLayouts[errGroup]
	}
	if !ok {
		lyNotLowered("the " + errGroup + " group layout")
	}
	slot := l.lyAlloca("ptr")
	e := l.lyLoadState(c, 2)
	okc := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 0", okc, e)
	okL := l.b.FreshLabel("ly_ok_result")
	errL := l.b.FreshLabel("ly_err_result")
	endL := l.b.FreshLabel("ly_result")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", okc, okL, errL)
	l.b.StartBlock(okL)
	okv := l.buildResult(rt, 0, v)
	l.b.Emit("store ptr %s, ptr %s", okv.reg, slot)
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(errL)
	if ti == nil {
		l.dropSeq(v)
	} else if l.holdsEnds(ti, 0) {
		l.walkHeld("release", v, ti)
	}
	obj := l.allocObject(gl)
	store := func(field string, val value) {
		idx, ok := gl.fieldIndex(field)
		if !ok {
			return
		}
		fp := l.fieldGEP(gl, obj, idx)
		l.storeField(gl, fp, idx, coerce(l.b, val, gl.fieldTypes[idx]))
	}
	pathPtrP := l.lyState(c, 4)
	pathPtr := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: pathPtr, Ty: "ptr", Addr: pathPtrP})
	// the path is a static String (lyPathText); none recorded: the empty
	// one
	hasPath := l.b.FreshReg()
	l.b.Emit("%s = icmp ne ptr %s, null", hasPath, pathPtr)
	path := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, ptr %s, ptr %s", path, hasPath, pathPtr, l.staticString("").reg)
	reason := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, 1", reason, e)
	if errGroup == "LayoutDecodeError" {
		store("bit_offset", value{reg: l.lyLoadState(c, 3), ty: "i64"})
	}
	store("field_path", value{reg: path, ty: "ptr"})
	if idx, ok := gl.fieldIndex("reason"); ok {
		rr := reason
		if ft := gl.fieldTypes[idx]; ft != "i64" {
			t := l.b.FreshReg()
			l.b.Emit("%s = trunc i64 %s to %s", t, reason, ft)
			rr = t
		}
		store("reason", value{reg: rr, ty: gl.fieldTypes[idx]})
	}
	errv := l.buildResult(rt, 1, value{reg: obj, ty: "ptr"})
	l.b.Emit("store ptr %s, ptr %s", errv.reg, slot)
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: slot})
	return value{reg: r, ty: "ptr"}
}

// lyPathText is a field path for a failure report: a static String (the
// runtime keeps it, the decoder's error carries it as its field_path), and
// its length word, unused (0).
func (l *lowerer) lyPathText(path string) (string, int) {
	return l.staticString(path).reg, 0
}

// lyAllocaAlign is lyAlloca with an alignment of its own (a block whose
// payload is aligned beyond its type's, inline_value_union.go).
func (l *lowerer) lyAllocaAlign(ty string, align int) string {
	l.layoutSlots++
	name := fmt.Sprintf("%%ly.slot%d", l.layoutSlots)
	entry := l.b.Fn.Blocks[0]
	entry.Lines = append([]string{fmt.Sprintf("  %s = alloca %s, align %d", name, ty, align)}, entry.Lines...)
	return name
}
