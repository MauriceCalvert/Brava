package lower

import (
	"bravac/lower/facts"
	"fmt"
	"hash/fnv"
	"math/big"
	"sort"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// lowerMathIntegerCall recognises calls to Math.quotient / Math.remainder
// and lowers them inline with a divisor-zero check. R-09-DIV-2 requires
// DivisionByZero panic on a zero divisor. Both are Euclidean (§17.4,
// the reference interpreter's `quot` / `rem`): `a = q * b + r` with
// `r` in `0..|b|-1`, computed as LLVM's truncating sdiv/srem and then
// adjusted (euclidean). Returns (zero-value, false) when x is not such
// a call.
func (l *lowerer) lowerMathIntegerCall(x *parse.CallExpr) (value, bool) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok || len(x.Args) != 2 {
		return value{}, false
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok || obj.Name.Name != "Math" {
		return value{}, false
	}
	switch mem.Member.Name {
	case "quotient", "remainder":
	default:
		return value{}, false
	}
	op := "sdiv"
	if mem.Member.Name == "remainder" {
		op = "srem"
	}
	// Finding #453: a wide (more than 64-bit worst case) operand is
	// divided exactly at 128 bits — `Math.quotient(big * 3, 4)` from
	// R-02-INT_RANGE-3 — and the quotient narrowed back with a check.
	if l.wideQuotient(x) {
		// An unsigned 64-bit word operand divides by its unsigned value
		// (finding #506) — lowerWide zero-extends it.
		a := l.lowerWide(x.Args[0].Value)
		b := l.lowerWide(x.Args[1].Value)
		l.emitDivZeroCheck(b, "i128")
		ua := l.regUnsigned(a) || l.exprReadsUnsigned(x.Args[0].Value) || l.isWordExpr(x.Args[0].Value)
		ub := l.regUnsigned(b) || l.exprReadsUnsigned(x.Args[1].Value) || l.isWordExpr(x.Args[1].Value)
		// At 136 bits, each operand by its own reading (finding #722),
		// the Euclidean result is exact; it is then read back at 128 bits:
		// unsigned where it is a remainder or quotient of an unsigned
		// dividend by a non-negative divisor, signed otherwise, a value
		// that does not fit (the quotient of the smallest 128-bit value by
		// -1, FX14: `sdiv i128` overflowed) panicking RangeOverflow.
		return l.wideQuotientV(x, op, a, b, ua, ub), true
	}
	// Every other operand pair divides at 128 bits too: the quotient of
	// the smallest 64-bit value by -1 is 2 ** 63, which `sdiv i64` cannot
	// hold (FX14); the result is narrowed with a check.
	lv, rv := l.lowerExprV(x.Args[0].Value), l.lowerExprV(x.Args[1].Value)
	return l.wordQuotientV(x, op, lv, rv), true
}

// wordQuotientV is `Math.quotient` / `Math.remainder` (op) of two operands
// on the word (lv, rv): divided at 128 bits, the divisor checked, the
// Euclidean result a T (quotientAtT), the exact Integral, or narrowed with
// a check (the quotient of the smallest 64-bit value by -1 is 2 ** 63).
// Shared by both paths.
func (l *lowerer) wordQuotientV(x *parse.CallExpr, op string, lv, rv value) value {
	if v, ok := l.wordQuotient64(x, op, coerce(l.b, lv, "i64"), coerce(l.b, rv, "i64")); ok {
		return v
	}
	a := l.liftI128(value{reg: coerce(l.b, lv, "i64"), ty: "i64"}, false)
	b := l.liftI128(value{reg: coerce(l.b, rv, "i64"), ty: "i64"}, false)
	l.emitDivZeroCheck(b, "i128")
	r := l.euclidean(op, a, b, "i128")
	if v, ok := l.quotientAtT(x, a, b, r); ok {
		return v
	}
	if check.IsWide(l.cr.TypeOf[x]) {
		// The exact Integral result (the checker's courier type): checked
		// where it is bound (R-09-DIV-3).
		return value{reg: r, ty: "i128"}
	}
	return l.narrowWide(r)
}

// wordQuotient64 is wordQuotientV at the word: the Euclidean quotient or
// remainder of two 64-bit operands computed at 64 bits, the hardware's
// divide, where the result is no exact Integral (a 128-bit value) and its
// type's bounds are words. The one quotient past the word, the smallest
// word divided by -1, is 2^63, which no such result holds: it panics
// RangeOverflow as the narrowing at 128 bits does. Every remainder by -1
// is 0, so -1 divides as 1 there (srem of the smallest word by -1 is
// undefined in LLVM). ok is false where the 128-bit path applies.
func (l *lowerer) wordQuotient64(x *parse.CallExpr, op, a, b string) (value, bool) {
	t := l.cr.TypeOf[x]
	if check.IsWide(t) {
		return value{}, false
	}
	var lo, hi *big.Int
	if t != nil && t.Kind != check.TkBad && !check.IsIntegralCourier(t) {
		var ok bool
		if lo, hi, ok = boundsI128(t); !ok || lo.Cmp(minI64) < 0 || hi.Cmp(big.NewInt(1<<63-1)) > 0 {
			return value{}, false
		}
		for i, reg := range []string{a, b} {
			if e := x.Args[i].Value; isLiteralArgExpr(e) || check.IsIntegerIntermediate(l.cr, e) {
				l.emitBoundCheck(reg, lo.Int64(), hi.Int64(), "RangeOverflow")
			}
		}
	}
	l.emitDivZeroCheck(b, "i64")
	byMinusOne := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, -1", byMinusOne, b)
	if op == "sdiv" {
		smallest := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, -9223372036854775808", smallest, a)
		past := l.b.FreshReg()
		l.b.Emit("%s = and i1 %s, %s", past, byMinusOne, smallest)
		// the quotient of the smallest word by -1 is past i64 (a limit)
		l.emitCheckNot(facts.CheckLimit, past, panicWith("RangeOverflow"))
	}
	divisor := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i64 1, i64 %s", divisor, byMinusOne, b)
	r := l.euclidean(op, a, divisor, "i64")
	if op == "sdiv" {
		negated := l.b.FreshReg()
		l.b.Emit("%s = sub i64 0, %s", negated, a)
		q := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", q, byMinusOne, negated, r)
		r = q
	}
	if lo != nil {
		l.emitBoundCheck(r, lo.Int64(), hi.Int64(), "RangeOverflow")
	}
	return value{reg: r, ty: "i64"}, true
}

// wideQuotientV is `Math.quotient(a, b)` / `Math.remainder(a, b)` (op sdiv
// / srem) on the 128-bit operands a and b, each read unsigned where ua /
// ub say, the divisor checked by the caller: the Euclidean result exact at
// 136 bits, read back at 128 bits (unsigned where it is a remainder or
// quotient of an unsigned dividend by a non-negative divisor, signed
// otherwise, RangeOverflow where it does not fit), then a T result
// (quotientAtT), a word, the exact Integral or narrowed to its type.
// Shared by both paths.
func (l *lowerer) wideQuotientV(x *parse.CallExpr, op, a, b string, ua, ub bool) value {
	ea, eb := l.ext136(a, ua), l.ext136(b, ub)
	w := l.euclidean(op, ea, eb, "i136")
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i136 %s to i128", r, w)
	bNonNeg := false
	if iv, ok := check.IntIntervalOf(l.cr, x.Args[1].Value); ok && iv.Lo.Sign() >= 0 {
		bNonNeg = true
	}
	if ua && (op == "srem" || bNonNeg) {
		l.markUnsigned(r)
	} else {
		fits := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i136 %s, %s", fits, l.ext136(r, false), w)
		bad := l.b.FreshLabel("wide_div_fail")
		ok := l.b.FreshLabel("wide_div_ok")
		l.checkBranch(facts.CheckLimit, fits, true, ok, bad, panicWith("RangeOverflow"))
		l.b.StartBlock(ok)
	}
	if v, ok := l.quotientAtT(x, a, b, r); ok {
		return v
	}
	rt := l.cr.TypeOf[x]
	if check.IsWord(rt) && !l.isWideTyped(x.Args[0].Value) && !l.isWideTyped(x.Args[1].Value) {
		// A word result is the word: checked and carried in 64 bits,
		// as every word value (the arithmetic around it reads it so).
		return l.narrowWideTo(r, rt)
	}
	if ua || ub || l.isWideTyped(x.Args[0].Value) || l.isWideTyped(x.Args[1].Value) {
		// The exact Integral result stays at 128 bits, checked where
		// it is bound (findings #514, #722).
		return value{reg: r, ty: "i128"}
	}
	return l.narrowWideTo(r, l.cr.TypeOf[x])
}

// quotientAtT finishes `Math.quotient(a, b)` / `Math.remainder(a, b)` of
// a bounded T (§17.4: `quotient(a: T: Discrete, b: T) return T`): an
// argument T does not type already (a literal, an integer intermediate) is
// bound to T, and the exact result r is a T, each checked (RangeOverflow;
// the prover discharges them at compile time). ok is false when T is the
// exact Integral (only intermediates type it): that result is checked
// where it is bound.
func (l *lowerer) quotientAtT(x *parse.CallExpr, a, b, r string) (value, bool) {
	t := l.cr.TypeOf[x]
	if t == nil || t.Kind == check.TkBad || check.IsIntegralCourier(t) {
		return value{}, false
	}
	lo, hi, ok := boundsI128(t)
	if !ok {
		return value{}, false
	}
	for i, reg := range []string{a, b} {
		if e := x.Args[i].Value; isLiteralArgExpr(e) || check.IsIntegerIntermediate(l.cr, e) {
			l.emitI128BoundCheck(reg, lo, hi, "RangeOverflow")
		}
	}
	l.emitI128BoundCheck(r, lo, hi, "RangeOverflow")
	if check.IsWide(t) {
		return value{reg: r, ty: "i128"}, true
	}
	n := l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to i64", n, r)
	return value{reg: n, ty: "i64"}, true
}

// isLiteralArgExpr: an integer or real literal, possibly negated.
func isLiteralArgExpr(e parse.Expr) bool {
	switch v := e.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		return true
	case *parse.UnaryExpr:
		return isLiteralArgExpr(v.X)
	}
	return false
}

// euclidean emits the Euclidean quotient (op "sdiv") or remainder (op
// "srem") of a and b at integer type ty. The truncating remainder r has
// a's sign; when it is negative the Euclidean remainder is r + |b| and the
// quotient moves one step away from zero's side of b (q - 1 for b > 0,
// q + 1 for b < 0), so a = q * b + r still holds. Neither step overflows:
// r + |b| lies in 1..|b|-1, and a quotient adjusted is never the extreme
// value (that needs r = 0).
func (l *lowerer) euclidean(op, a, b, ty string) string {
	t := l.b.FreshReg()
	l.b.Emit("%s = srem %s %s, %s", t, ty, a, b)
	neg := l.b.FreshReg()
	l.b.Emit("%s = icmp slt %s %s, 0", neg, ty, t)
	bPos := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt %s %s, 0", bPos, ty, b)
	if op == "srem" {
		up := l.b.FreshReg()
		l.b.Emit("%s = add %s %s, %s", up, ty, t, b)
		down := l.b.FreshReg()
		l.b.Emit("%s = sub %s %s, %s", down, ty, t, b)
		adj := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, %s %s, %s %s", adj, bPos, ty, up, ty, down)
		r := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, %s %s, %s %s", r, neg, ty, adj, ty, t)
		return r
	}
	q := l.b.FreshReg()
	l.b.Emit("%s = sdiv %s %s, %s", q, ty, a, b)
	dec := l.b.FreshReg()
	l.b.Emit("%s = sub %s %s, 1", dec, ty, q)
	inc := l.b.FreshReg()
	l.b.Emit("%s = add %s %s, 1", inc, ty, q)
	adj := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, %s %s, %s %s", adj, bPos, ty, dec, ty, inc)
	r := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, %s %s, %s %s", r, neg, ty, adj, ty, q)
	return r
}

// hardwareOps is the closed set of Hardware fixed-width-integer
// operations (§17.21). Membership gates lowerHardwareOpCall.
var hardwareOps = map[string]bool{
	"bit_and": true, "bit_or": true, "bit_xor": true, "bit_not": true,
	"shift_left": true, "shift_right": true,
	"rotate_left": true, "rotate_right": true,
	"wrap_add": true, "wrap_sub": true, "wrap_mul": true,
	"bit": true, "set_bit": true, "clear_bit": true, "toggle_bit": true,
	"count_ones": true, "count_zeros": true,
	"count_leading_zeros": true, "count_trailing_zeros": true,
}

// ensureLLVMDecl adds a `declare ...` line for an LLVM intrinsic to the
// module, deduped via declaredExterns keyed by the @name. The decl text
// is the signature WITHOUT the leading `declare` keyword (AddExtern adds
// it). Parametric intrinsics (llvm.ctpop.iW, llvm.fshl.iW, ...) vary by
// width, so they cannot live in the static runtimeExterns table.
func (l *lowerer) ensureLLVMDecl(name, decl string) {
	if l.declaredExterns[name] {
		return
	}
	l.declaredExterns[name] = true
	l.addExtern(decl)
}

// hwOperandType recovers the Hardware fixed-width TypeInfo (carrying
// HwBits / HwSigned) for a Hardware-op operand. It first reads the
// checker's TypeOf for the node; when that is missing or carries no
// HwBits, it recovers the type from the operand's *shape*:
//
//   - `lst[i]` (IndexExpr): the element type of the List/sequence being
//     subscripted. The checker records TypeOf for a scalar subscript only
//     for selected element kinds (TkDecimal, Hardware ints; finding #264),
//     and not at all for nodes inside a *loaded stdlib package*, where
//     cr.TypeOf is not populated. Without this recovery, a Hardware op
//     over a subscript — `wrap_add(s[i], s[j])` pervasively in
//     random.brava — finds HwBits == 0, declines, and the fallthrough
//     path silently emits 0. Reading the array's TypeOf.Elem (which the
//     subscript-read lowering at expr.go already relies on) restores the
//     element's HwBits so the op computes at its true width.
//
// Returns nil when no Hardware type can be determined, so the caller
// declines and a genuinely non-Hardware bare bit_*/shift_* still routes
// to its own lowering.
func (l *lowerer) hwOperandType(e parse.Expr) *check.TypeInfo {
	if ti := l.cr.TypeOf[e]; ti != nil && ti.HwBits != 0 {
		return ti
	}
	if ix, ok := e.(*parse.IndexExpr); ok {
		if _, isRange := ix.Index.(*parse.RangeExpr); !isRange {
			at := l.cr.TypeOf[ix.Array]
			// The checker types a scalar List subscript only for selected
			// element kinds (TkDecimal, Hardware ints; finding #264). When
			// TypeOf is absent or non-sequence, recover the sequence type
			// from the array identifier's resolved symbol (the lowerer
			// already reads sym.Type for the LLVM type), so
			// `wrap_add(s[i], …)` over a List(Uint32) parameter resolves
			// its element width.
			if at == nil || at.Kind != check.TkSequence {
				if id, ok := ix.Array.(*parse.IdentExpr); ok {
					if sym, ok := l.cr.Refs[id]; ok && sym != nil && sym.Type != nil {
						at = sym.Type
					}
				}
			}
			if at != nil && at.Kind == check.TkSequence {
				if elem := setElemType(at); elem != nil && elem.HwBits != 0 {
					return elem
				}
			}
		}
	}
	// Nested Hardware-op operand: `rotate_left(bit_xor(s[id], s[ia]), 16)`
	// in quarter_round. A Hardware op (`is intrinsic`) declares a generic
	// `T` return, so cr.TypeOf for the inner call is a TkTypeParam carrying
	// no HwBits. The op result has the same width as its first value
	// operand, so recover the width by recursing into that operand. Without
	// this, a width-sensitive op (rotate, shift) over a Hardware-op result
	// finds HwBits == 0, declines, and folds to 0 — corrupting random.brava's
	// ChaCha state (#264).
	if call, ok := e.(*parse.CallExpr); ok {
		// A conversion to a Hardware type (`Hardware.Uint8(x)`, or bare
		// `Uint8(x)` after `use Hardware` in a gateway) has that type,
		// whether or not the checker recorded it (finding #497).
		if tn, ok := hardwareOpName(call.Func); ok {
			if ti := hardwareTypeByName(tn); ti != nil && ti.HwBits != 0 {
				return ti
			}
		}
		if op, ok := hardwareOpName(call.Func); ok && hardwareOps[op] && len(call.Args) > 0 {
			if inner := l.hwOperandType(call.Args[0].Value); inner != nil && inner.HwBits != 0 {
				return inner
			}
		}
	}
	return l.cr.TypeOf[e]
}

var hwTypes map[string]*check.TypeInfo

// hardwareTypeByName returns the TypeInfo of Hardware's fixed-width
// integer type name (Uint8, Int32, ...), or nil.
func hardwareTypeByName(name string) *check.TypeInfo {
	if hwTypes == nil {
		m := map[string]*check.TypeInfo{}
		if pkg := check.BuildUniverse().Packages["Hardware"]; pkg != nil {
			for n, ss := range pkg.Members.Symbols {
				if len(ss) > 0 && ss[0].Kind == check.SymType && ss[0].Type != nil {
					m[n] = ss[0].Type
				}
			}
		}
		hwTypes = m
	}
	return hwTypes[name]
}

// hardwareOpName returns the bare op name of a Hardware-op callee —
// `bit_xor(...)` (IdentExpr) or `Hardware.bit_xor(...)` (MemberExpr on
// the `Hardware` namespace) — and whether the callee has that shape.
// Mirrors the callee dispatch in lowerHardwareOpCall so nested-operand
// width recovery (hwOperandType) and the op lowering agree on what counts
// as a Hardware op.
func hardwareOpName(fn parse.Expr) (string, bool) {
	switch f := fn.(type) {
	case *parse.MemberExpr:
		if obj, ok := f.Object.(*parse.IdentExpr); ok && obj.Name.Name == "Hardware" {
			return f.Member.Name, true
		}
	case *parse.IdentExpr:
		return f.Name.Name, true
	}
	return "", false
}

// hwArgIW lowers an operand and narrows it to the iW representation
// (no-op at W==64; trunc otherwise). The Hardware value pipeline keeps
// values as i64 in the SSA stream (the universe LLVMType of a TkIntegral
// is i64); ops are computed at the native width and re-extended.
func (l *lowerer) hwArgIW(e parse.Expr, W int) string {
	v := coerce(l.b, l.lowerExprV(e), "i64")
	if W == 64 {
		return v
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i64 %s to i%d", r, v, W)
	return r
}

// hwResultFromIW re-extends an iW op result back to the i64 stream value
// (zext for unsigned types, sext for signed — preserving the two's-
// complement interpretation downstream conversions expect).
func (l *lowerer) hwResultFromIW(reg string, W int, signed bool) value {
	if W == 64 {
		return value{reg: reg, ty: "i64"}
	}
	r := l.b.FreshReg()
	ext := "zext"
	if signed {
		ext = "sext"
	}
	l.b.Emit("%s = %s i%d %s to i64", r, ext, W, reg)
	return value{reg: r, ty: "i64"}
}

// lowerHardwareOpCall recognises a Hardware fixed-width-integer operation
// — `Hardware.bit_or(...)` (qualified) or the bare `bit_or(...)` form the
// runtime/stdlib uses (random.brava) — and lowers it at the operand's
// native bit width. Width + signedness come from the first operand's
// TypeInfo (HwBits, set per Hardware type in universe.go). The arm
// declines (false) when the op name is not a Hardware op or the first
// operand is not a Hardware fixed-width int (HwBits == 0), so bare bit_*
// over Count / Byte still routes to the Bits intrinsic path. Closes the
// "Hardware values / ops lower to 0" defect (finding #200): every op now
// computes at iW with the correct mask, wrap modulus, rotation, signed/
// unsigned shift, and population/leading/trailing counts.
func (l *lowerer) lowerHardwareOpCall(x *parse.CallExpr) (value, bool) {
	var op string
	switch f := x.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Hardware" {
			return value{}, false
		}
		op = f.Member.Name
	case *parse.IdentExpr:
		op = f.Name.Name
	default:
		return value{}, false
	}
	if !hardwareOps[op] || len(x.Args) == 0 {
		return value{}, false
	}
	// Width/signedness from the first (value) operand. Decline when the
	// operand is not a Hardware fixed-width int so non-Hardware bare
	// bit_*/shift_* calls fall through to their own lowering.
	ti := l.hwOperandType(x.Args[0].Value)
	if ti == nil || ti.HwBits == 0 {
		return value{}, false
	}
	W, signed := ti.HwBits, ti.HwSigned
	iW := fmt.Sprintf("i%d", W)

	switch op {
	case "bit_and", "bit_or", "bit_xor", "wrap_add", "wrap_sub", "wrap_mul":
		llop := map[string]string{
			"bit_and": "and", "bit_or": "or", "bit_xor": "xor",
			"wrap_add": "add", "wrap_sub": "sub", "wrap_mul": "mul",
		}[op]
		a := l.hwArgIW(x.Args[0].Value, W)
		b := l.hwArgIW(x.Args[1].Value, W)
		r := l.b.FreshReg()
		l.b.Emit("%s = %s %s %s, %s", r, llop, iW, a, b)
		return l.hwResultFromIW(r, W, signed), true

	case "bit_not":
		a := l.hwArgIW(x.Args[0].Value, W)
		r := l.b.FreshReg()
		l.b.Emit("%s = xor %s %s, -1", r, iW, a)
		return l.hwResultFromIW(r, W, signed), true

	case "shift_left", "shift_right":
		amt64 := coerce(l.b, l.lowerExprV(x.Args[1].Value), "i64")
		amt64 = l.maskShiftCount(amt64, W)
		a := l.hwArgIW(x.Args[0].Value, W)
		amtW := amt64
		if W != 64 {
			t := l.b.FreshReg()
			l.b.Emit("%s = trunc i64 %s to i%d", t, amt64, W)
			amtW = t
		}
		r := l.b.FreshReg()
		llop := "shl"
		if op == "shift_right" {
			// Arithmetic shift on signed types (sign bit replicated),
			// logical on unsigned — R-17-HW-6.
			if signed {
				llop = "ashr"
			} else {
				llop = "lshr"
			}
		}
		l.b.Emit("%s = %s %s %s, %s", r, llop, iW, a, amtW)
		return l.hwResultFromIW(r, W, signed), true

	case "rotate_left", "rotate_right":
		amt64 := coerce(l.b, l.lowerExprV(x.Args[1].Value), "i64")
		amt64 = l.maskShiftCount(amt64, W)
		a := l.hwArgIW(x.Args[0].Value, W)
		amtW := amt64
		if W != 64 {
			t := l.b.FreshReg()
			l.b.Emit("%s = trunc i64 %s to i%d", t, amt64, W)
			amtW = t
		}
		fn := "fshl"
		if op == "rotate_right" {
			fn = "fshr"
		}
		intr := fmt.Sprintf("llvm.%s.i%d", fn, W)
		l.ensureLLVMDecl("@"+intr, fmt.Sprintf("%s @%s(%s, %s, %s)", iW, intr, iW, iW, iW))
		r := l.b.FreshReg()
		// funnel shift of (a, a, amt) is a rotate.
		l.b.Emit("%s = call %s @%s(%s %s, %s %s, %s %s)", r, iW, intr, iW, a, iW, a, iW, amtW)
		return l.hwResultFromIW(r, W, signed), true

	case "bit":
		// (a >> n) & 1 -> Boolean (i1). R-17-HW-10. n is taken mod the width (R-17-HW-5).
		n64 := coerce(l.b, l.lowerExprV(x.Args[1].Value), "i64")
		n64 = l.maskShiftCount(n64, W)
		a := l.hwArgIW(x.Args[0].Value, W)
		nW := n64
		if W != 64 {
			t := l.b.FreshReg()
			l.b.Emit("%s = trunc i64 %s to i%d", t, n64, W)
			nW = t
		}
		sh := l.b.FreshReg()
		l.b.Emit("%s = lshr %s %s, %s", sh, iW, a, nW)
		masked := l.b.FreshReg()
		l.b.Emit("%s = and %s %s, 1", masked, iW, sh)
		r := l.b.FreshReg()
		l.b.Emit("%s = trunc %s %s to i1", r, iW, masked)
		return value{reg: r, ty: "i1"}, true

	case "set_bit", "clear_bit", "toggle_bit":
		n64 := coerce(l.b, l.lowerExprV(x.Args[1].Value), "i64")
		n64 = l.maskShiftCount(n64, W)
		a := l.hwArgIW(x.Args[0].Value, W)
		nW := n64
		if W != 64 {
			t := l.b.FreshReg()
			l.b.Emit("%s = trunc i64 %s to i%d", t, n64, W)
			nW = t
		}
		mask := l.b.FreshReg()
		l.b.Emit("%s = shl %s 1, %s", mask, iW, nW)
		// Allocate each result register at the point of emission so the
		// unnamed-temporary numbering stays monotonic (clear_bit emits an
		// intermediate complement before its `and`).
		var r string
		switch op {
		case "set_bit":
			r = l.b.FreshReg()
			l.b.Emit("%s = or %s %s, %s", r, iW, a, mask)
		case "toggle_bit":
			r = l.b.FreshReg()
			l.b.Emit("%s = xor %s %s, %s", r, iW, a, mask)
		case "clear_bit":
			nmask := l.b.FreshReg()
			l.b.Emit("%s = xor %s %s, -1", nmask, iW, mask)
			r = l.b.FreshReg()
			l.b.Emit("%s = and %s %s, %s", r, iW, a, nmask)
		}
		return l.hwResultFromIW(r, W, signed), true

	case "count_ones", "count_zeros", "count_leading_zeros", "count_trailing_zeros":
		a := l.hwArgIW(x.Args[0].Value, W)
		var intr string
		var args string
		switch op {
		case "count_ones", "count_zeros":
			intr = fmt.Sprintf("llvm.ctpop.i%d", W)
			l.ensureLLVMDecl("@"+intr, fmt.Sprintf("%s @%s(%s)", iW, intr, iW))
			args = fmt.Sprintf("%s %s", iW, a)
		case "count_leading_zeros":
			intr = fmt.Sprintf("llvm.ctlz.i%d", W)
			l.ensureLLVMDecl("@"+intr, fmt.Sprintf("%s @%s(%s, i1)", iW, intr, iW))
			args = fmt.Sprintf("%s %s, i1 false", iW, a)
		case "count_trailing_zeros":
			intr = fmt.Sprintf("llvm.cttz.i%d", W)
			l.ensureLLVMDecl("@"+intr, fmt.Sprintf("%s @%s(%s, i1)", iW, intr, iW))
			args = fmt.Sprintf("%s %s, i1 false", iW, a)
		}
		cnt := l.b.FreshReg()
		l.b.Emit("%s = call %s @%s(%s)", cnt, iW, intr, args)
		// Extend the iW count to the i64 stream value.
		cnt64 := cnt
		if W != 64 {
			t := l.b.FreshReg()
			l.b.Emit("%s = zext i%d %s to i64", t, W, cnt)
			cnt64 = t
		}
		if op == "count_zeros" {
			// width - popcount.
			r := l.b.FreshReg()
			l.b.Emit("%s = sub i64 %d, %s", r, W, cnt64)
			return value{reg: r, ty: "i64"}, true
		}
		return value{reg: cnt64, ty: "i64"}, true
	}
	return value{}, false
}

const ioReadBytesCall = "ptr @brava_rt_read_bytes(i64 %s)"

// ioRuntime maps the §17 Io console functions (standard_source/Io/io.brava,
// each `is external`) to their runtime helpers. Output takes one String
// and returns nothing. The simple input helpers take no argument. `read_char`
// (R-17-IO-4: an @CodePoint, NONE at end of input) is lowered by
// lowerReadChar (finding #1145).
var ioRuntime = map[string]struct{ sig, ret string }{
	"print":            {"void @brava_rt_print(ptr %s)", "void"},
	"print_line":       {"void @brava_rt_print_line(ptr %s)", "void"},
	"print_error":      {"void @brava_rt_print_error(ptr %s)", "void"},
	"print_error_line": {"void @brava_rt_print_error_line(ptr %s)", "void"},
	"read_line":        {"ptr @brava_rt_read_line()", "ptr"},
	"has_input":        {"i1 @brava_rt_has_input()", "i1"}, // R-17-IO-5 (finding #1126)
}

// lowerIoCall lowers a call to an Io console function to its runtime
// helper (the gateway the package is backed by). Returns (zero, false)
// when the call is not an Io call so the generic dispatch runs.
func (l *lowerer) lowerIoCall(x *parse.CallExpr) (value, bool) {
	name, ok := check.IoCallee(x, l.cr)
	if !ok {
		return value{}, false
	}
	if name == "read_char" && len(x.Args) == 0 {
		return l.lowerReadChar(x), true
	}
	if name == "read_bytes" && len(x.Args) == 1 {
		arg := x.Args[0].Value
		limit := l.widenIntTypedI64(l.lowerExprV(arg), l.exprTypeInfo(arg))
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, ioReadBytesCall, limit)
		return value{reg: r, ty: "ptr"}, true
	}
	rt, ok := ioRuntime[name]
	if !ok {
		// Every Io function is an external the runtime backs: one with
		// no helper is rejected here, not called as an unlinked
		// brava_Io_<name> symbol (read_char, finding #1145).
		l.errorf("lowerCall: Io.%s has no runtime implementation", name)
		return vZero, true
	}
	if strings.Contains(rt.sig, "%s") {
		if len(x.Args) != 1 {
			return value{}, false
		}
		s := coerce(l.b, l.lowerExprV(x.Args[0].Value), "ptr")
		if rt.ret == "void" {
			l.emitRTCall(rt.sig, s)
			return value{reg: "void", ty: "void"}, true
		}
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, rt.sig, s)
		return value{reg: r, ty: rt.ret}, true
	}
	if rt.ret == "void" {
		l.emitRTCall(rt.sig)
		return value{reg: "void", ty: "void"}, true
	}
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, rt.sig)
	return value{reg: r, ty: rt.ret}, true
}

// lowerReadChar lowers `Io.read_char()` (R-17-IO-4, finding #1145):
// brava_rt_read_char returns the next code point of standard input, UTF-8
// decoded (an invalid sequence as U+FFFD), or -1 at end of input, which
// is NONE of the @CodePoint result.
func (l *lowerer) lowerReadChar(x *parse.CallExpr) value {
	raw := l.b.FreshReg()
	l.emitRTCallAssign(raw, "i64 @brava_rt_read_char()")
	ty := "{i1, i64}"
	if ti := l.cr.TypeOf[x]; ti != nil && ti.Kind == check.TkRef {
		ty = ir.LLVMType(ti)
	}
	if !strings.HasPrefix(ty, "{i1, ") {
		panic(fmt.Sprintf("lower: Io.read_char result %q is not an inline option", ty))
	}
	payloadTy := ty[len("{i1, ") : len(ty)-1]
	present := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i64 %s, 0", present, raw)
	payload := coerce(l.b, value{reg: raw, ty: "i64"}, payloadTy)
	b0 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s zeroinitializer, i1 %s, 0", b0, ty, present)
	b1 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s %s, %s %s, 1", b1, ty, b0, payloadTy, payload)
	return value{reg: b1, ty: ty}
}

// lowerToStringCall lowers bare `to_string(x)` calls by dispatching
// on the argument's LLVM type, reusing the same conversion runtime
// the f-string interpolation path uses (`toStringCall`).
// lowerStringFromCodePoint recognises calls to the universe
// `String.from_code_point(N)` form (per spec §1, R-01-CHAR_STR-3
// / R-01-CHAR_STR-4) and lowers them to a runtime helper that
// makes the one-code-point String of the codepoint, panicking
// `RangeOverflow` when N > 0x10FFFF.
//
// Finding #54 closure (brief 68 round 10): prior to this dispatch
// the call site folded to a constant null pointer because no
// lowering existed.
func (l *lowerer) lowerStringFromCodePoint(x *parse.CallExpr) (value, bool) {
	if !isStringFromCodePoint(x) {
		return value{}, false
	}
	return l.stringFromCodePointV(l.lowerExprV(x.Args[0].Value)), true
}

// isStringFromCodePoint reports `String.from_code_point(cp)`. Shared by both
// paths.
func isStringFromCodePoint(x *parse.CallExpr) bool {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok || len(x.Args) != 1 {
		return false
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	return ok && obj.Name.Name == "String" && mem.Member.Name == "from_code_point"
}

// stringFromCodePointV is the one-code-point String of cp.
func (l *lowerer) stringFromCodePointV(cp value) value {
	cpReg := coerce(l.b, cp, "i64")
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_code_point_text(i64 %s)", cpReg)
	return value{reg: r, ty: "ptr"}
}

func (l *lowerer) lowerToStringCall(x *parse.CallExpr) (value, bool) {
	if mem, ok := x.Func.(*parse.MemberExpr); ok && mem.Member.Name == "to_string" && len(x.Args) == 1 {
		// `Format.to_string(x)`: the package-qualified spelling of the
		// compiler-provided formatter (§17.5) is the same call (FX14).
		if obj, ok := mem.Object.(*parse.IdentExpr); ok {
			if ps := l.cr.Refs[obj]; ps != nil && ps.Kind == check.SymPackage && obj.Name.Name == "Format" {
				arg := x.Args[0].Value
				v := l.lowerExprV(arg)
				return l.formatValue(arg, l.exprTypeInfo(arg), v), true
			}
		}
		return value{}, false
	}
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "to_string" || len(x.Args) != 1 {
		return value{}, false
	}
	if l.toStringOverrides(x) {
		return value{}, false
	}
	// `to_string(x)` is what an f-string inserts for `{x}` (R-03-FSTR-2),
	// so it shares formatValue: a checked `@T` read after its `?` guard
	// is the inline `{i1, T}` optional and formats as its payload, and
	// the other per-type arms (delta, enum, boxed slots) match too.
	arg := x.Args[0].Value
	v := l.lowerExprV(arg)
	return l.formatValue(arg, l.exprTypeInfo(arg), v), true
}

// lowerImageCall lowers bare `image(x)` calls — the universe-level
// formatter (finding #47 M10). Delegates to `toStringCall` for
// numeric, Boolean, and String inputs; for enum-typed arguments
// emits an inline switch on the ordinal that returns the variant
// name (e.g., `image(Monday)` → `"Monday"`). For everything else,
// falls back to toStringCall (numeric image of an ordinal slot).
//
// §17.6 spec: image(v) returns the display name (variant name for
// enums; decimal representation for integer ranges; canonical
// stringification for other types).
// lowerSayCall lowers the compiler-debugging builtin `say(x)`: evaluate x
// once, write its f-string image and a newline to stderr, and yield x
// unchanged. A user function named `say` (Decl != nil) is called instead.
func (l *lowerer) lowerSayCall(x *parse.CallExpr) (value, bool) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "say" || len(x.Args) != 1 {
		return value{}, false
	}
	if sym := l.cr.Refs[id]; sym == nil || sym.Decl != nil {
		return value{}, false
	}
	arg := x.Args[0].Value
	ti := l.exprTypeInfo(arg)
	v := l.lowerExprV(arg)
	s := l.formatValue(arg, ti, v)
	l.emitRTCall("void @brava_rt_print_error_line(ptr %s)", s.reg)
	return v, true
}

func (l *lowerer) lowerImageCall(x *parse.CallExpr) (value, bool) {
	arg := l.imageArg(x)
	if arg == nil {
		return value{}, false
	}
	ti := l.cr.TypeOf[arg]
	v := l.lowerExprV(arg)
	return l.imageV(v, ti, arg), true
}

// imageArg is the operand of `image(x)`, `Discrete.image(x)` or the
// method form `x.image()` of a scalar, else nil.
func (l *lowerer) imageArg(x *parse.CallExpr) parse.Expr {
	// Finding #315: both spellings lower identically — the qualified
	// `Discrete.image(x)` used to E_LOWER while bare `image(x)` worked.
	// Finding #858: the method form `x.image()` is `image(x)` (UFCS).
	var arg parse.Expr
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		if f.Name.Name == "image" && len(x.Args) == 1 {
			arg = x.Args[0].Value
		}
	case *parse.MemberExpr:
		if f.Member.Name != "image" {
			break
		}
		obj, isID := f.Object.(*parse.IdentExpr)
		if isID && obj.Name.Name == "Discrete" {
			if len(x.Args) == 1 {
				arg = x.Args[0].Value
			}
		} else if ot := l.cr.TypeOf[f.Object]; len(x.Args) == 0 && ot != nil {
			switch ot.Kind {
			case check.TkBoolean, check.TkIntegral, check.TkCountable, check.TkReal,
				check.TkChar, check.TkByte, check.TkRange, check.TkEnum, check.TkDecimal:
				arg = f.Object // a user type's own `image` method keeps its call
			}
		}
	}
	// Don't gate on Refs[id].Decl: the resolver routes bare
	// `image(x)` calls to the body-less `Discrete.image` decl when
	// `use Discrete` is in scope, but the body-less decl has no
	// lowering. Always intercept the bare `image(x)` form and emit
	// the dispatch ourselves; if the operator later wants a
	// user-defined override, the dispatch helper here can grow a
	// non-nil-body check.
	return arg
}

// imageV is the image of v, a value of type ti (arg its expression, for
// an enumeration's variant names), shared by both paths.
func (l *lowerer) imageV(v value, ti *check.TypeInfo, arg parse.Expr) value {
	if ti != nil && ti.Kind == check.TkEnum {
		// Resolve the enum's TypeDecl and pull the variant name list.
		variants := l.enumVariantNames(arg)
		if len(variants) > 0 {
			return l.emitEnumImageSwitch(v, variants)
		}
	}
	// Every other discrete value is written as its f-string form is
	// (R-17-DISC-1, R-17-FORMAT-4): a CodePoint as its glyph, a word or
	// 128-bit range by its own signedness (FX14: a CodePoint printed its
	// number).
	return l.formatValue(arg, ti, v)
}

// enumVariantNames returns the variant name list for an enum-typed
// argument expression. Walks Refs to find the TypeDecl, then unpacks
// the EnumType body. Returns nil if the type isn't an enum or the
// AST shape isn't recognised — in that case the caller falls back to
// the numeric stringification.
func (l *lowerer) enumVariantNames(arg parse.Expr) []string {
	ti := l.cr.TypeOf[arg]
	if ti == nil || ti.Kind != check.TkEnum {
		return nil
	}
	// #197(a): the variant names are carried on the enum TypeInfo, so
	// image() resolves them even for a CROSS-PACKAGE enum whose declaring
	// TypeDecl is not in this consumer's cr (DeclForType would return nil,
	// and the call would fall back to the numeric ordinal). Local enums
	// also populate EnumNames, so this is the primary path.
	if len(ti.EnumNames) > 0 {
		return enumDisplayNames(ti, ti.EnumNames) // glyphs print as glyphs (#431)
	}
	decl := l.cr.DeclForType(ti)
	if decl == nil {
		return nil
	}
	td, ok := decl.(*parse.TypeDecl)
	if !ok {
		return nil
	}
	et, ok := td.Body.(*parse.EnumType)
	if !ok {
		return nil
	}
	out := make([]string, 0, len(et.Variants))
	for _, v := range et.Variants {
		out = append(out, v.Name)
	}
	return out
}

// emitEnumImageSwitch emits an inline switch that maps `v` (an i8
// ordinal) to the variant name at that ordinal. Out-of-range
// ordinals fall through to a "?" placeholder String (defensive; the
// type system should prevent the case in practice).
func (l *lowerer) emitEnumImageSwitch(v value, variants []string) value {
	ord := coerce(l.b, v, "i64")
	endL := l.b.FreshLabel("image_end")
	defaultL := l.b.FreshLabel("image_default")
	// Each case's name, a String literal (immortal), merged by a phi: the
	// result is a fresh reference by its definition (W3's phi rule, P8)
	var incoming []string
	caseLabels := make([]string, len(variants))
	for i := range variants {
		caseLabels[i] = l.b.FreshLabel(fmt.Sprintf("image_case%d", i))
	}
	// Emit the switch.
	var cases []string
	for i, lbl := range caseLabels {
		cases = append(cases, fmt.Sprintf("i64 %d, label %%%s", i, lbl))
	}
	l.b.Emit("switch i64 %s, label %%%s [%s]", ord, defaultL, strings.Join(cases, " "))
	// Per-case body: build the variant-name String and store, branch to end.
	for i, name := range variants {
		l.b.StartBlock(caseLabels[i])
		r := l.staticString(name).reg
		incoming = append(incoming, fmt.Sprintf("[ %s, %%%s ]", r, l.b.Block.Label))
		l.b.Emit("br label %%%s", endL)
	}
	// Default fallback — "?" placeholder.
	l.b.StartBlock(defaultL)
	d := l.staticString("?").reg
	incoming = append(incoming, fmt.Sprintf("[ %s, %%%s ]", d, l.b.Block.Label))
	l.b.Emit("br label %%%s", endL)
	// Merge.
	l.b.StartBlock(endL)
	result := l.b.FreshReg()
	l.b.Emit("%s = phi ptr %s", result, strings.Join(incoming, ", "))
	return value{reg: result, ty: "ptr"}
}

// lowerOrdinalCall lowers bare `ordinal(v)` and qualified
// `Discrete.ordinal(v)` to an inline 1-based-ordinal computation.
// Finding #107 — both call forms previously routed to the body-less
// `Discrete.ordinal` decl and returned 0 at runtime.
//
// §17.6 spec: ordinal(v) returns the 1-based position of v among the
// values of its discrete type. For enum types (storage i8 starting at
// 0), the formula is `(zext i8 v to i64) + 1`. For range types
// (storage int with bounds [Low, High]), the formula is
// `v - (Low - 1)` = `v - Low + 1`.
//
// Mirror of lowerImageCall: bare-form interception (the resolver
// routes a bare `ordinal(x)` call to the body-less stdlib decl when
// `use Discrete` is in scope) plus an explicit qualified form for
// `Discrete.ordinal(x)`.
func (l *lowerer) lowerOrdinalCall(x *parse.CallExpr) (value, bool) {
	if isCodeCallee(x.Func) && len(x.Args) == 1 {
		// `Discrete.code(c)` (R-02-CODE-3): a CodePoint's run-time
		// value is its scalar, so the code is the value itself.
		ti := l.cr.TypeOf[x.Args[0].Value]
		if ti == nil || ti.Kind == check.TkBad {
			ti = l.exprTypeInfo(x.Args[0].Value)
		}
		if ti != nil && ti.Kind == check.TkChar {
			v := l.lowerExprV(x.Args[0].Value)
			return value{reg: coerce(l.b, v, "i64"), ty: "i64"}, true
		}
		if ti != nil && ti.Kind == check.TkEnum && len(ti.EnumCodes) > 0 {
			return l.lowerEnumCode(x.Args[0].Value, ti.EnumCodes), true
		}
	}
	if !isOrdinalCallee(x.Func) || len(x.Args) != 1 {
		return value{}, false
	}
	arg := x.Args[0].Value
	ti := l.cr.TypeOf[arg]
	if ti == nil || ti.Kind == check.TkBad {
		ti = l.exprTypeInfo(arg) // a loop variable carries its type on the symbol
	}
	v := l.lowerExprV(arg)
	if r, ok := l.ordinalV(v, ti); ok {
		return r, true
	}
	// Fall through: an unsupported operand type lowers to 0 (the
	// pre-fix behaviour), keeping the call shape valid while making
	// the gap visible. The resolver will have already rejected
	// non-discrete operands per the spec signature.
	zero := l.b.FreshReg()
	l.b.Emit("%s = add i64 0, 0", zero)
	return value{reg: zero, ty: "i64"}, true
}

// ordinalV is `Discrete.ordinal(v)` on v's value of type ti, shared by
// both paths; false for a type it does not compute.
func (l *lowerer) ordinalV(v value, ti *check.TypeInfo) (value, bool) {
	v64 := coerce(l.b, v, "i64")
	// A subset's ordinal is its member position, the holes skipped
	// (R-02-EXCEPT-2): the inverse of Discrete.val(T, n) on it.
	if ti != nil && (ti.EnumSubset || ti.CharSubset) {
		if runs, ok := memberRuns(ti); ok && len(runs) > 0 {
			if ti.Kind == check.TkEnum && v.ty != "i64" {
				// i8 storage is unsigned-extended (ordinals 0..255)
				z := l.b.FreshReg()
				l.b.Emit("%s = zext %s %s to i64", z, v.ty, v.reg)
				v64 = z
			}
			p := l.emitMemberIndex(v64, runs)
			r := l.b.FreshReg()
			l.b.Emit("%s = add i64 %s, 1", r, p)
			return value{reg: r, ty: "i64"}, true
		}
	}
	switch {
	case ti != nil && ti.Kind == check.TkEnum:
		// storage(i8) + 1.
		r := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, 1", r, v64)
		return value{reg: r, ty: "i64"}, true
	case ti != nil && ti.Kind == check.TkRange:
		// The ordinal can be wider than the signed range it indexes.
		if ordinalNeedsWide(ti) {
			wide := l.liftI128(value{reg: v64, ty: "i64"}, false)
			p, r := l.b.FreshReg(), l.b.FreshReg()
			l.b.Emit("%s = sub i128 %s, %d", p, wide, ti.Low)
			l.b.Emit("%s = add i128 %s, 1", r, p)
			return value{reg: r, ty: "i128"}, true
		}
		p := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, %d", p, v64, ti.Low)
		r := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, 1", r, p)
		return value{reg: r, ty: "i64"}, true
	case ti != nil && ti.Kind == check.TkChar:
		// CodePoint (R-02-CODE-3): 1-based position, the 2048
		// surrogates skipped — code + 1 below U+D800, code - 2047 above.
		lo := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, 1", lo, v64)
		hi := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, 2047", hi, v64)
		below := l.b.FreshReg()
		l.b.Emit("%s = icmp slt i64 %s, 55296", below, v64)
		r := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", r, below, lo, hi)
		return value{reg: r, ty: "i64"}, true
	}
	return value{}, false
}

func ordinalNeedsWide(ti *check.TypeInfo) bool {
	// Unsigned subtraction represents the exact difference of ordered
	// signed endpoints, even when they straddle zero.
	return ti != nil && ti.Kind == check.TkRange && !ti.BoundsUnresolved() &&
		uint64(ti.High)-uint64(ti.Low) >= 1<<63-1
}

// lowerEnumCode lowers `Discrete.code(v)` for a member of a user `code`
// enumeration (or a subset of one): v is stored as its 0-based ordinal
// and codes[i] is the number of the member at ordinal i (R-02-CODE-3).
// A contiguous run is code = ordinal + codes[0]; anything else reads a
// constant table. Before, the call fell through to the body-less stdlib
// declaration and failed with `unknown function "Discrete_code"`.
func (l *lowerer) lowerEnumCode(arg parse.Expr, codes []int64) value {
	return l.enumCodeV(l.lowerExprV(arg), codes)
}

// enumCodeV is lowerEnumCode's value core on the member's value v (both
// paths).
func (l *lowerer) enumCodeV(v value, codes []int64) value {
	ord := v.reg
	if v.ty != "i64" {
		// Ordinals are non-negative: zero-extend the narrow storage.
		ord = l.b.FreshReg()
		l.b.Emit("%s = zext %s %s to i64", ord, v.ty, v.reg)
	}
	contiguous := true
	for i, c := range codes {
		if c != codes[0]+int64(i) {
			contiguous = false
			break
		}
	}
	if contiguous {
		r := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, %d", r, ord, codes[0])
		return value{reg: r, ty: "i64"}
	}
	elems := make([]string, len(codes))
	for i, c := range codes {
		elems[i] = fmt.Sprintf("i64 %d", c)
	}
	list := strings.Join(elems, ", ")
	// One table per distinct code list per module, deduped through the
	// once-per-module set ensureRyuTable uses.
	h := fnv.New64a()
	h.Write([]byte(list))
	tbl := fmt.Sprintf("@brava_enum_codes_%x", h.Sum64())
	if !l.declaredExterns[tbl] {
		l.declaredExterns[tbl] = true
		l.b.Mod.AddGlobal(fmt.Sprintf("%s = internal constant [%d x i64] [%s]",
			tbl, len(codes), list))
	}
	p := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" [%d x i64], ptr %s, i64 0, i64 %s", p, len(codes), tbl, ord)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "i64", Addr: p})
	return value{reg: r, ty: "i64"}
}

// isCodeCallee reports whether f spells `Discrete.code`.
func isCodeCallee(f parse.Expr) bool {
	mem, ok := f.(*parse.MemberExpr)
	if !ok {
		return false
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	return ok && obj.Name.Name == "Discrete" && mem.Member.Name == "code"
}

// isOrdinalCallee reports whether f is a callable spelling `ordinal`
// or `Discrete.ordinal`. Both forms share the same lowering — finding
// #107 closes the runtime-call gap for the body-less stdlib decl.
func isOrdinalCallee(f parse.Expr) bool {
	if id, ok := f.(*parse.IdentExpr); ok {
		return id.Name.Name == "ordinal"
	}
	if mem, ok := f.(*parse.MemberExpr); ok {
		obj, ok := mem.Object.(*parse.IdentExpr)
		return ok && obj.Name.Name == "Discrete" && mem.Member.Name == "ordinal"
	}
	return false
}

// lowerSuccPredCall lowers the qualified `Discrete.succ(v)` /
// `Discrete.pred(v)` navigation ops to inline ordinal stepping.
// §17.6: succ returns the next value and panics if v == T'last; pred
// returns the previous value and panics if v == T'first — a boundary
// step is a RangeOverflow. Finding #289 cluster A4: both were
// body-less stdlib decls that folded to the unknown-function
// placeholder (returning 0 regardless of v).
//
// Only the *qualified* form is handled. The bare `succ(v)`/`pred(v)`
// spelling is deliberately left alone: those are ordinary names a user
// program may define (e.g. R-15-REG-13 declares its own `succ(n: Idx)`),
// and a bare-name arm here would hijack the user function.
//
// Storage convention (mirrors lowerOrdinalCall): an enum value is its
// 0-based i8 ordinal (succ panics at len-1, pred at 0); a range value
// is the raw integer (succ panics at High, pred at Low).
func (l *lowerer) lowerSuccPredCall(x *parse.CallExpr) (value, bool) {
	arg, ti, isSucc, ok := l.succPredOperand(x)
	if !ok {
		return value{}, false
	}
	v := l.lowerExprV(arg)
	return l.succPredV(v, ti, isSucc), true
}

// succPredOperand recognises `Discrete.succ(v)` / `pred(v)` (a bare name
// bound to a function with a body is the program's own and declines) and
// returns its operand, the type that bounds the step, and the direction.
func (l *lowerer) succPredOperand(x *parse.CallExpr) (parse.Expr, *check.TypeInfo, bool, bool) {
	if len(x.Args) != 1 {
		return nil, nil, false, false
	}
	// Finding #315: accept BOTH spellings. The #292 hijack concern (a
	// user-defined `succ`, e.g. R-15-REG-13) is answered by the
	// checker's resolution: a bare name bound to a FunctionDecl WITH a
	// body is the user's function and declines here; the body-less
	// stdlib Discrete decl (or an unbound name) lowers as the intrinsic.
	opName := ""
	switch f := x.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Discrete" {
			return nil, nil, false, false
		}
		opName = f.Member.Name
	case *parse.IdentExpr:
		opName = f.Name.Name
		if opName == "succ" || opName == "pred" {
			if sym := l.cr.Refs[f]; sym != nil {
				if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd != nil && fd.Body != nil {
					return nil, nil, false, false
				}
			}
		}
	default:
		return nil, nil, false, false
	}
	isSucc := opName == "succ"
	isPred := opName == "pred"
	if !isSucc && !isPred {
		return nil, nil, false, false
	}
	arg := x.Args[0].Value
	ti := l.cr.TypeOf[arg]
	// TypeOf is patchy for bare idents (the same gap argCollectionFamily
	// works around): fall back to the bound symbol's declared type.
	stepKind := func(t *check.TypeInfo) bool {
		return t != nil && (t.Kind == check.TkEnum || t.Kind == check.TkRange || t.Kind == check.TkChar)
	}
	if !stepKind(ti) || (ti.Kind == check.TkEnum && !ti.EnumSubset) || (ti.Kind == check.TkChar && !ti.CharSubset) {
		// A subset's own type, not its parent's, bounds the step: prefer
		// the declared type of a named value (the expression's type may be
		// the parent, or patchy for bare idents).
		if id, ok := arg.(*parse.IdentExpr); ok {
			if sym, ok := l.cr.Refs[id]; ok && sym != nil && stepKind(sym.Type) {
				ti = sym.Type
			}
		}
	}
	if !stepKind(ti) || !l.succPredTypeOK(ti) {
		return nil, nil, false, false
	}
	return arg, ti, isSucc, true
}

// succPredTypeOK: Discrete.succ / pred on a value of ti is one
// succPredV computes (a subset by its member runs, an enumeration, a
// range).
func (l *lowerer) succPredTypeOK(ti *check.TypeInfo) bool {
	if runs, ok := memberRuns(ti); ok && len(runs) > 0 {
		return true
	}
	switch ti.Kind {
	case check.TkEnum:
		return len(ti.EnumNames) > 0
	case check.TkRange:
		return true
	}
	return false
}

// succPredV is `Discrete.succ(v)` / `pred(v)` on v's value of type ti
// (succPredTypeOK holds), shared by both paths: the next or previous
// value, panicking past the type's bound.
func (l *lowerer) succPredV(v value, ti *check.TypeInfo, isSucc bool) value {
	isPred := !isSucc
	v64 := coerce(l.b, v, "i64")
	// R-02-CYCLIC-1, R-17-DISC-2: on a type that wraps, the first value
	// follows the last and the last precedes the first; no panic site.
	if check.WrapsAtEnds(ti) {
		if low, n, ok := cyclicBase(ti); ok {
			edge, wrapTo, step := low+n-1, low, int64(1)
			if isPred {
				edge, wrapTo, step = low, low+n-1, -1
			}
			atEdge, stepped, r := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
			l.b.Emit("%s = icmp eq i64 %s, %d", atEdge, v64, edge)
			l.b.Emit("%s = add i64 %s, %d", stepped, v64, step)
			l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", r, atEdge, wrapTo, stepped)
			if ti.Kind == check.TkEnum {
				return l.memberValue(r, ti)
			}
			return value{reg: r, ty: "i64"}
		}
	}
	// Finding #515 (R-02-EXCEPT-2): a subset steps within its own members
	// — its window, holes skipped — and CodePoint over the surrogates.
	if runs, ok := memberRuns(ti); ok && len(runs) > 0 {
		op := "succ"
		if isPred {
			op = "pred"
		}
		return l.memberValue(l.emitMemberStep(v64, runs, isSucc, op), ti)
	}

	var boundary int64
	switch ti.Kind {
	case check.TkEnum:
		n := int64(len(ti.EnumNames))

		if isSucc {
			boundary = n - 1
		} else {
			boundary = 0
		}
	case check.TkRange:
		if isSucc {
			boundary = ti.High
		} else {
			boundary = ti.Low
		}
	}
	op := "succ"
	if isPred {
		op = "pred"
	}
	atBound := l.b.FreshReg()
	failL := l.b.FreshLabel("disc_step_oob")
	okL := l.b.FreshLabel("disc_step_ok")
	l.b.Emit("%s = icmp eq i64 %s, %d", atBound, v64, boundary)
	l.checkBranch(facts.CheckRange, atBound, false, okL, failL, panicWith("RangeOverflow: Discrete."+op+" stepped past the type bound"))
	l.b.StartBlock(okL)
	r := l.b.FreshReg()
	if isSucc {
		l.b.Emit("%s = add i64 %s, 1", r, v64)
	} else {
		l.b.Emit("%s = sub i64 %s, 1", r, v64)
	}
	if ti.Kind == check.TkEnum {
		ety := ir.LLVMType(ti)
		t8 := l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to %s", t8, r, ety)
		return value{reg: t8, ty: ety}
	}
	return value{reg: r, ty: "i64"}
}

// lowerParseCall lowers qualified `Discrete.parse(T, s)` and
// `Discrete.try_parse(T, s)` (§17.6). `T` is a type witness, `s` a
// String. Like succ/pred/val/image these are body-less stdlib decls
// that need the concrete type at compile time, so they are lowered
// inline rather than as a generic stdlib body (finding #289 cluster
// A4; previously folded to the unknown-call placeholder). Only the
// qualified `Discrete.` form is intercepted — a bare `parse`/`try_parse`
// is left for any user function of that name.
//
// Enum T only: `s` is compared against each variant name; a match
// yields that 0-based i8 ordinal. `parse` panics ConversionOverflow on
// a miss; `try_parse` returns `Result(T, String)` — `Ok(ordinal)` on a
// match, `Err(String)` on a miss — built directly on the shared
// Result_Ok_var / Result_Err_var layouts (registerBuiltinResultLayout).
// A non-enum (integer-range) witness falls through (no fixture exercises
// it; it would need a string→int parse + range check).
func (l *lowerer) lowerParseCall(x *parse.CallExpr) (value, bool) {
	if len(x.Args) != 2 {
		return value{}, false
	}
	// Finding #315: accept BOTH spellings, with the same user-override
	// gate as lowerSuccPredCall — a bare `parse` bound to a bodied
	// FunctionDecl is the user's function.
	opName := ""
	switch f := x.Func.(type) {
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Discrete" {
			return value{}, false
		}
		opName = f.Member.Name
	case *parse.IdentExpr:
		opName = f.Name.Name
		if opName == "parse" || opName == "try_parse" {
			if sym := l.cr.Refs[f]; sym != nil {
				if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd != nil && fd.Body != nil {
					return value{}, false
				}
			}
		}
	default:
		return value{}, false
	}
	isTry := false
	switch opName {
	case "parse":
	case "try_parse":
		isTry = true
	default:
		return value{}, false
	}
	if !l.parseWitnessOK(x.Args[0].Value) {
		return value{}, false
	}
	return l.parseV(x.Args[0].Value, l.lowerExprV(x.Args[1].Value), isTry, l.cr.TypeOf[x]), true
}

// parseWitnessOK: Discrete.parse's type argument is one parseV computes
// (an integer range, an enumeration with its names).
func (l *lowerer) parseWitnessOK(witness parse.Expr) bool {
	return l.witnessIntegerRange(witness) != nil || len(l.witnessEnumNames(witness)) > 0
}

// parseV is `Discrete.parse(T, s)` / `try_parse(T, s)` on s's value
// (parseWitnessOK holds for the type argument witness), shared by both
// paths.
// res is the call's type: try_parse's Result(T, String) instance.
func (l *lowerer) parseV(witness parse.Expr, s value, isTry bool, res *check.TypeInfo) value {
	if rt := l.witnessIntegerRange(witness); rt != nil {
		return l.parseIntegerRangeV(coerce(l.b, s, "ptr"), rt, isTry, res)
	}
	names := l.witnessEnumNames(witness)
	sVal := coerce(l.b, s, "ptr")

	slotTy := ir.EnumStorage(len(names))
	if isTry {
		slotTy = "ptr"
	}
	slot := l.b.FreshReg()
	l.b.Emit("%s = alloca %s", slot, slotTy)
	endL := l.b.FreshLabel("parse_end")
	l.ensureExtern("@brava_rt_seq_eq")
	for i, name := range names {
		matchL := l.b.FreshLabel("parse_match")
		nextL := l.b.FreshLabel("parse_next")
		nameStr := l.staticString(name).reg
		cmp := l.b.FreshReg()
		l.b.Emit("%s = call i1 @brava_rt_seq_eq(ptr %s, ptr %s)", cmp, sVal, nameStr)
		if !isTry && i == len(names)-1 {
			// past the last name, a string that is not the image of a value
			// is an AssertError, as for an integer range (R-17-DISC-2,
			// finding #555)
			l.checkBranch(facts.CheckRequire, cmp, true, matchL, nextL,
				panicWith("AssertError: Discrete.parse: not the image of a value of the type"))
		} else {
			l.b.Emit("br i1 %s, label %%%s, label %%%s", cmp, matchL, nextL)
		}
		l.b.StartBlock(matchL)
		if isTry {
			okv := l.buildResult(res, 0, value{reg: fmt.Sprintf("%d", i), ty: "i64"})
			l.b.Emit("store ptr %s, ptr %s", okv.reg, slot)
		} else {
			l.b.Emit("store %s %d, ptr %s", slotTy, i, slot)
		}
		l.b.Emit("br label %%%s", endL)
		if isTry || i < len(names)-1 {
			l.b.StartBlock(nextL)
		}
	}
	// Fall-through past the last variant = no match.
	if isTry {
		errStr := l.staticString("unrecognised value").reg
		errv := l.buildResult(res, 1, value{reg: errStr, ty: "ptr"})
		l.b.Emit("store ptr %s, ptr %s", errv.reg, slot)
		l.b.Emit("br label %%%s", endL)
	}
	l.b.StartBlock(endL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: slotTy, Addr: slot})
	return value{reg: r, ty: slotTy}
}

// lowerDiscreteCountCall lowers the §17.6 type-witness cardinality —
// `count(T)` or `Discrete.count(T)` — to the i64 constant T'count.
// Finding #315: the qualified spelling E_LOWERed (`DiscreteCount`
// unknown), and the bare spelling fell through to the collection
// count, which lowered the type witness to a null seq pointer and
// crashed in seq_length. Only fires when the single argument resolves
// to a SymType with a finite discrete TypeInfo, so collection counts
// (value arguments) are untouched.
func (l *lowerer) lowerDiscreteCountCall(x *parse.CallExpr) (value, bool) {
	if len(x.Args) != 1 {
		return value{}, false
	}
	named := false
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		named = f.Name.Name == "count"
	case *parse.MemberExpr:
		if obj, ok := f.Object.(*parse.IdentExpr); ok {
			named = obj.Name.Name == "Discrete" && f.Member.Name == "count"
		}
	}
	if !named {
		return value{}, false
	}
	id, ok := x.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	sym, ok := l.cr.Refs[id]
	if !ok || sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return value{}, false
	}
	n := int64(0)
	runs, holed := memberRuns(sym.Type)
	switch {
	case holed: // finding #515: members only (R-02-EXCEPT-2)
		n = memberCount(runs)
	case sym.Type.Kind == check.TkEnum:
		n = int64(len(sym.Type.EnumNames))
	case sym.Type.Kind == check.TkRange:
		n = sym.Type.High - sym.Type.Low + 1
	case sym.Type.Kind == check.TkBoolean:
		n = 2
	case sym.Type.Kind == check.TkByte:
		n = 256
	default:
		return value{}, false
	}
	if n <= 0 {
		return value{}, false
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = add i64 0, %d", r, n)
	return value{reg: r, ty: "i64"}, true
}

// witnessEnumNames returns the variant-name list of an enum type
// witness expression (`Day` in `Discrete.parse(Day, …)`): the ident
// resolves to a SymType whose .Type is the enum TypeInfo. Returns nil
// for a non-enum or unresolved witness.
func (l *lowerer) witnessEnumNames(witness parse.Expr) []string {
	id, ok := witness.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym, ok := l.cr.Refs[id]
	if !ok || sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return nil
	}
	if sym.Type.Kind == check.TkEnum {
		return sym.Type.EnumNames
	}
	return nil
}

// witnessIntegerRange returns the TypeInfo of an integer range type
// witness (`type Small is 0..100`, a subtype with bounds), or nil.
func (l *lowerer) witnessIntegerRange(witness parse.Expr) *check.TypeInfo {
	id, ok := witness.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym, ok := l.cr.Refs[id]
	if !ok || sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return nil
	}
	if t := sym.Type; t.Kind == check.TkRange {
		return t
	}
	return nil
}

// parseIntegerRangeV is lowerParseIntegerRange on the String's value.
func (l *lowerer) parseIntegerRangeV(sVal string, t *check.TypeInfo, isTry bool, res *check.TypeInfo) value {
	l.ensureExtern("@brava_rt_string_parse_decimal")
	okSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i8", okSlot)
	n := l.b.FreshReg()
	l.emitRTCallAssign(n, "i64 @brava_rt_string_parse_decimal(ptr %s, i64 %d, i64 %d, ptr %s)", sVal, t.Low, t.High, okSlot)
	okByte := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: okByte, Ty: "i8", Addr: okSlot})
	okBit := l.b.FreshReg()
	l.b.Emit("%s = icmp ne i8 %s, 0", okBit, okByte)
	goodL := l.b.FreshLabel("parse_int_ok")
	badL := l.b.FreshLabel("parse_int_bad")
	endL := l.b.FreshLabel("parse_int_end")
	if !isTry {
		l.checkBranch(facts.CheckRequire, okBit, true, goodL, badL, panicWith("AssertError: Discrete.parse: not the image of a value of the type"))
		l.b.StartBlock(goodL)
		ty := ir.LLVMType(t)
		return value{reg: coerce(l.b, value{reg: n, ty: "i64"}, ty), ty: ty}
	}
	slot := l.b.FreshReg()
	l.b.Emit("%s = alloca ptr", slot)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", okBit, goodL, badL)
	l.b.StartBlock(goodL)
	okv := l.buildResult(res, 0, value{reg: n, ty: "i64"})
	l.b.Emit("store ptr %s, ptr %s", okv.reg, slot)
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(badL)
	errStr := l.staticString("not a decimal integer in the range of the type").reg
	errv := l.buildResult(res, 1, value{reg: errStr, ty: "ptr"})
	l.b.Emit("store ptr %s, ptr %s", errv.reg, slot)
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: slot})
	return value{reg: r, ty: "ptr"}
}

// buildResult constructs variant tag (0 `Ok`, 1 `Err`) of the Result
// instance rt from the layout of that instance (resultVariant): a tagged
// allocation with the discriminant at GEP 0 and the payload, converted to
// its type, at its storage. Used by lowerParseCall's try_parse arm and
// the Layout codec's results.
func (l *lowerer) buildResult(rt *check.TypeInfo, tag int, payload value) value {
	vl := l.resultVariantOf(rt, tag, "buildResult")
	o := l.allocVariant(vl)
	tagPtr := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 0", tagPtr, vl.typeName, o)
	l.b.Emit("store %s %d, ptr %s", vl.tagType(), vl.tag, tagPtr)
	fp := l.variantGEP(vl, o, 0)
	pv := coerce(l.b, payload, vl.fieldTypes[0])
	l.storePayload(vl, fp, 0, pv)
	return value{reg: o, ty: "ptr"}
}

// lowerValCall lowers bare `val(T, n)` and qualified
// `Discrete.val(T, n)` to an inline 1-based-ordinal-to-value
// conversion. Finding #107 — both forms previously routed to the
// body-less `Discrete.val` decl and returned 0 / first-variant
// regardless of n.
//
// §17.6 spec: `val(T, n)` returns the value at 1-based ordinal n.
// For enum T (storage i8), result = trunc i8 (n - 1).
// For range T = Low..High (storage int), result = Low + (n - 1).
// Out-of-range n (n < 1 or n > count(T)) panics IndexOutOfRange.
func (l *lowerer) lowerValCall(x *parse.CallExpr) (value, bool) {
	if !isValCallee(x.Func) || len(x.Args) != 2 {
		return value{}, false
	}
	// The first argument is the type token; the resolver binds it to a
	// SymType. Both enum and range types are admitted.
	typeIdent, ok := x.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	sym, ok := l.cr.Refs[typeIdent]
	if !ok || sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return value{}, false
	}
	ti := sym.Type
	if !l.valTypeOK(typeIdent, ti) {
		return value{}, false
	}
	// Evaluate n.
	n := l.lowerExprV(x.Args[1].Value)
	return l.valV(typeIdent, ti, n), true
}

// valTypeOK: Discrete.val's type argument is one valV computes (an
// enumeration, a range, a subset with its member runs).
func (l *lowerer) valTypeOK(typeIdent *parse.IdentExpr, ti *check.TypeInfo) bool {
	if runs, ok := memberRuns(ti); ok && len(runs) > 0 {
		return true
	}
	switch ti.Kind {
	case check.TkEnum:
		return len(l.enumVariantsFromType(typeIdent)) > 0
	case check.TkRange:
		// a range of 2^63 members or more counts them at 128 bits (valWide)
		return ti.High-ti.Low+1 > 0 || ordinalNeedsWide(ti)
	}
	return false
}

// valV is `Discrete.val(T, n)` on n's value (valTypeOK holds): the n-th
// value of T, 1-based, n checked against T's count. Shared by both paths.
func (l *lowerer) valV(typeIdent *parse.IdentExpr, ti *check.TypeInfo, n value) value {
	n64 := coerce(l.b, n, "i64")
	// §17.6: a subset (`Monday..Friday except Wednesday`, a glyph subset,
	// CodePoint) counts its own members, the holes skipped (finding #515's
	// member runs); n is not an ordinal of the parent enumeration.
	if runs, ok := memberRuns(ti); ok && len(runs) > 0 {
		oor := l.valOutOfRange(n64, memberCount(runs))
		failL := l.b.FreshLabel("val_oor")
		okL := l.b.FreshLabel("val_ok")
		l.checkBranch(facts.CheckIndex, oor, false, okL, failL, failIndex)
		l.b.StartBlock(okL)
		return l.memberValue(l.valMemberAt(n64, runs), ti)
	}
	if ordinalNeedsWide(ti) {
		oor, member := l.valWide(n, ti)
		failL := l.b.FreshLabel("val_oor")
		okL := l.b.FreshLabel("val_ok")
		l.checkBranch(facts.CheckIndex, oor, false, okL, failL, failIndex)
		l.b.StartBlock(okL)
		return value{reg: member, ty: "i64"}
	}
	// Range-check n against [1, count(T)]. count(T) is High-Low+1 for a
	// range or len(Variants) for an enum.
	var count int64
	switch ti.Kind {
	case check.TkEnum:
		variants := l.enumVariantsFromType(typeIdent)
		count = int64(len(variants))
		if count <= 0 {
			panic("valV: valTypeOK")
		}
	case check.TkRange:
		count = ti.High - ti.Low + 1
		if count <= 0 {
			panic("valV: valTypeOK")
		}
	default:
		panic("valV: valTypeOK")
	}
	tooLow := l.b.FreshReg()
	tooHigh := l.b.FreshReg()
	oor := l.b.FreshReg()
	failL := l.b.FreshLabel("val_oor")
	okL := l.b.FreshLabel("val_ok")
	l.b.Emit("%s = icmp slt i64 %s, 1", tooLow, n64)
	l.b.Emit("%s = icmp sgt i64 %s, %d", tooHigh, n64, count)
	l.b.Emit("%s = or i1 %s, %s", oor, tooLow, tooHigh)
	l.checkBranch(facts.CheckIndex, oor, false, okL, failL, failIndex)
	l.b.StartBlock(okL)
	switch ti.Kind {
	case check.TkEnum:
		// trunc (n - 1) to i8.
		sub := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, 1", sub, n64)
		ety := ir.LLVMType(ti)
		r := l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to %s", r, sub, ety)
		return value{reg: r, ty: ety}
	case check.TkRange:
		// Low + (n - 1) — i64; the consumer narrows on assignment as
		// usual via existing range-narrowing paths.
		sub := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, 1", sub, n64)
		r := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, %d", r, sub, ti.Low)
		return value{reg: r, ty: "i64"}
	}
	panic("valV: valTypeOK")
}

// lowerTryValCall lowers bare `try_val(T, n)` and qualified
// `Discrete.try_val(T, n)` to the inline-optional `@T` form. Finding
// #161 — try_val was unrouted and folded to 0, so the `@T` presence
// flag always read absent (the safe accessor never yielded a value).
//
// §17.6: try_val(T, n) returns the value at 1-based ordinal n, or NONE
// when n is out of range — the panic-free counterpart of val. The
// result is the scalar-ref shape `{i1, T}`: field 0 is the runtime
// in-range flag (1 <= n <= count(T)); field 1 is the value computed
// exactly as lowerValCall does (enum: i8 of n-1; range: Low + (n-1)),
// coerced to T's storage type. When the flag is false the payload is a
// dead value the `?`-guard never reads.
func (l *lowerer) lowerTryValCall(x *parse.CallExpr) (value, bool) {
	if !isTryValCallee(x.Func) || len(x.Args) != 2 {
		return value{}, false
	}
	typeIdent, ok := x.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	sym, ok := l.cr.Refs[typeIdent]
	if !ok || sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return value{}, false
	}
	ti := sym.Type
	if !l.valTypeOK(typeIdent, ti) {
		return value{}, false
	}
	n := l.lowerExprV(x.Args[1].Value)
	return l.tryValV(typeIdent, ti, n), true
}

// tryValV is `Discrete.try_val(T, n)` on n's value (valTypeOK holds): the
// n-th value of T as an inline option, absent when n is out of range.
// Shared by both paths.
func (l *lowerer) tryValV(typeIdent *parse.IdentExpr, ti *check.TypeInfo, n value) value {
	if ordinalNeedsWide(ti) {
		absent, member := l.valWide(n, ti)
		return l.inlineOption(absent, value{reg: member, ty: "i64"})
	}
	n64 := coerce(l.b, n, "i64")
	var count int64
	runs, holed := memberRuns(ti)
	holed = holed && len(runs) > 0
	switch {
	case holed:
		// §17.6: a subset counts its own members (see lowerValCall).
		count = memberCount(runs)
	case ti.Kind == check.TkEnum:
		count = int64(len(l.enumVariantsFromType(typeIdent)))
	case ti.Kind == check.TkRange:
		count = ti.High - ti.Low + 1
	}
	if count <= 0 {
		panic("tryValV: valTypeOK")
	}
	// Absent options carry a dead payload. Compute the first member in
	// that case so an out-of-range index cannot poison the payload.
	absent := l.valOutOfRange(n64, count)
	index := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i64 1, i64 %s", index, absent, n64)
	var payload value
	if holed {
		payload = l.memberValue(l.valMemberAt(index, runs), ti)
	} else {
		pos := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, 1", pos, index)
		if ti.Kind == check.TkRange {
			member := l.b.FreshReg()
			l.b.Emit("%s = add i64 %s, %d", member, pos, ti.Low)
			pos = member
		}
		payload = l.memberValue(pos, ti)
	}
	return l.inlineOption(absent, payload)
}

// inlineOption builds the {i1, payloadTy} inline-optional value: present
// unless absent.
func (l *lowerer) inlineOption(absent string, payload value) value {
	flag := l.b.FreshReg()
	l.b.Emit("%s = xor i1 %s, true", flag, absent)
	structTy := "{i1, " + payload.ty + "}"
	t0 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s zeroinitializer, i1 %s, 0", t0, structTy, flag)
	t1 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s %s, %s %s, 1", t1, structTy, t0, payload.ty, payload.reg)
	return value{reg: t1, ty: structTy}
}

// valWide is val / try_val on a range of more than 2^63 - 1 members
// (ordinalNeedsWide): its count and its ordinals exceed i64, so the test
// 1 <= n <= count(T) and the member Low + (n - 1) are computed in i128
// (finding #2096). It answers the out-of-range flag and the member, the
// first member when n is out of range, so the payload is never poison.
func (l *lowerer) valWide(n value, ti *check.TypeInfo) (oor, member string) {
	w := l.liftI128(n, false)
	count := new(big.Int).Sub(big.NewInt(ti.High), big.NewInt(ti.Low))
	count.Add(count, big.NewInt(1))
	tooLow, tooHigh := l.b.FreshReg(), l.b.FreshReg()
	oor = l.b.FreshReg()
	l.b.Emit("%s = icmp slt i128 %s, 1", tooLow, w)
	l.b.Emit("%s = icmp sgt i128 %s, %s", tooHigh, w, count.String())
	l.b.Emit("%s = or i1 %s, %s", oor, tooLow, tooHigh)
	index, pos, wide := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i128 1, i128 %s", index, oor, w)
	l.b.Emit("%s = sub i128 %s, 1", pos, index)
	l.b.Emit("%s = add i128 %s, %d", wide, pos, ti.Low)
	member = l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to i64", member, wide)
	return oor, member
}

// valOutOfRange emits n64 < 1 or n64 > count, an i1.
func (l *lowerer) valOutOfRange(n64 string, count int64) string {
	tooLow := l.b.FreshReg()
	tooHigh := l.b.FreshReg()
	oor := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, 1", tooLow, n64)
	l.b.Emit("%s = icmp sgt i64 %s, %d", tooHigh, n64, count)
	l.b.Emit("%s = or i1 %s, %s", oor, tooLow, tooHigh)
	return oor
}

// valMemberAt maps the 1-based member number n64 of a holed discrete
// type to the member's i64 storage value.
func (l *lowerer) valMemberAt(n64 string, runs []memberRun) string {
	pos := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, 1", pos, n64)
	return l.emitMemberAt(pos, runs)
}

// isTryValCallee reports whether f spells `try_val` or
// `Discrete.try_val`. Mirrors isValCallee.
func isTryValCallee(f parse.Expr) bool {
	if id, ok := f.(*parse.IdentExpr); ok {
		return id.Name.Name == "try_val"
	}
	if mem, ok := f.(*parse.MemberExpr); ok {
		obj, ok := mem.Object.(*parse.IdentExpr)
		return ok && obj.Name.Name == "Discrete" && mem.Member.Name == "try_val"
	}
	return false
}

// isValCallee reports whether f is a callable spelling `val` or
// `Discrete.val`. Mirrors isOrdinalCallee.
func isValCallee(f parse.Expr) bool {
	if id, ok := f.(*parse.IdentExpr); ok {
		return id.Name.Name == "val"
	}
	if mem, ok := f.(*parse.MemberExpr); ok {
		obj, ok := mem.Object.(*parse.IdentExpr)
		return ok && obj.Name.Name == "Discrete" && mem.Member.Name == "val"
	}
	return false
}

// enumVariantsFromType returns the variant name list for the enum
// type referenced by typeIdent (a *IdentExpr whose Sym is a SymType
// with Kind=TkEnum). Returns nil for non-enum types. Symmetric with
// enumVariantNames which walks the operand value's type instead of
// the named type token.
func (l *lowerer) enumVariantsFromType(typeIdent *parse.IdentExpr) []string {
	sym, ok := l.cr.Refs[typeIdent]
	if !ok || sym == nil || sym.Kind != check.SymType || sym.Type == nil ||
		sym.Type.Kind != check.TkEnum {
		return nil
	}
	td, ok := sym.Decl.(*parse.TypeDecl)
	if !ok {
		return nil
	}
	et, ok := td.Body.(*parse.EnumType)
	if !ok {
		return nil
	}
	out := make([]string, 0, len(et.Variants))
	for _, v := range et.Variants {
		out = append(out, v.Name)
	}
	return out
}

// lowerIntrinsicCall emits a single LLVM instruction corresponding to
// a Brava intrinsic function call. No function call is emitted.
// bitsOperandTI returns the resolved TypeInfo of a Bits call's first
// argument (the value operand), which the bit arms use to recover the
// concrete T and thus T'bits. The call's own result type (cr.TypeOf[x])
// is the package's generic `T: Discrete` return, which is unresolved
// (a type parameter) at the call site, so it cannot supply 'last; the
// operand expression carries the concrete instantiation.
func (l *lowerer) bitsOperandTI(x *parse.CallExpr) *check.TypeInfo {
	if x == nil || len(x.Args) == 0 {
		return nil
	}
	return l.bitsExprTI(x.Args[0].Value, 0)
}

// bitsCalleeNames is the set of Bits operations whose call expressions
// carry the unresolved generic `T: Discrete` as their own TypeOf;
// bitsExprTI recurses through them to find the concrete operand type.
var bitsCalleeNames = map[string]bool{
	"bit_and": true, "bit_or": true, "bit_xor": true, "bit_not": true,
	"shift_left": true, "shift_right": true,
}

// bitsExprTI resolves the concrete TypeInfo of a Bits operand
// expression. A nested Bits call (`bit_not(bit_or(a, b))`) and a unary
// minus (`shift_right(-a, 1)`) type as the unresolved generic T, so the
// concrete type must be recovered from *their* operands. Without this,
// the nested side of an identity complemented at the storage width
// while the direct side masked to T'bits — De Morgan over `Byte` or a
// bounded subtype evaluated FALSE (finding #310).
func (l *lowerer) bitsExprTI(e parse.Expr, depth int) *check.TypeInfo {
	if e == nil || depth > 16 {
		return nil
	}
	// Structural recovery runs FIRST: a nested Bits call's own TypeOf is
	// the generic return (TkTypeParam, or a defaulted Count), which would
	// mask the concrete leaf type; the deepest operand wins.
	switch n := e.(type) {
	case *parse.UnaryExpr:
		if ti := l.bitsExprTI(n.X, depth+1); ti != nil {
			return ti
		}
	case *parse.CallExpr:
		name := ""
		switch f := n.Func.(type) {
		case *parse.IdentExpr:
			name = f.Name.Name
		case *parse.MemberExpr:
			name = f.Member.Name
		}
		if bitsCalleeNames[name] && len(n.Args) > 0 {
			if ti := l.bitsExprTI(n.Args[0].Value, depth+1); ti != nil {
				return ti
			}
		}
	}
	if ti, ok := l.cr.TypeOf[e]; ok && ti != nil && ti.Kind != check.TkTypeParam {
		return ti
	}
	return nil
}

// bitsLogicalWidth returns the type's logical bit width T'bits used by
// the Bits arms: the number of bits the value space occupies, which is
// the all-ones mask width for bit_not and the exclusive upper bound for
// the shift-amount range check (§17.4a / R-01-BITS_PKG-3).
//
//   - Byte                  → 8
//   - bounded range 0..N    → bit_length(N) (e.g. 0..255 → 8,
//     0..65535 → 16, 0..0x10FFFF → 21)
//   - Count / everything else → the LLVM storage width of retType
//
// When retTI is nil (tests, runtime self-calls) or carries no usable
// bound, the storage width is used — i.e. the full-word complement and
// a shift bound equal to the storage width, matching brief 47's i8/i64
// behaviour.
// emitShiftLeftFitCheck: `shift_left(a, n)` on T is the exact value
// a * 2 ** n, which must lie in T (§17.4a, R-17-BITS-5; the rule of
// ordinary integer arithmetic, R-02-ARITH-4): a set bit shifted out is
// RangeOverflow, never dropped. r = a << n at the storage width ty. The
// shift lost no bit when shifting r back (logically on a non-negative T,
// arithmetically on a signed one) gives a again; the exact value is then
// r, checked against T's bounds when they are narrower than the storage.
func (l *lowerer) emitShiftLeftFitCheck(r, a, n, ty string, ti *check.TypeInfo) {
	w := intWidth(ty)
	lo, hi, bounded := boundsI128(ti)
	if ti != nil && ti.Kind == check.TkRange && !ti.BoundsExact {
		// a bound the checker did not fold (`0..Count'last`): the value
		// must keep the signed storage's sign, checked by shifting back
		bounded = false
	}
	signed := !bounded || lo.Sign() < 0
	back := l.b.FreshReg()
	if signed {
		l.b.Emit("%s = ashr %s %s, %s", back, ty, r, n)
	} else {
		l.b.Emit("%s = lshr %s %s, %s", back, ty, r, n)
	}
	bad := l.b.FreshReg()
	l.b.Emit("%s = icmp ne %s %s, %s", bad, ty, back, a)
	if bounded && w > 0 {
		one := big.NewInt(1)
		// the storage's own bounds, and a constant spelled as ty reads it
		full := new(big.Int).Lsh(one, uint(w))
		spell := func(v *big.Int) string {
			if v.Cmp(new(big.Int).Rsh(full, 1)) >= 0 {
				return new(big.Int).Sub(v, full).String()
			}
			return v.String()
		}
		if signed {
			sLo := new(big.Int).Neg(new(big.Int).Lsh(one, uint(w-1)))
			sHi := new(big.Int).Sub(new(big.Int).Lsh(one, uint(w-1)), one)
			if lo.Cmp(sLo) > 0 {
				c, o := l.b.FreshReg(), l.b.FreshReg()
				l.b.Emit("%s = icmp slt %s %s, %s", c, ty, r, lo.String())
				l.b.Emit("%s = or i1 %s, %s", o, bad, c)
				bad = o
			}
			if hi.Cmp(sHi) < 0 {
				c, o := l.b.FreshReg(), l.b.FreshReg()
				l.b.Emit("%s = icmp sgt %s %s, %s", c, ty, r, hi.String())
				l.b.Emit("%s = or i1 %s, %s", o, bad, c)
				bad = o
			}
		} else if hi.Cmp(new(big.Int).Sub(full, one)) < 0 {
			c, o := l.b.FreshReg(), l.b.FreshReg()
			l.b.Emit("%s = icmp ugt %s %s, %s", c, ty, r, spell(hi))
			l.b.Emit("%s = or i1 %s, %s", o, bad, c)
			bad = o
		}
	}
	okL := l.b.FreshLabel("shl_ok")
	failL := l.b.FreshLabel("shl_lost")
	l.checkBranch(facts.CheckShift, bad, false, okL, failL, panicWith("RangeOverflow"))
	l.b.StartBlock(okL)
}

// bitsLogicalWidth gives the width used by the shift-count guard. The
// instruction still runs on a storage word, which can be wider than T'bits.
func (l *lowerer) bitsLogicalWidth(retTI *check.TypeInfo, retType string) int {
	storage := intWidth(retType)
	if retTI == nil {
		return storage
	}
	if lo, hi, ok := check.ExactBounds(retTI); ok {
		return min(storage, check.IntegerRangeBits(lo, hi))
	}
	switch retTI.Kind {
	case check.TkByte:
		return 8
	case check.TkRange:
		if !retTI.BoundsUnresolved() {
			return min(storage, check.IntegerRangeBits(big.NewInt(retTI.Low), big.NewInt(retTI.High)))
		}
	}
	return storage
}

func signedBitsType(ti *check.TypeInfo) bool {
	if lo, _, ok := check.ExactBounds(ti); ok {
		return lo.Sign() < 0
	}
	return ti != nil && ti.Kind == check.TkRange && ti.Low < 0
}

// lowerIntrinsicCall is the no-type-info entry point (tests, runtime
// *_i64 self-calls). The Bits package arms need the call-site result
// TypeInfo to recover the logical bit width T'bits for the bit_not
// mask and the shift-amount range check; callers that have it use
// lowerIntrinsicCallTI directly.
func (l *lowerer) lowerIntrinsicCall(name, retType string, args []value) value {
	return l.lowerIntrinsicCallTI(name, retType, nil, args)
}

// genericBitOpStub is a bit operation over a type parameter, in the body of
// a generic that only its instances run: it panics if ever run (the instance
// site lowers the real operation).
func (l *lowerer) genericBitOpStub(name string) value {
	l.emitPanicStub("AssertError: bit operation '" + name + "' over a type parameter is lowered at its instances")
	l.b.StartBlock(l.b.FreshLabel("after_panic"))
	return vZero
}

// lowerIntrinsicCallTI is lowerIntrinsicCall with the call-site result
// TypeInfo threaded through so the Bits arms (finding #46) can compute
// T'bits = bit_length('last). retTI may be nil, in which case the bit
// arms fall back to the storage width (the i8 / full-word case).
func (l *lowerer) lowerIntrinsicCallTI(name, retType string, retTI *check.TypeInfo, args []value) value {
	switch name {
	case "brava.as_word":
		// Parse's Value conversions (finding #527): a Match, a List or
		// nothing as the machine word a parsed value travels in.
		if len(args) == 0 {
			return value{reg: "null", ty: "ptr"}
		}
		return value{reg: coerce(l.b, args[0], "ptr"), ty: "ptr"}
	case "brava.load_i64":
		p := coerce(l.b, args[0], "ptr")
		r := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: r, Ty: "i64", Addr: p})
		return value{reg: r, ty: "i64"}
	// ── The runtime-only intrinsics (R-16-INTR-16, D-RC-19) ──────────
	// Bound only in the runtime unit (check/rule_intrinsic_in_package.go).
	// One ordering rule: every atomic read is an acquire, every atomic
	// write a release, every read-modify-write both; brava.fence is the
	// sequentially consistent fence, for the places that need one total
	// order. (A lock released by a plain release store costs no locked
	// instruction; a sequentially consistent store would.)
	case "brava.static_block":
		return l.lowerStaticBlock()
	case "brava.record_at":
		// a foreign `@Byte` known to hold a runtime record, as the
		// record's `@R` (R-16-INTR-17): the same address, typed
		return value{reg: coerce(l.b, args[0], "ptr"), ty: "ptr"}
	case "brava.raise":
		// the calling function returns the status that a panic travels
		// back (the status ABI, D-RC-14; its payload is the running task's
		// panic state): the emitter's exit marker, which the status pass
		// turns into the function's status 1 at its return (it must be the
		// function's last act: oir_p6_status.go statusDef)
		l.b.Emit("store i64 1, ptr %s, "+pAl8+"", p6Word)
		return value{reg: "void", ty: "void"}
	case "brava.atomic_add":
		p := coerce(l.b, args[0], "ptr")
		v := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = atomicrmw add ptr %s, i64 %s acq_rel, "+pAl8+"", r, p, v)
		return value{reg: r, ty: "i64"}
	case "brava.atomic_load":
		p := coerce(l.b, args[0], "ptr")
		r := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: r, Ty: "i64", Addr: p, Atomic: "acquire", Align: pAl8})
		return value{reg: r, ty: "i64"}
	case "brava.atomic_store":
		p := coerce(l.b, args[0], "ptr")
		v := coerce(l.b, args[1], "i64")
		l.b.Emit("store atomic i64 %s, ptr %s release, "+pAl8+"", v, p)
		return value{reg: "void", ty: "void"}
	case "brava.cmpxchg":
		p := coerce(l.b, args[0], "ptr")
		want := coerce(l.b, args[1], "i64")
		repl := coerce(l.b, args[2], "i64")
		pair := l.b.FreshReg()
		l.b.Emit("%s = cmpxchg ptr %s, i64 %s, i64 %s acq_rel acquire, "+pAl8+"", pair, p, want, repl)
		r := l.b.FreshReg()
		l.b.Emit("%s = extractvalue { i64, i1 } %s, 0", r, pair)
		return value{reg: r, ty: "i64"}
	case "brava.fence":
		l.b.Emit("fence seq_cst")
		return value{reg: "void", ty: "void"}
	case "brava.code_address":
		// the machine address of the runtime function the binding names
		// (`is intrinsic "brava.code_address" "f"`: @brava_rt_f), which the
		// platform calls with its C convention: a fiber's or thread's start
		// routine, a filter, a timer callback (D-RC-19)
		// (read through an internal constant `@brava_ca.f`: the status pass
		// keeps the platform's entry, the word-ABI body, where a program
		// value would be given the status adapter `.sv`, oir_p6_status.go)
		fn := l.runtimeIntrinsicSymbol(name)
		ca := "@brava_ca." + fn
		if l.codeAddrs == nil {
			l.codeAddrs = map[string]bool{}
		}
		l.codeAddrs[fn] = true // (the constant: emitCodeAddresses)
		r := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: ca, Align: pAl8})
		return value{reg: r, ty: "ptr"}
	case "brava.debug_task_stacks":
		if l.runtime && !l.isLinux() && l.debug != nil {
			return value{reg: "true", ty: "i1"}
		}
		return value{reg: "false", ty: "i1"}
	case "brava.debug_task_registers":
		if l.runtime && !l.isLinux() && l.debug != nil {
			l.emitWindowsTaskRegisters(coerce(l.b, args[0], "ptr"))
		}
		return value{reg: "void", ty: "void"}
	case "brava.link_word":
		// a word the program's build defines (the driver's link fragment:
		// a manifest setting, cmd/bravac emitFloorDeliverFragment)
		sym := "@" + l.runtimeIntrinsicSymbol(name)
		if !l.declaredExterns[sym] {
			l.declaredExterns[sym] = true
			l.b.Mod.AddGlobal(sym + " = external global i64, align 8")
		}
		r := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: r, Ty: "i64", Addr: sym, Align: pAl8})
		return value{reg: r, ty: "i64"}
	case "brava.preempt_budget":
		// the running thread's preemption budget (§13.10.1): the
		// thread_local word every loop back-edge of a program that starts
		// tasks counts down (concurrency.go), defined by the runtime's
		// module (lower.go)
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr @llvm.threadlocal.address.p0(ptr @brava_sched_budget)", r)
		l.ensureLLVMDecl("@llvm.threadlocal.address.p0", "ptr @llvm.threadlocal.address.p0(ptr)")
		return value{reg: r, ty: "ptr"}
	case "brava.store_thread":
		// the running thread's Store words (R-00-PERF-4: the release
		// queue, Runtime/release.brava; the free blocks per size class,
		// memory.brava): thread_local words defined by the runtime's
		// module (lower.go)
		//
		// The address comes from a call of the runtime's brava_store_thread_addr
		// (lower.go), never from the intrinsic inline: a task's fiber may
		// continue on another worker thread after any call that blocks, and
		// llvm.threadlocal.address is a pure value LLVM merges across such a
		// call, so the code after it would use the previous thread's words
		// (finding #2824).
		l.ensureStoreThreadAddr()
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr @brava_store_thread_addr()", r)
		return value{reg: r, ty: "ptr"}
	case "brava.call_status":
		// an indirect call with the status ABI whose status the caller
		// reads (TRUE: a panic came back, its payload in the running task's
		// panic state), never propagated: a task's entry, a payload's
		// formatter, a sink's deliver (p6StatusMark: no test follows). The
		// metadata string names the callee's result: "void" (`i1 f(args)`,
		// the arguments after f), or "i64" / "ptr" (`T f(ptr status,
		// args)`, the result stored at the operand after f, the arguments
		// after it)
		f := coerce(l.b, args[0], "ptr")
		rty := l.runtimeIntrinsicSymbol(name)
		rest := args[1:]
		out := ""
		if rty != "void" {
			if rty != "i64" && rty != "ptr" {
				panic(fmt.Sprintf("lower: `is intrinsic \"%s\"` names %q: void, i64 or ptr", name, rty))
			}
			out = coerce(l.b, args[1], "ptr")
			rest = args[2:]
		}
		var cargs []string
		for _, a := range rest {
			ty := a.ty
			if ty != "ptr" {
				ty = "i64"
			}
			cargs = append(cargs, ty+" "+coerce(l.b, a, ty))
		}
		if out == "" {
			st := l.b.FreshReg()
			l.b.Emit("%s = call i1 %s(%s) %s", st, f, strings.Join(cargs, ", "), p6StatusMark)
			return value{reg: st, ty: "i1"}
		}
		slot := l.lyAlloca("i1") // (the status slot, in the entry block)
		r := l.b.FreshReg()
		l.b.Emit("%s = call %s %s(%s) %s", r, rty, f, strings.Join(append([]string{"ptr " + slot}, cargs...), ", "), p6StatusMark)
		l.b.Emit("store %s %s, ptr %s, "+pAl8+"", rty, r, out)
		st := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: st, Ty: "i1", Addr: slot})
		return value{reg: st, ty: "i1"}
	case "brava.function_table":
		// the bounds of the function table (R-15-INFO-1, frame_table.go):
		// the runtime module's two marker entries, which the linker places
		// around every unit's `.bravaft$m` pairs (emitRuntimeLinkData)
		begin, end := "@brava_ft_begin", "@brava_ft_end"
		if l.isLinux() {
			begin, end = "@__start_bravaft", "@__stop_bravaft"
		}
		switch l.runtimeIntrinsicSymbol(name) {
		case "begin":
			if l.isLinux() {
				// the readers start one entry after `begin` (the Windows
				// marker entry): ELF has no marker, so begin is one entry early
				r := l.b.FreshReg()
				l.b.Emit("%s = getelementptr i8, ptr %s, i64 -16", r, begin)
				return value{reg: r, ty: "ptr"}
			}
			return value{reg: begin, ty: "ptr"}
		case "end":
			return value{reg: end, ty: "ptr"}
		}
		panic(fmt.Sprintf("lower: `is intrinsic \"%s\"` names %q: begin or end", name, l.intrinsicArgs[0]))
	case "brava.call_less":
		// the ordered Map kernels call the key type's `<` held in the
		// descriptor as a function value (a closure record { code, env }):
		// a status call over the two key words whose status is not read
		// (p6StatusMark): the derived `<` of a group, a box or a nested
		// List raises nothing, and the kernels may not raise (a release
		// walk settles a Map)
		clo := coerce(l.b, args[0], "ptr")
		a := coerce(l.b, args[1], "ptr")
		b := coerce(l.b, args[2], "ptr")
		code := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: code, Ty: "ptr", Addr: clo})
		envp := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" { ptr, ptr }, ptr %s, i32 0, i32 1", envp, clo)
		env := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: env, Ty: "ptr", Addr: envp})
		slot := l.lyAlloca("i1")
		r := l.b.FreshReg()
		l.b.Emit("%s = call i1 %s(ptr %s, ptr %s, ptr %s, ptr %s) %s", r, code, slot, env, a, b, p6StatusMark)
		return value{reg: r, ty: "i1"}
	case "brava.cpu_pause":
		// a spin-wait hint (pause)
		l.ensureLLVMDecl("@llvm.x86.sse2.pause", "void @llvm.x86.sse2.pause()")
		l.b.Emit("call void @llvm.x86.sse2.pause()")
		return value{reg: "void", ty: "void"}
	case "brava.syscall":
		return l.lowerSyscall(args)
	case "brava.stack_switch":
		// the platform's own stack switch: the System V one on Linux, the
		// Windows x64 one (it keeps the thread environment block's stack
		// bounds) on Windows (ensureWindowsStackSwitch)
		l.requireX86(name)
		l.ensureNakedHelpers()
		l.b.Emit("call void @brava_stack_switch(ptr %s, ptr %s, ptr %s)",
			coerce(l.b, args[0], "ptr"), coerce(l.b, args[1], "ptr"), coerce(l.b, args[2], "ptr"))
		return value{reg: "void", ty: "void"}
	case "brava.fiber_entry":
		// the address of the compiler's SEH-guarded entry of a Windows
		// fiber (ensureFiberEntry)
		if l.isLinux() {
			panic(fmt.Sprintf("lower: `is intrinsic \"%s\"` lowers on Windows only (target %q)", name, l.targetTriple))
		}
		l.ensureFiberEntry()
		return value{reg: "@brava_fiber_entry", ty: "ptr"}
	case "brava.clone_thread":
		l.requireLinuxX86(name)
		r := l.b.FreshReg()
		l.ensureNakedHelpers()
		l.b.Emit("%s = call i64 @brava_clone_thread(i64 %s, ptr %s, ptr %s, ptr %s, ptr %s)", r,
			coerce(l.b, args[0], "i64"), coerce(l.b, args[1], "ptr"), coerce(l.b, args[2], "ptr"),
			coerce(l.b, args[3], "ptr"), coerce(l.b, args[4], "ptr"))
		return value{reg: r, ty: "i64"}
	case "brava.stack_capture":
		l.requireLinuxX86(name)
		r := l.b.FreshReg()
		l.ensureNakedHelpers()
		l.b.Emit("%s = call i64 @brava_stack_capture(ptr %s, i64 %s)", r,
			coerce(l.b, args[0], "ptr"), coerce(l.b, args[1], "i64"))
		return value{reg: r, ty: "i64"}
	case "brava.call_code":
		// through a text-defined helper: the callee is a platform entry that
		// raises nothing and has no status, which an indirect call here would
		// not be taken to be
		l.ensureNakedHelpers()
		l.b.Emit("call void @brava_call_code(ptr %s, ptr %s, ptr %s)",
			coerce(l.b, args[0], "ptr"), coerce(l.b, args[1], "ptr"), coerce(l.b, args[2], "ptr"))
		return value{reg: "void", ty: "void"}
	case "brava.call_code_word":
		// as brava.call_code, returning the callee's result word
		r := l.b.FreshReg()
		l.ensureNakedHelpers()
		l.b.Emit("%s = call i64 @brava_call_code_word(ptr %s, ptr %s, ptr %s)", r,
			coerce(l.b, args[0], "ptr"), coerce(l.b, args[1], "ptr"), coerce(l.b, args[2], "ptr"))
		return value{reg: r, ty: "i64"}
	case "brava.cycle_counter":
		// the processor's cycle counter (rdtsc)
		l.ensureLLVMDecl("@llvm.readcyclecounter", "i64 @llvm.readcyclecounter()")
		r := l.b.FreshReg()
		l.b.Emit("%s = call i64 @llvm.readcyclecounter()", r)
		return value{reg: r, ty: "i64"}
	case "brava.slot_load":
		// slot i of the data block p, at the width of the tag t (finding
		// #1540, slot_tag.go): the runtime's List accessors
		l.ensureSlotHelpers()
		p := coerce(l.b, args[0], "ptr")
		i := coerce(l.b, args[1], "i64")
		t := coerce(l.b, args[2], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = call i64 @brava_slot_load(ptr %s, i64 %s, i64 %s)", r, p, i, t)
		return value{reg: r, ty: "i64"}
	case "brava.slot_store":
		l.ensureSlotHelpers()
		p := coerce(l.b, args[0], "ptr")
		i := coerce(l.b, args[1], "i64")
		t := coerce(l.b, args[2], "i64")
		v := coerce(l.b, args[3], "i64")
		l.b.Emit("call void @brava_slot_store(ptr %s, i64 %s, i64 %s, i64 %s)", p, i, t, v)
		return value{reg: "void", ty: "void"}
	case "brava.secret.zero.word", "brava.secret.zero.byte":
		p := coerce(l.b, args[0], "ptr")
		width := "i8"
		if name == "brava.secret.zero.word" {
			width = "i64"
		}
		l.b.Emit("store volatile %s 0, ptr %s, "+pAl1, width, p)
		return value{reg: "void", ty: "void"}
	case "brava.store_i64":
		p := coerce(l.b, args[0], "ptr")
		v := coerce(l.b, args[1], "i64")
		l.b.Emit("store i64 %s, ptr %s", v, p)
		return value{reg: "void", ty: "void"}
	case "brava.load_byte":
		p := coerce(l.b, args[0], "ptr")
		r := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: r, Ty: "i8", Addr: p})
		return value{reg: r, ty: "i8"}
	case "brava.store_byte":
		p := coerce(l.b, args[0], "ptr")
		v := coerce(l.b, args[1], "i8")
		l.b.Emit("store i8 %s, ptr %s", v, p)
		return value{reg: "void", ty: "void"}
	case "brava.ptr_add":
		base := coerce(l.b, args[0], "ptr")
		off := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		if l.b.Mod.Runtime {
			// the runtime keeps each raw address inside its allocation (R1)
			l.b.Emit("%s = getelementptr "+pInbRaw+" i8, ptr %s, i64 %s", r, base, off)
		} else {
			// a user or Core gateway's raw address: R-16-INTR-15 promises
			// neither bounds nor alignment, so no inbounds (design 3.4)
			l.b.Emit("%s = getelementptr i8, ptr %s, i64 %s", r, base, off)
		}
		return value{reg: r, ty: "ptr"}
	case "brava.load_ptr":
		p := coerce(l.b, args[0], "ptr")
		r := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: p})
		return value{reg: r, ty: "ptr"}
	case "brava.store_ptr":
		p := coerce(l.b, args[0], "ptr")
		v := coerce(l.b, args[1], "ptr")
		l.b.Emit("store ptr %s, ptr %s", v, p)
		return value{reg: "void", ty: "void"}
	case "brava.ptr_to_int":
		p := coerce(l.b, args[0], "ptr")
		r := l.b.FreshReg()
		l.b.Emit("%s = ptrtoint ptr %s to i64", r, p)
		return value{reg: r, ty: "i64"}
	case "brava.call_part":
		// A collection part function of a descriptor record
		// (Runtime/store_kinds.brava, phase P3): `void (ptr)` that takes or
		// gives back the reference one slot holds, called on the slot.
		f := coerce(l.b, args[0], "ptr")
		n := coerce(l.b, args[1], "i64")
		p := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", p, n)
		// (marked: a part function raises nothing, p6PartMark)
		l.b.Emit("call void %s(ptr %s) %s", f, p, p6PartMark)
		return value{reg: "void", ty: "void"}
	case "brava.int_to_ptr":
		n := coerce(l.b, args[0], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", r, n)
		return value{reg: r, ty: "ptr"}
	// ── Bitcast double ↔ i64 ─────────────────────────────────────────
	case "brava.bitcast_f64_to_i64":
		v := coerce(l.b, args[0], "double")
		r := l.b.FreshReg()
		l.b.Emit("%s = bitcast double %s to i64", r, v)
		return value{reg: r, ty: "i64"}
	case "brava.bitcast_i64_to_f64":
		v := coerce(l.b, args[0], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = bitcast i64 %s to double", r, v)
		return value{reg: r, ty: "double"}
	// ── Ryū float-to-string support (finding #266) ───────────────────
	// umul_hi: high 64 bits of the unsigned 64×64 product (the one
	// primitive the Hardware family lacks). pow5_*_ptr: base pointers
	// to the two pow5 lookup-table globals, emitted on first use.
	case "brava.umul_hi":
		return l.lowerUmulHi(args)
	case "brava.ctlz_i64":
		// Bits.leading_zeros (R-17-BITS-3): zero-is-poison false, so a
		// zero word counts 64.
		a := coerce(l.b, args[0], "i64")
		l.ensureLLVMDecl("@llvm.ctlz.i64", "i64 @llvm.ctlz.i64(i64, i1)")
		r := l.b.FreshReg()
		l.b.Emit("%s = call i64 @llvm.ctlz.i64(i64 %s, i1 false)", r, a)
		return value{reg: r, ty: "i64"}
	case "brava.pow5_split_ptr", "brava.pow5_inv_split_ptr":
		return l.lowerRyuTablePtr(name)
	// ── LLVM math intrinsics ─────────────────────────────────────────
	case "brava.math_sqrt", "brava.math_fabs", "brava.math_floor",
		"brava.math_ceil", "brava.math_trunc", "brava.math_round":
		a := coerce(l.b, args[0], "double")
		llvmName := "@llvm." + name[len("brava.math_"):] + ".f64"
		l.ensureExtern(llvmName)
		r := l.b.FreshReg()
		l.b.Emit("%s = call double %s(double %s)", r, llvmName, a)
		return value{reg: r, ty: "double"}
	case "brava.math_fma":
		a := coerce(l.b, args[0], "double")
		b := coerce(l.b, args[1], "double")
		c := coerce(l.b, args[2], "double")
		l.ensureExtern("@llvm.fma.f64")
		r := l.b.FreshReg()
		l.b.Emit("%s = call double @llvm.fma.f64(double %s, double %s, double %s)", r, a, b, c)
		return value{reg: r, ty: "double"}
	case "brava.math_minnum", "brava.math_maxnum":
		a := coerce(l.b, args[0], "double")
		b := coerce(l.b, args[1], "double")
		llvmName := "@llvm." + name[len("brava.math_"):] + ".f64"
		l.ensureExtern(llvmName)
		r := l.b.FreshReg()
		l.b.Emit("%s = call double %s(double %s, double %s)", r, llvmName, a, b)
		return value{reg: r, ty: "double"}
	}
	// ── Bits package intrinsics (brief 47 + finding #46) ─────────────
	// Single-instruction lowerings for the six Bits operations, emitted
	// at the call's storage width `retType` (i8 for Byte, up to i64 for
	// Count and ranged Discrete subtypes). Brief 47 landed the i8 path;
	// finding #46 widens the arms past i8 so that e.g.
	// `Bits.bit_and(cp, 0xFFFF)` over a CodePoint emits a real `and`
	// instead of folding to vZero. `coerce` truncates or zero-extends
	// each operand to `retType`, so and/or/xor are width-generic and
	// range-safe (result bits ⊆ operand bits; the assignment range
	// check guards the declared bound). With retType == "i8" the
	// emitted and/or/xor IR is byte-identical to brief 47's (regression
	// guard R-09-BITS-1..4, R-09-PREC-3).
	//
	// bitW is T'bits, independent of the instruction size. A signed
	// complement flips the storage sign extension as well. An unsigned
	// complement uses the T'bits mask. Shifts guard the full count before
	// coercion, use an arithmetic right shift for a signed left operand,
	// and check the exact left-shift result against the declared bounds.
	switch name {
	case "brava.bit_and", "brava.bit_or", "brava.bit_xor",
		"brava.bit_not", "brava.shift_left", "brava.shift_right":
		// Emit real bit instructions only at a concrete integer width.
		// A non-integer retType (e.g. "ptr") means the call sits in a
		// not-yet-monomorphised generic (a Bits call over an unresolved
		// type parameter, as in some stdlib bit-pattern helpers); emit
		// nothing rather than invalid `and ptr` / `lshr ptr`. This
		// preserves the pre-#46 fold for that case — the concrete
		// instantiation site lowers the real op.
		if !isIntType(retType) {
			return l.genericBitOpStub(name)
		}
	}
	bitW := l.bitsLogicalWidth(retTI, retType)
	switch name {
	case "brava.bit_and":
		a := coerce(l.b, args[0], retType)
		b := coerce(l.b, args[1], retType)
		r := l.b.FreshReg()
		l.b.Emit("%s = and %s %s, %s", r, retType, a, b)
		return value{reg: r, ty: retType}
	case "brava.bit_or":
		a := coerce(l.b, args[0], retType)
		b := coerce(l.b, args[1], retType)
		r := l.b.FreshReg()
		l.b.Emit("%s = or %s %s, %s", r, retType, a, b)
		return value{reg: r, ty: retType}
	case "brava.bit_xor":
		a := coerce(l.b, args[0], retType)
		b := coerce(l.b, args[1], retType)
		r := l.b.FreshReg()
		l.b.Emit("%s = xor %s %s, %s", r, retType, a, b)
		return value{reg: r, ty: retType}
	case "brava.bit_not":
		a := coerce(l.b, args[0], retType)
		r := l.b.FreshReg()
		// LLVM has no unary not; xor against the T'bits all-ones mask.
		if signedBitsType(retTI) || bitW >= intWidth(retType) {
			// Signed or full-storage-width complement — `-1` is all-ones at any
			// integer width (byte-identical to brief 47's i8 path).
			l.b.Emit("%s = xor %s %s, -1", r, retType, a)
		} else {
			// Sub-storage-width range (e.g. 0..255 stored i16): mask to
			// T'bits so the complement stays inside the declared range.
			mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(bitW)), big.NewInt(1))
			l.b.Emit("%s = xor %s %s, %s", r, retType, a, mask)
		}
		return value{reg: r, ty: retType}
	case "brava.shift_left":
		l.emitShiftBoundsCheck(args[1], bitW)
		a := coerce(l.b, args[0], retType)
		// LLVM shl requires both operands at the value's width.
		b := coerce(l.b, args[1], retType)
		r := l.b.FreshReg()
		l.b.Emit("%s = shl %s %s, %s", r, retType, a, b)
		l.emitShiftLeftFitCheck(r, a, b, retType, retTI)
		return value{reg: r, ty: retType}
	case "brava.shift_right":
		l.emitShiftBoundsCheck(args[1], bitW)
		a := coerce(l.b, args[0], retType)
		b := coerce(l.b, args[1], retType)
		r := l.b.FreshReg()
		// §17.4a dispatch by left-operand type: logical (zero-fill) on
		// Byte and unsigned ranges; arithmetic (sign-extend) on a signed
		// bounded subtype ('first < 0 — finding #311: zero-fill turned a
		// negative operand into a huge positive that the range-checked
		// binding then rejected). Signed-Count arithmetic dispatch is
		// the one residual (no signedness distinction on Count yet).
		op := "lshr"
		if signedBitsType(retTI) {
			op = "ashr"
		}
		l.b.Emit("%s = %s %s %s, %s", r, op, retType, a, b)
		return value{reg: r, ty: retType}
	// Brief 72 (runtime build path repair): i64-width raw bit and
	// arithmetic intrinsics scoped to the runtime package so the
	// runtime .brava sources can replace removed-keyword operators
	// (mod / shr / band / bor / shl) without depending on the
	// stdlib Math / Bits packages (which the runtime cannot import).
	case "brava.lshr_i64":
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = lshr i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i64"}
	case "brava.shl_i64":
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = shl i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i64"}
	case "brava.or_i64":
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = or i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i64"}
	case "brava.and_i64":
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = and i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i64"}
	case "brava.srem_i64":
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = srem i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i64"}
	case "brava.sdiv_i64":
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = sdiv i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i64"}
	case "brava.add_i64":
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i64"}
	case "brava.sub_i64":
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i64"}
	case "brava.mul_i64":
		// Wrapping low 64 bits of the product (`mul i64`); Ryū's
		// mul_shift_64 needs the low half of m*mul.hi without the
		// RangeOverflow prologue plain `*` would emit (finding #266).
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = mul i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i64"}
	case "brava.ult_i64":
		// Unsigned 64-bit less-than (icmp ult). Used by Ryū's mul_shift_64
		// carry detection (sum.lo < lohi over full-range i64 patterns where
		// the signed compare would misread the high bit). Finding #266.
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp ult i64 %s, %s", r, a, b)
		return value{reg: r, ty: "i1"}
	case "brava.real_lt":
		// reinterpret both i64 slots as double, compare ordered-less-than
		a := coerce(l.b, args[0], "i64")
		b := coerce(l.b, args[1], "i64")
		da := l.b.FreshReg()
		l.b.Emit("%s = bitcast i64 %s to double", da, a)
		db := l.b.FreshReg()
		l.b.Emit("%s = bitcast i64 %s to double", db, b)
		r := l.b.FreshReg()
		l.b.Emit("%s = fcmp olt double %s, %s", r, da, db)
		return value{reg: r, ty: "i1"}
	case "brava.delta_lt":
		// Both i64 slots are pointers to a boxed i128 delta key (the key
		// does not fit an i64 keys-buffer slot); load each i128 and compare
		// signed, matching the delta `<` operator (`icmp slt i128`). Used by
		// order_by / then_by on a delta key (finding #248).
		pa := coerce(l.b, args[0], "ptr")
		pb := coerce(l.b, args[1], "ptr")
		va := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: va, Ty: "i128", Addr: pa})
		vb := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: vb, Ty: "i128", Addr: pb})
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp slt i128 %s, %s", r, va, vb)
		return value{reg: r, ty: "i1"}
	}
	return vZero
}

// builtinTypeName returns the canonical name of ti when it is one of the
// built-in types (String, Boolean, Integral, ...).
func builtinTypeName(ti *check.TypeInfo) (string, bool) {
	return check.BuiltinTypeName(ti)
}

// wideQuotient reports Math.quotient / Math.remainder evaluated at 128
// bits (finding #453): an operand whose worst case needs more than 64
// bits, an unsigned word (#506) or a wide range. Shared by both paths.
func (l *lowerer) wideQuotient(x *parse.CallExpr) bool {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok || len(x.Args) != 2 {
		return false
	}
	if obj, ok := mem.Object.(*parse.IdentExpr); !ok || obj.Name.Name != "Math" || (mem.Member.Name != "quotient" && mem.Member.Name != "remainder") {
		return false
	}
	a, b := x.Args[0].Value, x.Args[1].Value
	return l.isWideInt(a) || l.isWideInt(b) || l.isWordExpr(a) || l.isWordExpr(b) || l.isWideTyped(a) || l.isWideTyped(b)
}

// wideQuotientKept: a wide operand keeps the exact result at 128 bits,
// checked where it is bound (finding #514).
func (l *lowerer) wideQuotientKept(x *parse.CallExpr) bool {
	return l.isWideTyped(x.Args[0].Value) || l.isWideTyped(x.Args[1].Value)
}

// toStringOverrides reports a bare `to_string(x)` that a declared
// function takes rather than the universe's formatter (R-11-OVERLOAD-1):
// the bare name resolves to a declaration whose first parameter is not
// proven to mismatch x's type. Shared by both paths (lowerToStringCall,
// the OIR's toStringOverride).
func (l *lowerer) toStringOverrides(x *parse.CallExpr) bool {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "to_string" || len(x.Args) != 1 {
		return false
	}
	// Only dispatch when the callee resolves to the universe stub
	// (no user override). The universe SymFunction has Decl == nil.
	// Finding #418: importing a package that declares ANY to_string
	// (StringOps' StringBuilder overload) rebinds the bare name; the
	// old name-only decline then routed `to_string(<integer>)` into
	// that override with a wrong receiver — segfault. Decline only
	// when the override's first parameter matches the argument's type
	// (the #419 type-aware-decline discipline).
	if sym := l.cr.Refs[id]; sym != nil && sym.Decl != nil {
		if sym.Type != nil && len(sym.Type.Params) > 0 {
			// baseTypeName, not DisplayName: imported classes display as
			// the generic kind word and would never match (#262/#414).
			want := l.baseTypeName(sym.Type.Params[0])
			argTI := l.exprTypeInfo(x.Args[0].Value)
			got := l.baseTypeName(argTI)
			// A built-in type's name is its own: baseTypeName may answer
			// a field or variable bound to the same TypeInfo (Parse's
			// `text: String`), which would hide the mismatch (#567).
			if name, ok := builtinTypeName(argTI); ok {
				got = name
			}
			// Claim the intrinsic only on a PROVEN mismatch: got must
			// be a NOMINAL name (Initial_capital — kind words like
			// "class" mean the type could not be recovered) and differ
			// from the override's receiver. Anything else preserves
			// the old decline.
			if got == "" || want == got || ((got[0] < 'A' || got[0] > 'Z') && got[0] != '@') {
				return true
			}
			// fall through: type mismatch — claim the intrinsic.
		} else {
			return true
		}
	}
	return false
}

// runtimeIntrinsicSymbol is the one metadata string of a runtime-only
// intrinsic binding that names a symbol (brava.code_address,
// brava.link_word); loud when the binding has none (R-16-INTR-16).
func (l *lowerer) runtimeIntrinsicSymbol(name string) string {
	if len(l.intrinsicArgs) != 1 || l.intrinsicArgs[0] == "" {
		panic(fmt.Sprintf("lower: `is intrinsic \"%s\"` names no symbol", name))
	}
	return l.intrinsicArgs[0]
}

// lowerSyscall is `brava.syscall` (R-16-INTR-16): the operating system
// call of the number args[0] with the arguments args[1:] (at most six),
// the System V x86-64 Linux kernel convention: the number in rax, the
// arguments in rdi, rsi, rdx, r10, r8, r9, the result in rax; the
// instruction destroys rcx and r11 and may touch any memory. Any other
// target is a loud lowering failure (never a silent no-op).
func (l *lowerer) lowerSyscall(args []value) value {
	l.requireLinuxX86("brava.syscall")
	if len(args) < 1 || len(args) > 7 {
		panic(fmt.Sprintf("lower: `is intrinsic \"brava.syscall\"` takes the call number and at most six arguments (got %d operands)", len(args)))
	}
	regs := []string{"{rax}", "{rdi}", "{rsi}", "{rdx}", "{r10}", "{r8}", "{r9}"}
	cons := []string{"={rax}"}
	var ops []string
	for i, a := range args {
		ty := "i64"
		if a.ty == "ptr" {
			ty = "ptr"
		}
		cons = append(cons, regs[i])
		ops = append(ops, ty+" "+coerce(l.b, a, ty))
	}
	cons = append(cons, "~{rcx}", "~{r11}", "~{memory}", "~{dirflag}", "~{fpsr}", "~{flags}")
	r := l.b.FreshReg()
	l.b.Emit("%s = call i64 asm sideeffect \"syscall\", \"%s\"(%s)", r, strings.Join(cons, ","), strings.Join(ops, ", "))
	return value{reg: r, ty: "i64"}
}

// requireX86 is the loud failure of a runtime-only intrinsic that lowers on
// x86_64 Linux and x86_64 Windows only.
func (l *lowerer) requireX86(name string) {
	t := strings.ToLower(l.targetTriple)
	if t == "" {
		return // (the builder's default target is x86_64 Windows)
	}
	if !strings.HasPrefix(t, "x86_64") || !(strings.Contains(t, "linux") || strings.Contains(t, "windows")) {
		panic(fmt.Sprintf("lower: `is intrinsic \"%s\"` lowers on x86_64 Linux and Windows only (target %q)", name, l.targetTriple))
	}
}

// requireLinuxX86 is the loud failure of a runtime-only intrinsic that
// lowers on x86-64 Linux only (never a silent no-op).
func (l *lowerer) requireLinuxX86(name string) {
	t := strings.ToLower(l.targetTriple)
	if !strings.HasPrefix(t, "x86_64") || !strings.Contains(t, "linux") {
		panic(fmt.Sprintf("lower: `is intrinsic \"%s\"` lowers on x86_64 Linux only (target %q)", name, l.targetTriple))
	}
}

// emitCodeAddresses gives the unit the constants `@brava_ca.<f>` that hold
// the address of a runtime function the platform calls (brava.code_address,
// D-RC-19). The unit that defines f exports one: it marks f a platform
// entry for the status pass, which keeps its word-ABI body
// (oir_p6_status.go), whether or not the unit takes f's address itself
// (Options.PlatformEntries: the runtime is several units, and the binding
// that names f may sit in a unit below f's). A unit that takes the address
// of an f it does not define reads the constant f's unit exports; the
// link resolves it (a declared global agrees with its definition by type,
// agreement.go), so the unit needs no declaration of f itself.
func (l *lowerer) emitCodeAddresses() {
	defined := map[string]bool{}
	for _, fn := range l.b.Mod.Funcs {
		defined[strings.TrimPrefix(fn.Sig.Name, "@brava_rt_")] = strings.HasPrefix(fn.Sig.Name, "@brava_rt_")
	}
	names := map[string]bool{}
	for f := range l.codeAddrs {
		names[f] = true
	}
	for f := range l.platformEntries {
		if defined[f] {
			names[f] = true
		}
	}
	sorted := make([]string, 0, len(names))
	for f := range names {
		sorted = append(sorted, f)
	}
	sort.Strings(sorted)
	for _, f := range sorted {
		if defined[f] {
			l.b.Mod.AddGlobal(fmt.Sprintf("@brava_ca.%s = constant ptr @brava_rt_%s, align 8", f, f))
		} else {
			l.b.Mod.AddGlobal(fmt.Sprintf("@brava_ca.%s = external constant ptr, align 8", f))
		}
	}
}
