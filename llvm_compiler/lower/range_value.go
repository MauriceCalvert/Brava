package lower

import (
	"bravac/lower/facts"
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Range values (§9.5, R-09-RANGE-1/-2; finding #1075). A `Range(T)` value
// is carried at run time as its two bounds (ir.RangeRep): `{i64, i64}`,
// low then high, each the 64-bit reading of a T value (an integer, an
// enumeration's ordinal, a code point, an unsigned word's bit pattern),
// or `{i128, i128}` for a wide range T. Every producer builds it — `a..b`,
// `T'range`, `xs'range`, a call returning `Range(T)` — and every holder
// carries it: a local, a parameter, a result, a field, an optional, and
// (boxed, like any value wider than the pointer word) a collection
// element or an erased generic slot. Every consumer reads the bounds from
// the value: `'first`, `'last`, `'count`, `count(r)`, `in`, `for`, a
// query source, a slice. The lowering used to fold the bounds of a
// binding from its declaration's initialiser instead (rangeValueBounds),
// and everything it could not fold — a parameter, a result, a field, a
// reassigned local — read as 0..0.

// rangeElemOf returns the element type of the range value e denotes, or
// nil when e is not a range value.
func (l *lowerer) rangeElemOf(e parse.Expr) *check.TypeInfo {
	return check.RangeValueElem(l.cr, e)
}

// isRangeValueExpr reports whether e denotes a range value.
func (l *lowerer) isRangeValueExpr(e parse.Expr) bool {
	return l.rangeElemOf(e) != nil
}

// rangeElemUnsigned reports whether the bounds of a range of element type
// elem read unsigned (an unsigned 64-bit word, a wide range past the
// signed 128-bit word).
func rangeElemUnsigned(elem *check.TypeInfo) bool {
	return check.IsWord(elem) || check.IsWideUnsigned(elem)
}

// rangeParts is a range value taken apart: its bounds (registers or
// immediates of type bty) and its element type.
type rangeParts struct {
	lo, hi   string
	bty      string // i64 or i128
	elem     *check.TypeInfo
	unsigned bool
	// words: the seq is a Set's, whose slots are words (listSlotTag), not
	// the narrow width of the range's element type (finding #2020)
	words bool
}

// rangeBoundsOf lowers the range value e and returns its bounds.
func (l *lowerer) rangeBoundsOf(e parse.Expr) rangeParts {
	elem := l.rangeElemOf(e)
	if elem == nil {
		panic(fmt.Sprintf("lower: %T is not a range value (finding #1075)", e))
	}
	p := rangeParts{elem: elem, unsigned: rangeElemUnsigned(elem), bty: ir.RangeBoundTy(ir.RangeRep(elem))}
	switch x := e.(type) {
	case *parse.RangeExpr:
		lo, hi := l.lowerRangeBound(x.Low), l.lowerRangeBound(x.High)
		if p.bty == "i128" {
			p.lo = l.wideValue(lo, x.Low).reg
			p.hi = l.wideValue(hi, x.High).reg
			return p
		}
		p.lo, p.hi = l.boundWord64(lo, p.unsigned), l.boundWord64(hi, p.unsigned)
		return p
	case *parse.AttrExpr:
		if x.Attr.Name == "range" {
			if lo, hi, ok := l.typeRangeBounds(x); ok {
				p.lo, p.hi = lo, hi
				if check.IsWide(elem) {
					p.bty = "i128"
				}
				return p
			}
			// `xs'range`: the positions 1..count(xs) of a List (a String
			// among them, R-09-RANGE-8).
			xs := coerce(l.b, l.lowerExprV(x.X), "ptr")
			n := l.seqCount(xs)
			p.lo, p.hi, p.bty = "1", n, "i64"
			return p
		}
	}
	// The range value itself, not the List a collection slot collects
	// of it (CollectBinds, finding #1232).
	if l.collecting == nil {
		l.collecting = map[parse.Expr]bool{}
	}
	was := l.collecting[e]
	l.collecting[e] = true
	v := l.lowerExprV(e)
	l.collecting[e] = was
	if !ir.IsRangeRep(v.ty) {
		panic(fmt.Sprintf("lower: a range value of type %s lowered to %s, not a Range representation (finding #1075)", check.DisplayName(l.cr, l.exprTypeInfo(e)), v.ty))
	}
	return l.splitRange(v, elem)
}

// boundWord brings a bound's value to the i64 word of the representation:
// an enumeration ordinal, a Byte or a Boolean is zero-extended.
func (l *lowerer) boundWord(v value) string {
	if v.ty == "i64" {
		return v.reg
	}
	if isIntType(v.ty) && intWidth(v.ty) < 64 {
		r := l.b.FreshReg()
		l.b.Emit("%s = zext %s %s to i64", r, v.ty, v.reg)
		return r
	}
	return coerce(l.b, v, "i64")
}

// splitRange takes the representation v apart.
func (l *lowerer) splitRange(v value, elem *check.TypeInfo) rangeParts {
	bty := ir.RangeBoundTy(v.ty)
	lo, hi := l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = extractvalue %s %s, 0", lo, v.ty, v.reg)
	l.b.Emit("%s = extractvalue %s %s, 1", hi, v.ty, v.reg)
	return rangeParts{lo: lo, hi: hi, bty: bty, elem: elem, unsigned: rangeElemUnsigned(elem)}
}

// makeRange builds the representation of the bounds p.
func (l *lowerer) makeRange(p rangeParts) value {
	ty := ir.RangeRep64
	if p.bty == "i128" {
		ty = ir.RangeRepWide
	}
	a := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s zeroinitializer, %s %s, 0", a, ty, p.bty, p.lo)
	r := l.b.FreshReg()
	l.b.Emit("%s = insertvalue %s %s, %s %s, 1", r, ty, a, p.bty, p.hi)
	return value{reg: r, ty: ty}
}

// lowerRangeValue lowers the range value e to its representation.
func (l *lowerer) lowerRangeValue(e parse.Expr) value {
	return l.makeRange(l.rangeBoundsOf(e))
}

// typeRangeBounds returns the bounds of `T'range` for a discrete type T
// (its first and last members), or ok=false when ax names no type.
func (l *lowerer) typeRangeBounds(ax *parse.AttrExpr) (string, string, bool) {
	sym := l.attrOperandSym(ax.X) // `T'range`, `Pkg.T'range`
	if sym == nil || sym.Kind != check.SymType || sym.Type == nil {
		return "", "", false
	}
	lo, hi, ok := discreteTypeBounds(sym.Type)
	if !ok {
		panic(fmt.Sprintf("lower: %s'range: no bounds known for the type (finding #1075)", sym.Name))
	}
	return lo.String(), hi.String(), true
}

// discreteTypeBounds returns the first and last member of the discrete
// type ti in the representation's reading (an ordinal, a code point, an
// unsigned word's bit pattern as a signed 64-bit word, a wide bound).
func discreteTypeBounds(ti *check.TypeInfo) (lo, hi *big.Int, ok bool) {
	if runs, holed := memberRuns(ti); holed && len(runs) > 0 {
		return big.NewInt(runs[0].lo), big.NewInt(runs[len(runs)-1].hi), true
	}
	if check.IsWord(ti) {
		a, b := check.WordBounds(ti)
		return big.NewInt(int64(a)), big.NewInt(int64(b)), true
	}
	if check.IsWide(ti) {
		a, b := check.WideBounds(ti)
		if check.IsWideUnsigned(ti) {
			// The i128 bit pattern of an unsigned bound past the signed word.
			m := new(big.Int).Lsh(big.NewInt(1), 128)
			if b.Cmp(maxI128) > 0 {
				b = new(big.Int).Sub(b, m)
			}
			if a.Cmp(maxI128) > 0 {
				a = new(big.Int).Sub(a, m)
			}
		}
		return a, b, true
	}
	switch ti.Kind {
	case check.TkEnum:
		if ti.EnumSubset {
			return big.NewInt(ti.Low), big.NewInt(ti.High), true
		}
		if n := len(ti.EnumNames); n > 0 {
			return big.NewInt(0), big.NewInt(int64(n - 1)), true
		}
	case check.TkBoolean:
		return big.NewInt(0), big.NewInt(1), true
	case check.TkByte:
		return big.NewInt(0), big.NewInt(255), true
	case check.TkChar:
		if ti.CharSubset {
			return big.NewInt(ti.Low), big.NewInt(ti.High), true
		}
		return big.NewInt(0), big.NewInt(0x10FFFF), true
	case check.TkRange:
		if ti.Named || ti.BoundsExact {
			return big.NewInt(ti.Low), big.NewInt(ti.High), true
		}
	}
	return nil, nil, false
}

// rangeCmp emits `a <= b` over two bounds of p's reading.
func (l *lowerer) rangeLE(p rangeParts, a, b string) string {
	op := "sle"
	if p.unsigned {
		op = "ule"
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = icmp %s %s %s, %s", r, op, p.bty, a, b)
	return r
}

// rangeNonEmpty emits `lo <= hi`, an i1.
func (l *lowerer) rangeNonEmpty(p rangeParts) string {
	return l.rangeLE(p, p.lo, p.hi)
}

// rangeElemValue brings a bound to the storage of the element type.
func (l *lowerer) rangeElemValue(p rangeParts, reg string) value {
	want := "i64"
	if p.elem != nil && p.elem.Kind != check.TkIntegral || check.IsWord(p.elem) || check.IsWide(p.elem) {
		want = ir.LLVMType(p.elem)
	}
	if !isIntType(want) {
		want = p.bty
	}
	if want == p.bty {
		return value{reg: reg, ty: want}
	}
	return value{reg: coerce(l.b, value{reg: reg, ty: p.bty}, want), ty: want}
}

// lowerRangeAttr lowers `'first`, `'last` or `'count` on the range value
// e, ok=false for any other attribute.
func (l *lowerer) lowerRangeAttr(e parse.Expr, attr string) (value, bool) {
	switch attr {
	case "first", "last":
		p := l.rangeBoundsOf(e)
		if attr == "first" {
			return l.rangeElemValue(p, p.lo), true
		}
		return l.rangeElemValue(p, p.hi), true
	case "count":
		return l.rangeCount(l.rangeBoundsOf(e)), true
	}
	return value{}, false
}

// rangeCount emits the number of members of the range p, an i64: 0 for an
// empty range (R-09-RANGE-5), the members between the bounds of a type
// with holes (R-02-EXCEPT-2). A count past the signed 64-bit word (a
// range over every value of a 64-bit type) raises the resource panic
// AllocationFailure: the count is an exact Integral carried in 64 bits, a
// limit of the representation, not a logic panic (R-09-RANGE-2, finding
// #2380 ruling 2).
func (l *lowerer) rangeCount(p rangeParts) value {
	lo, hi := p.lo, p.hi
	if runs, holed := memberRuns(p.elem); holed && len(runs) > 0 && p.bty == "i64" {
		lo, hi = l.emitMemberIndex(lo, runs), l.emitMemberIndex(hi, runs)
	}
	nonEmpty := l.rangeLE(p, lo, hi)
	// hi - lo is exact read unsigned when hi >= lo.
	diff := l.b.FreshReg()
	l.b.Emit("%s = sub %s %s, %s", diff, p.bty, hi, lo)
	fits := l.b.FreshReg()
	l.b.Emit("%s = icmp ult %s %s, 9223372036854775807", fits, p.bty, diff)
	bad := l.b.FreshReg()
	l.b.Emit("%s = xor i1 %s, true", bad, fits)
	overflow := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", overflow, nonEmpty, bad)
	failL, okL := l.b.FreshLabel("range_count_ovf"), l.b.FreshLabel("range_count_ok")
	l.checkBranch(facts.CheckResource, overflow, false, okL, failL, panicWith("AllocationFailure"))
	l.b.StartBlock(okL)
	d64 := diff
	if p.bty == "i128" {
		d64 = l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to i64", d64, diff)
	}
	n := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", n, d64)
	r := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i64 %s, i64 0", r, nonEmpty, n)
	return value{reg: r, ty: "i64"}
}

// lowerInRangeValue lowers `v in r` for the range value r: the inclusive
// bounds check of v against r's bounds (an empty range holds nothing,
// R-09-RANGE-5).
func (l *lowerer) lowerInRangeValue(lhs parse.Expr, r parse.Expr) value {
	p := l.rangeBoundsOf(r)
	var v string
	switch {
	case p.bty == "i128":
		v = l.wideValue(l.lowerExprV(lhs), lhs).reg
	case l.inTestsExactly(lhs) && !p.unsigned:
		// An unsigned word or arithmetic past 64 bits against signed
		// bounds: compare the exact values at 128 bits.
		w := l.lowerWide(lhs)
		lo, hi := l.liftI128(value{reg: p.lo, ty: "i64"}, false), l.liftI128(value{reg: p.hi, ty: "i64"}, false)
		return l.emitInI128(w, lo, hi)
	default:
		v = l.boundWord(l.lowerRangeBound(lhs)) // a glyph literal is its code point
	}
	ge := l.rangeLE(p, p.lo, v)
	le := l.rangeLE(p, v, p.hi)
	out := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", out, ge, le)
	return value{reg: out, ty: "i1"}
}

// emitRangeBindCheck checks the range value v, bound to the `Range(T)`
// slot dst from a wider element type (CheckResult.RangeBindChecks), and
// brings it to dst's representation: a non-empty range whose bounds are
// not T values panics RangeOverflow (R-02-ARITH-4). The check is the run-time
// form of the binding's obligation (R-09-RANGE-1, core rangeBindObligation).
func (l *lowerer) emitRangeBindCheck(v value, src parse.Expr, dst *check.TypeInfo) value {
	srcElem := l.rangeElemOf(src)
	p := l.splitRange(v, srcElem)
	want := ir.LLVMType(dst)
	t := dst.Elem
	if lo, hi, ok := discreteTypeBounds(t); ok {
		nonEmpty := l.rangeNonEmpty(p)
		l.emitIf(nonEmpty, func() {
			for _, b := range []string{p.lo, p.hi} {
				w := l.liftI128(value{reg: b, ty: p.bty}, p.unsigned)
				l.emitI128BoundCheckKind(facts.CheckRange, w, wordReading(t, lo), wordReading(t, hi), "RangeOverflow")
				if runs, holed := memberRuns(t); holed && len(runs) > 1 && p.bty == "i64" {
					l.emitMemberCheck(facts.CheckRange, b, runs)
				}
			}
		})
	}
	if want == v.ty || !ir.IsRangeRep(want) {
		return v
	}
	// A narrower representation into a wide one: each bound widens by
	// its reading.
	q := rangeParts{bty: "i128", elem: t,
		lo: l.liftI128(value{reg: p.lo, ty: p.bty}, p.unsigned),
		hi: l.liftI128(value{reg: p.hi, ty: p.bty}, p.unsigned)}
	return l.makeRange(q)
}

// wordReading turns a bound of discreteTypeBounds back to the exact value
// a bound check compares with: an unsigned word's bit pattern is read
// unsigned.
func wordReading(t *check.TypeInfo, b *big.Int) *big.Int {
	if check.IsWord(t) && b.Sign() < 0 {
		return new(big.Int).Add(b, new(big.Int).Lsh(big.NewInt(1), 64))
	}
	if check.IsWideUnsigned(t) && b.Sign() < 0 {
		return new(big.Int).Add(b, new(big.Int).Lsh(big.NewInt(1), 128))
	}
	return b
}

// emitMemberCheck panics RangeOverflow when the i64 v lies in a hole
// between the runs of a holed type: a range value's bound bound to a slot
// of that type, a check of the given kind.
func (l *lowerer) emitMemberCheck(kind facts.CheckKind, v string, runs []memberRun) {
	in := "false"
	for _, r := range runs {
		ge, le, both, acc := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
		l.b.Emit("%s = icmp sge i64 %s, %d", ge, v, r.lo)
		l.b.Emit("%s = icmp sle i64 %s, %d", le, v, r.hi)
		l.b.Emit("%s = and i1 %s, %s", both, ge, le)
		l.b.Emit("%s = or i1 %s, %s", acc, in, both)
		in = acc
	}
	failL, okL := l.b.FreshLabel("range_member_fail"), l.b.FreshLabel("range_member_ok")
	l.checkBranch(kind, in, true, okL, failL, panicWith("RangeOverflow"))
	l.b.StartBlock(okL)
}

// isTypeOperand reports whether e names a type (the T of `T'first`).
func (l *lowerer) isTypeOperand(e parse.Expr) bool {
	// A package-qualified type (`Bits.Word64'range`) too (finding #1232).
	sym := l.attrOperandSym(e)
	return sym != nil && sym.Kind == check.SymType
}

// isWideRangeExpr reports whether the range expression rng ranges over a
// wide type (its bounds are 128-bit).
func (l *lowerer) isWideRangeExpr(rng *parse.RangeExpr) bool {
	return check.IsWide(l.rangeElemOf(rng))
}

// checkRangeParts checks the bounds of the range p, bound to element type
// t (a `Range(T)` slot, an `Iterable(T)` or `List(T)` its elements fill):
// a non-empty range whose bounds are not T values panics RangeOverflow
// (R-02-ARITH-4). A range of T itself needs no check. kind is
// facts.CheckRange where the binding is an obligation (R-09-RANGE-1, core
// rangeBindObligation), facts.CheckUnbacked where the proof raises none.
func (l *lowerer) checkRangeParts(kind facts.CheckKind, p rangeParts, t *check.TypeInfo) {
	if t == nil || t == p.elem {
		return
	}
	lo, hi, ok := discreteTypeBounds(t)
	if !ok {
		return
	}
	nonEmpty := l.rangeNonEmpty(p)
	l.emitIf(nonEmpty, func() {
		for _, b := range []string{p.lo, p.hi} {
			w := l.liftI128(value{reg: b, ty: p.bty}, p.unsigned)
			l.emitI128BoundCheckKind(kind, w, wordReading(t, lo), wordReading(t, hi), "RangeOverflow")
			if runs, holed := memberRuns(t); holed && len(runs) > 1 && p.bty == "i64" {
				l.emitMemberCheck(kind, b, runs)
			}
		}
	})
}

// materialiseRangeInto lowers the range value e into a new List of its
// elements in ascending order, each bound to the element type t (nil: the
// range's own element type).
func (l *lowerer) materialiseRangeInto(e parse.Expr, t *check.TypeInfo) string {
	return l.materialiseRangeIntoSlot(e, t, false)
}

// materialiseRangeIntoSlot is materialiseRangeInto for a seq bound to a
// Set when words is true: its slots are words, as every Set's are (the
// in-frame readers of a Set take them so, finding #2020).
func (l *lowerer) materialiseRangeIntoSlot(e parse.Expr, t *check.TypeInfo, words bool) string {
	if t == nil {
		// The element type of the List or Set the range is bound to
		// (CheckResult.RangeElemChecks, finding #1217's survey).
		t = l.cr.RangeElemChecks[e]
	}
	p := l.rangeBoundsOf(e)
	l.checkRangeParts(facts.CheckRange, p, t)
	p.words = words
	return l.materialiseRangeParts(p)
}

// materialiseRangeParts emits a new seq holding the members of the range
// p in ascending order: none for an empty range (R-09-RANGE-5), the
// members only of a type with holes (R-02-EXCEPT-2), a 128-bit element
// boxed in its slot. The walk stops at the high bound before stepping,
// so a bound at the word's extreme never wraps.
func (l *lowerer) materialiseRangeParts(p rangeParts) string {
	var mapf func(string) string
	if runs, holed := memberRuns(p.elem); holed && len(runs) > 0 && p.bty == "i64" {
		p.lo, p.hi = l.emitMemberIndex(p.lo, runs), l.emitMemberIndex(p.hi, runs)
		mapf = func(cur string) string { return l.emitMemberAt(cur, runs) }
	}
	nonEmpty := l.rangeNonEmpty(p)
	// A List holds at most MAX_LENGTH = 2 ** 32 elements (R-07-COLL-6): a
	// longer range is never expanded; it raises AllocationFailure before
	// anything is allocated (finding #1232). hi - lo is the count less one
	// and, for a non-empty range, fits the bounds' unsigned word.
	span, long, tooBig := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = sub %s %s, %s", span, p.bty, p.hi, p.lo)
	l.b.Emit("%s = icmp uge %s %s, 4294967296", long, p.bty, span)
	l.b.Emit("%s = and i1 %s, %s", tooBig, nonEmpty, long)
	bigL, fitsL := l.b.FreshLabel("rngval_too_long"), l.b.FreshLabel("rngval_fits")
	l.checkBranch(facts.CheckResource, tooBig, false, fitsL, bigL, panicWith("AllocationFailure"))
	l.b.StartBlock(fitsL)
	seq := l.b.FreshReg()
	if p.elem != nil && isBoxedElem(p.elem) && !l.keepWideBoxes {
		// Its boxes are the List's own, released by its descriptor when
		// it is dropped (FX9 sweep: a raw seq kept them).
		l.emitSeqNew(seq, &check.TypeInfo{Kind: check.TkSequence, Elem: p.elem, Params: []*check.TypeInfo{p.elem}})
	} else {
		tag := slotTagOf(p.elem)
		if p.words {
			tag = check.SlotTagWord
		}
		l.emitSeqNewRawTag(seq, tag)
	}
	slot := l.b.FreshReg()
	l.b.Emit("%s = alloca %s", slot, p.bty)
	l.b.Emit("store %s %s, ptr %s", p.bty, p.lo, slot)
	bodyL, doneL := l.b.FreshLabel("rngval_body"), l.b.FreshLabel("rngval_done")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", nonEmpty, bodyL, doneL)
	l.b.StartBlock(bodyL)
	cur := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: cur, Ty: p.bty, Addr: slot})
	elem := cur
	if mapf != nil {
		elem = mapf(cur)
	}
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", seq, slotEncode(l.b, value{reg: elem, ty: p.bty}))
	last := l.b.FreshReg()
	l.b.Emit("%s = icmp eq %s %s, %s", last, p.bty, cur, p.hi)
	next := l.b.FreshReg()
	l.b.Emit("%s = add %s %s, 1", next, p.bty, cur)
	l.b.Emit("store %s %s, ptr %s", p.bty, next, slot)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", last, doneL, bodyL)
	l.b.StartBlock(doneL)
	return seq
}

// isTypeRangeAttr reports whether e is `T'range` on a type T.
func (l *lowerer) isTypeRangeAttr(e parse.Expr) bool {
	ax, ok := e.(*parse.AttrExpr)
	return ok && ax.Attr.Name == "range" && l.isTypeOperand(ax.X)
}

// boundWord64 brings a bound of a 64-bit representation to its word: an
// exact 128-bit intermediate (Integral arithmetic, a word read exactly)
// is checked to fit the signed 64-bit word, RangeOverflow otherwise — the
// representation's limit for an Integral range.
func (l *lowerer) boundWord64(v value, unsigned bool) string {
	if v.ty != "i128" {
		return l.boundWord(v)
	}
	lo, hi := minI64, big.NewInt(1<<63-1)
	if unsigned {
		lo, hi = big.NewInt(0), new(big.Int).SetUint64(1<<64-1)
	}
	l.emitI128BoundCheck(v.reg, lo, hi, "RangeOverflow")
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to i64", r, v.reg)
	return r
}

// attrOperandSym resolves the operand of an attribute — a name, or a
// package-qualified type `Pkg.T` (`Bits.Word64'last`, which read as 0,
// finding #1075) — to its symbol, or nil.
func (l *lowerer) attrOperandSym(e parse.Expr) *check.Symbol {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return l.cr.Refs[x]
	case *parse.MemberExpr:
		obj, ok := x.Object.(*parse.IdentExpr)
		if !ok {
			return nil
		}
		pkg := l.cr.Refs[obj]
		if pkg == nil || pkg.Kind != check.SymPackage || pkg.Members == nil {
			return nil
		}
		for _, m := range pkg.Members.Symbols[x.Member.Name] {
			if m.Kind == check.SymType {
				return m
			}
		}
	}
	return nil
}

// lowerRangeBound lowers a bound of a range expression: a one-glyph
// literal no context typed is the CodePoint it spells (R-09-RANGE-4).
func (l *lowerer) lowerRangeBound(e parse.Expr) value {
	if t := l.cr.TypeOf[e]; check.IsCodePointList(check.AsList(t)) {
		if cp := check.GlyphLiteralCode(e); cp >= 0 {
			return value{reg: fmt.Sprintf("%d", cp), ty: "i64"}
		}
	}
	return l.lowerExprV(e)
}

// emitRangeEq compares two range values of representation ty: equal when
// their bounds are (R-06-BUILTIN-1: a range value is Equatable; equality
// is by bounds, so equal values have equal 'first and 'last).
func (l *lowerer) emitRangeEq(ty, a, b string) string {
	bty := ir.RangeBoundTy(ty)
	al, bl, ah, bh := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = extractvalue %s %s, 0", al, ty, a)
	l.b.Emit("%s = extractvalue %s %s, 0", bl, ty, b)
	l.b.Emit("%s = extractvalue %s %s, 1", ah, ty, a)
	l.b.Emit("%s = extractvalue %s %s, 1", bh, ty, b)
	leq, heq, r := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = icmp eq %s %s, %s", leq, bty, al, bl)
	l.b.Emit("%s = icmp eq %s %s, %s", heq, bty, ah, bh)
	l.b.Emit("%s = and i1 %s, %s", r, leq, heq)
	return r
}

// rangeBoxEqFn returns the module's `i1 (ptr, ptr)` equality of two boxed
// range values of representation ty (a collection's slots).
func (l *lowerer) rangeBoxEqFn(ty string) string {
	name := "@brava_rangebox_eq." + suffixPart(ty)
	if l.closures == nil {
		l.closures = map[string]bool{}
	}
	if l.closures[name] {
		return name
	}
	l.closures[name] = true
	bty := ir.RangeBoundTy(ty)
	lines := []string{
		"  %x = load " + ty + ", ptr %a",
		"  %y = load " + ty + ", ptr %b",
		"  %xl = extractvalue " + ty + " %x, 0",
		"  %yl = extractvalue " + ty + " %y, 0",
		"  %xh = extractvalue " + ty + " %x, 1",
		"  %yh = extractvalue " + ty + " %y, 1",
		"  %leq = icmp eq " + bty + " %xl, %yl",
		"  %heq = icmp eq " + bty + " %xh, %yh",
		"  %r = and i1 %leq, %heq",
		"  ret i1 %r",
	}
	fn := &ir.Function{Name: name, Sig: ir.MustSignature(fmt.Sprintf("internal i1 %s(ptr %%a, ptr %%b)", name))}
	fn.Blocks = append(fn.Blocks, &ir.BasicBlock{Label: "entry", Lines: lines})
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	return name
}

// formatRange formats the range value v (of expression expr, type ti) as
// `lo..hi`.
func (l *lowerer) formatRange(expr parse.Expr, ti *check.TypeInfo, v value) value {
	elem := l.rangeElemOf(expr)
	if elem == nil && check.IsRangeValue(ti) {
		elem = ti.Elem
	}
	p := l.splitRange(v, elem)
	part := func(reg string) value {
		bv := l.rangeElemValue(p, reg)
		return l.formatValue(&parse.IdentExpr{}, elem, bv)
	}
	lo, hi := part(p.lo), part(p.hi)
	dots := l.staticString("..").reg
	return value{reg: l.concatOwned(l.concatOwned(lo.reg, dots), hi.reg), ty: "ptr"}
}
