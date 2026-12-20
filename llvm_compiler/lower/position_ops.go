package lower

// position_ops.go — the position operations of R-02-POS-4.
//
// For a, b, p: Position(xs) (an i64 in 1..count(xs)):
//
//   - next(p) is the @Position(xs) p + 1, NONE when p is count(xs);
//   - previous(p) is p - 1, NONE when p is 1;
//   - midpoint(a, b) is lo + (hi - lo) / 2 for lo = min(a, b), hi =
//     max(a, b), rounded toward lo — between two valid positions, so
//     valid;
//   - min(a, b) / max(a, b) are the smaller / larger.
//
// The checker resolves which list p belongs to (rule_position.go,
// CheckResult.PositionList). min / max of any two integers lower the same
// way; a word-range operand compares by its unsigned value (#506).

import (
	"bravac/check"
	"bravac/parse"
)

// lowerPositionOp lowers a call of a universe position operation, or
// returns ok = false.
func (l *lowerer) lowerPositionOp(x *parse.CallExpr) (value, bool) {
	op := check.UniversePositionOp(l.cr, x)
	switch op {
	case "":
		return value{}, false
	case "next", "previous":
		list := l.cr.PositionList[x]
		if list == nil {
			return value{}, false // the checker reported E_TYPE
		}
		p := coerce(l.b, l.lowerExprV(x.Args[0].Value), "i64")
		n := ""
		if op == "next" {
			n = l.positionListCount(list)
		}
		return l.positionStep(op, p, n), true
	}
	if !l.isIntegerOrNarrowed(x.Args[0].Value) || !l.isIntegerOrNarrowed(x.Args[1].Value) {
		return value{}, false
	}
	a, b := x.Args[0].Value, x.Args[1].Value
	av := coerce(l.b, l.lowerExprV(a), "i64")
	bv := coerce(l.b, l.lowerExprV(b), "i64")
	return l.positionPair(op, av, bv, l.isWordExpr(a), l.isWordExpr(b)), true
}

// positionStep is next(p) / previous(p) of the position p (an i64) of a
// list of n positions (next only): the inline @Position(xs).
func (l *lowerer) positionStep(op, p, n string) value {
	r := l.b.FreshReg()
	present := l.b.FreshReg()
	if op == "next" {
		l.b.Emit("%s = add i64 %s, 1", r, p)
		l.b.Emit("%s = icmp slt i64 %s, %s", present, p, n)
	} else {
		l.b.Emit("%s = sub i64 %s, 1", r, p)
		l.b.Emit("%s = icmp sgt i64 %s, 1", present, p)
	}
	o1 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue {i1, i64} zeroinitializer, i1 %s, 0", o1, present)
	o2 := l.b.FreshReg()
	l.b.Emit("%s = insertvalue {i1, i64} %s, i64 %s, 1", o2, o1, r)
	return value{reg: o2, ty: "{i1, i64}"}
}

// positionPair is min / max / midpoint of the integers av and bv (i64s;
// aWord / bWord: of a word range, compared by the unsigned value).
func (l *lowerer) positionPair(op, av, bv string, aWord, bWord bool) value {
	aLess := l.b.FreshReg()
	if aWord || bWord {
		a128 := l.liftI128(value{reg: av, ty: "i64"}, aWord)
		b128 := l.liftI128(value{reg: bv, ty: "i64"}, bWord)
		l.b.Emit("%s = icmp slt i128 %s, %s", aLess, a128, b128)
	} else {
		l.b.Emit("%s = icmp slt i64 %s, %s", aLess, av, bv)
	}
	lo := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", lo, aLess, av, bv)
	hi := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i64 %s, i64 %s", hi, aLess, bv, av)
	switch op {
	case "min":
		return value{reg: lo, ty: "i64"}
	case "max":
		return value{reg: hi, ty: "i64"}
	}
	// midpoint: lo + (hi - lo) / 2; hi - lo is non-negative and below
	// count(xs), so the halving is a logical shift and nothing overflows.
	d := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, %s", d, hi, lo)
	h := l.b.FreshReg()
	l.b.Emit("%s = lshr i64 %s, 1", h, d)
	m := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, %s", m, lo, h)
	return value{reg: m, ty: "i64"}
}

// positionListCount emits count(list) for the list a position belongs to
// (a List, or a String counted in code points, R-03-STRING-1).
func (l *lowerer) positionListCount(list *parse.IdentExpr) string {
	call := &parse.CallExpr{Func: &parse.IdentExpr{Name: parse.Ident{Name: "count"}},
		Args: []parse.Argument{{Value: list}}}
	if v, ok := l.lowerCollectionCount(call); ok {
		return v.reg
	}
	lv := coerce(l.b, l.lowerExprV(list), "ptr")
	n := l.seqCount(lv)
	return n
}

// isIntegerOrNarrowed reports whether e is an integer expression, or an
// integer optional read after its `?` guard (an @Position(xs) narrowed to
// its position).
func (l *lowerer) isIntegerOrNarrowed(e parse.Expr) bool {
	if l.isIntegerExpr(e) {
		return true
	}
	ti := l.cr.TypeOf[e]
	if ti == nil || ti.Kind != check.TkRef || ti.Elem == nil {
		return false
	}
	switch ti.Elem.Kind {
	case check.TkRange, check.TkByte, check.TkIntegral, check.TkCountable:
		return true
	}
	return false
}
