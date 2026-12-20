package lower

import (
	"math/big"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// Units of measure: the exact conversions `x to U` of an integer or
// `delta` operand (R-02-UNIT-10; check/unit_convert.go). Every other
// conversion reaches the lowerer as ordinary arithmetic. Both paths, the
// OIR emitter and the classic lowerer, read check.ExactConversionOf and
// call these cores on the value of the operand x:
//
//   - ExactBind: the stored integer of x times the constant K, plus the
//     constant C between scales (R-02-SCALE-4), a value of the slot's
//     type, checked against its range (RangeOverflow) as any binding is;
//     K = 1 emits no multiplication and C = 0 no addition;
//   - ExactRound: (N·A + C) / B rounded once in the call's mode, in 256
//     bits;
//   - ExactTry: (N·A + C) / B when B divides N·A + C and it lies in T's
//     range, else NONE.

// exactConversionValue is the value the conversion node stands for: the
// converted value for ExactBind, the operand's own value inside `round` and
// `try`, which compute from it.
func (l *lowerer) exactConversionValue(v value, cv *check.ExactConversion) value {
	if cv.Kind != check.ExactBind {
		return v
	}
	return l.exactBindV(v, cv)
}

// exactStored is x's stored integer at 128 bits: a delta value's count of
// steps, an integer's value.
func (l *lowerer) exactStored(v value, src *check.TypeInfo) string {
	if v.ty == "i128" {
		return v.reg
	}
	if src != nil && src.Kind == check.TkDecimal {
		return coerce(l.b, v, "i128")
	}
	w := l.widenIntTypedI64(v, src)
	r := l.b.FreshReg()
	l.b.Emit("%s = sext i64 %s to i128", r, w)
	return r
}

// exactBindV is ExactBind on the operand's value v.
func (l *lowerer) exactBindV(v value, cv *check.ExactConversion) value {
	r := l.exactStored(v, cv.Src)
	if cv.K.Cmp(big.NewInt(1)) != 0 {
		m := l.b.FreshReg()
		// the checker bounds |N·K| + |C| below 2^127 (E_INTEGER_CEILING)
		l.b.Emit("%s = mul i128 %s, %s", m, r, cv.K.String())
		r = m
	}
	if c := cv.Offset(); c.Sign() != 0 {
		a := l.b.FreshReg()
		l.b.Emit("%s = add i128 %s, %s", a, r, c.String()) // between scales (R-02-SCALE-4)
		r = a
	}
	dst := cv.Target
	if dst.Kind == check.TkDecimal {
		l.emitDeltaRangeCheckNamed(r, dst, "RangeOverflow")
		return value{reg: r, ty: "i128"}
	}
	if lo, hi, ok := boundsI128(dst); ok {
		l.emitI128BoundCheck(r, lo, hi, "RangeOverflow")
	}
	want := ir.LLVMType(dst)
	if want == "i128" {
		return value{reg: r, ty: "i128"}
	}
	t := l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to %s", t, r, want)
	return value{reg: t, ty: want}
}

// exactNumerator is N·A + C at 256 bits.
func (l *lowerer) exactNumerator(v value, cv *check.ExactConversion) string {
	n := l.exactStored(v, cv.Src)
	w := l.b.FreshReg()
	l.b.Emit("%s = sext i128 %s to i256", w, n)
	if cv.A.Cmp(big.NewInt(1)) != 0 {
		m := l.b.FreshReg()
		l.b.Emit("%s = mul i256 %s, %s", m, w, cv.A.String())
		w = m
	}
	if c := cv.Offset(); c.Sign() != 0 {
		a := l.b.FreshReg()
		l.b.Emit("%s = add i256 %s, %s", a, w, c.String()) // between scales (R-02-SCALE-4)
		w = a
	}
	return w
}

// exactRoundV is `round(x to U, mode)` and `round(x to U, to = T, mode =
// m)` on the operand's value v: N·A / B rounded once in mode (the i64
// ordinal), in T's units (whole numbers without T), checked against T.
func (l *lowerer) exactRoundV(v value, cv *check.ExactConversion, mode string) value {
	num := l.exactNumerator(v, cv)
	d := l.b.FreshReg()
	l.b.Emit("%s = add i256 0, %s", d, cv.B.String())
	q := l.emitFitI128(l.emitRoundedDivision(num, d, "i256", mode), "i256")
	if cv.Target != nil {
		if cv.Target.Kind == check.TkDecimal {
			l.emitDeltaRangeCheckNamed(q, cv.Target, "RangeOverflow")
		} else if lo, hi, ok := boundsI128(cv.Target); ok {
			l.emitI128BoundCheck(q, lo, hi, "RangeOverflow")
		}
	}
	return value{reg: q, ty: "i128"}
}

// exactTryV is `T'try(x to U)` on the operand's value v: the optional of
// type optTy, present when B divides N·A and the quotient lies in T.
func (l *lowerer) exactTryV(v value, cv *check.ExactConversion, optTy string) value {
	num := l.exactNumerator(v, cv)
	emit := func(format string, args ...any) string {
		r := l.b.FreshReg()
		l.b.Emit("%s = "+format, append([]any{r}, args...)...)
		return r
	}
	rem := emit("srem i256 %s, %s", num, cv.B.String())
	onGrid := emit("icmp eq i256 %s, 0", rem)
	q := emit("sdiv i256 %s, %s", num, cv.B.String())
	q128 := emit("trunc i256 %s to i128", q)
	back := emit("sext i128 %s to i256", q128)
	fits128 := emit("icmp eq i256 %s, %s", back, q)
	dst := cv.Target
	inRange := "true"
	if dst.Kind == check.TkDecimal {
		inRange = l.emitDeltaInRange(q128, dst)
	} else if lo, hi, ok := boundsI128(dst); ok {
		inRange = l.emitInWindow(q128, "i128", lo.String(), hi.String())
	}
	f1 := emit("and i1 %s, %s", onGrid, fits128)
	fits := emit("and i1 %s, %s", f1, inRange)
	return l.buildOptional(optTy, fits, q128, "i128", ir.LLVMType(dst))
}

// exactRoundOperand is the exact conversion `round`'s operand is, or nil.
func (l *lowerer) exactRoundOperand(x *parse.CallExpr) (parse.Expr, *check.ExactConversion) {
	for i, a := range x.Args {
		if a.Name.Name == "x" || (a.Name.Name == "" && i == 0) {
			if cv := check.ExactConversionOf(l.cr, a.Value); cv != nil && cv.Kind == check.ExactRound {
				return a.Value, cv
			}
			return nil, nil
		}
	}
	return nil, nil
}

// roundModeArg is `round`'s mode argument.
func roundModeArg(x *parse.CallExpr) parse.Expr {
	pos := 0
	var mode parse.Expr
	for _, a := range x.Args {
		switch a.Name.Name {
		case "mode":
			mode = a.Value
		case "":
			if pos == 1 {
				mode = a.Value
			}
			pos++
		}
	}
	return mode
}

// exactRound emits `round(x to U, …)` of an exact conversion on the OIR's
// operands; false when the call is not one.
func (e *oirEmitter) exactRound(in *oir.Instr, call *parse.CallExpr) bool {
	valE, cv := e.l.exactRoundOperand(call)
	if cv == nil {
		return false
	}
	modeE := roundModeArg(call)
	if len(in.Pos) != len(call.Args) || len(in.T) != 1 || modeE == nil {
		e.refuse("round-conversion-form")
	}
	vi, mi := -1, -1
	for i, a := range call.Args {
		switch a.Value {
		case valE:
			vi = i
		case modeE:
			mi = i
		}
	}
	if vi < 0 || mi < 0 {
		e.refuse("round-conversion-args")
	}
	v, _ := e.plain(in.Pos[vi])
	mode := e.l.widenIntTypedI64(e.load(in.Pos[mi]), nil)
	r := e.l.exactRoundV(v, cv, mode)
	if r.ty != e.ll[in.T[0]] {
		r = e.fit(r, cv.Target, e.ti[in.T[0]], e.ll[in.T[0]])
	}
	e.store(in.T[0], r)
	return true
}
