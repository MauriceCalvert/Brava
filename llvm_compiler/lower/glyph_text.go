package lower

import (
	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// lowerGlyphTextCall lowers Discrete.to_text(xs) and
// Discrete.from_text(s, to = T) for a glyph enumeration T (R-02-GLYPH-6,
// R-17-DISC-4, finding #673): to_text is the String of the members'
// glyphs; from_text is the List of the members whose glyphs s holds, or
// NONE (a null List) at the first code point that is no glyph of T.
func (l *lowerer) lowerGlyphTextCall(x *parse.CallExpr) (value, bool) {
	name := ""
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		if sym := l.cr.Refs[f]; sym != nil && check.IsPackageMember(sym, "Discrete") {
			name = f.Name.Name
		}
	case *parse.MemberExpr:
		if obj, ok := f.Object.(*parse.IdentExpr); ok && obj.Name.Name == "Discrete" {
			name = f.Member.Name
		}
	}
	switch name {
	case "to_text":
		if len(x.Args) != 1 {
			return value{}, false
		}
		lt := l.exprTypeInfo(x.Args[0].Value)
		for lt != nil && lt.Kind == check.TkRef {
			lt = lt.Elem
		}
		et := sequenceElemType(lt)
		if et == nil || et.Kind != check.TkEnum {
			return value{}, false
		}
		seq := coerce(l.b, l.lowerExprV(x.Args[0].Value), "ptr")
		cps := l.b.FreshReg()
		l.emitSeqNewRawTag(cps, textSlotTag)
		l.emitSeqLoop(seq, func(elem string) {
			cp := l.glyphCodeOf(elem, et)
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", cps, cp)
		})
		return value{reg: cps, ty: "ptr"}, true // the new List of code points is the String
	case "from_text":
		if len(x.Args) != 2 {
			return value{}, false
		}
		// The element type is the type the `to` argument names.
		var et *check.TypeInfo
		if id, ok := x.Args[1].Value.(*parse.IdentExpr); ok {
			if sym := l.cr.Refs[id]; sym != nil && sym.Kind == check.SymType {
				et = sym.Type
			}
		}
		if et == nil || et.Kind != check.TkEnum {
			return value{}, false
		}
		s := coerce(l.b, l.lowerExprV(x.Args[0].Value), "ptr")
		out := l.b.FreshReg()
		l.emitSeqNewRawTag(out, slotTagOf(et))
		okSlot := l.b.FreshReg()
		l.b.Emit("%s = alloca i1", okSlot)
		l.b.Emit("store i1 true, ptr %s", okSlot)
		it := l.b.FreshReg()
		l.emitRTCallAssign(it, "ptr @brava_rt_seq_iterator(ptr %s)", s)
		head := l.b.FreshLabel("ftext_head")
		body := l.b.FreshLabel("ftext_body")
		bad := l.b.FreshLabel("ftext_bad")
		next := l.b.FreshLabel("ftext_next")
		done := l.b.FreshLabel("ftext_done")
		l.b.Emit("br label %%%s", head)
		l.b.StartBlock(head)
		more := l.b.FreshReg()
		l.emitRTCallAssign(more, "i1 @brava_rt_seq_iter_has_next(ptr %s)", it)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", more, body, done)
		l.b.StartBlock(body)
		c := l.b.FreshReg()
		l.emitRTCallAssign(c, "i64 @brava_rt_seq_iter_next(ptr %s)", it)
		found, ord := "false", "0"
		for i := range et.EnumNames {
			code := glyphCode(et, i)
			if code < 0 {
				continue
			}
			eq := l.b.FreshReg()
			l.b.Emit("%s = icmp eq i64 %s, %d", eq, c, code)
			o := l.b.FreshReg()
			l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", o, eq, i, ord)
			f := l.b.FreshReg()
			l.b.Emit("%s = or i1 %s, %s", f, found, eq)
			found, ord = f, o
		}
		l.b.Emit("br i1 %s, label %%%s, label %%%s", found, next, bad)
		l.b.StartBlock(next)
		l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", out, ord)
		l.b.Emit("br label %%%s", head)
		l.b.StartBlock(bad)
		l.b.Emit("store i1 false, ptr %s", okSlot)
		l.b.Emit("br label %%%s", done)
		l.b.StartBlock(done)
		okv := l.b.FreshReg()
		l.b.EmitLoad(ir.Load{Dst: okv, Ty: "i1", Addr: okSlot})
		r := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, ptr %s, ptr null", r, okv, out)
		return value{reg: r, ty: "ptr"}, true
	}
	return value{}, false
}

// glyphCode is the code point of member i of the glyph (or code)
// enumeration t, or -1 when the member has none.
func glyphCode(t *check.TypeInfo, i int) int64 {
	switch {
	case t.EnumCodes != nil && i < len(t.EnumCodes):
		return t.EnumCodes[i]
	case i < len(t.EnumGlyphs) && t.EnumGlyphs[i] != "":
		return int64([]rune(t.EnumGlyphs[i])[0])
	}
	return -1
}

// glyphCodeOf maps the ordinal register ord (i64) of a value of the glyph
// enumeration t to its code point (a select chain, as CodePoint(b)).
func (l *lowerer) glyphCodeOf(ord string, t *check.TypeInfo) string {
	r := "0"
	for i := range t.EnumNames {
		code := glyphCode(t, i)
		if code < 0 {
			continue
		}
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", eq, ord, i)
		o := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", o, eq, code, r)
		r = o
	}
	return r
}

// emitSeqLoop emits a loop over the i64 slots of the List seq, calling
// body with each slot's register.
func (l *lowerer) emitSeqLoop(seq string, body func(elem string)) {
	n := l.seqCount(seq)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)
	head := l.b.FreshLabel("seqloop_head")
	bodyL := l.b.FreshLabel("seqloop_body")
	done := l.b.FreshLabel("seqloop_done")
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(head)
	i := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, done)
	l.b.StartBlock(bodyL)
	e := l.seqAt(seq, i)
	body(e)
	i2 := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", i2, i)
	l.b.Emit("store i64 %s, ptr %s", i2, iSlot)
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(done)
}
