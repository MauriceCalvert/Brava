package lower

import (
	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
	"bravac/parse"
)

// glyphTextCall is Discrete.to_text(xs) / Discrete.from_text(s, to = T)
// of a glyph enumeration T (R-02-GLYPH-6, R-17-DISC-4; the old path's
// lowerGlyphTextCall) on the OIR's operands: to_text is the String of
// the members' glyphs; from_text is the List of the members whose glyphs
// s holds, or NONE at the first code point that is no glyph of T. Every
// operand is borrowed; the result is owned (D-RC-12). The working seqs
// are the operation's own, freed before it ends; a raise of an append
// (AllocationFailure) gives them back (p6Own).
func (e *oirEmitter) glyphTextCall(in *oir.Instr, call *parse.CallExpr, name string) bool {
	l := e.l
	if !isDiscreteCallee(l, call) {
		return false
	}
	loop := func(seq string, body func(elem string)) {
		n := l.seqCount(seq)
		iSlot := l.lyAlloca("i64")
		e.emit("store i64 0, ptr %s", iSlot)
		head, bodyL, done := l.b.FreshLabel("gtext_head"), l.b.FreshLabel("gtext_body"), l.b.FreshLabel("gtext_done")
		e.emit("br label %%%s", head)
		l.b.StartBlock(head)
		i := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
		more := e.reg()
		e.emit("%s = icmp slt i64 %s, %s", more, i, n)
		e.emit("br i1 %s, label %%%s, label %%%s", more, bodyL, done)
		l.b.StartBlock(bodyL)
		x := l.seqAt(seq, i)
		body(x)
		i2 := e.reg()
		e.emit("%s = add i64 %s, 1", i2, i)
		e.emit("store i64 %s, ptr %s", i2, iSlot)
		e.emit("br label %%%s", head)
		l.b.StartBlock(done)
	}
	switch name {
	case "to_text":
		if len(in.Pos) != 1 || len(in.T) != 1 || e.ll[in.T[0]] != "ptr" || e.ll[in.Pos[0]] != "ptr" || e.frame[in.Pos[0]] != nil {
			e.refuse("to_text-form")
		}
		// (a narrowed `@List(T)` read under its `?` guard: the List, plain)
		seq, lt := e.plain(in.Pos[0])
		if lt != nil && lt.Kind == check.TkRef && seq.ty == "ptr" {
			lt = lt.Elem
		}
		et := setElemType(lt)
		if lt == nil || lt.Kind != check.TkSequence || et == nil || et.Kind != check.TkEnum || seq.ty != "ptr" {
			e.refuse("to_text-of-%s", typeName(lt))
		}
		cps := e.reg()
		l.emitSeqNewRawTag(cps, textSlotTag)
		e.p6Own(func() { l.emitRTCall("void @brava_rt_seq_free(ptr %s)", cps) })
		loop(seq.reg, func(elem string) {
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", cps, l.glyphCodeOf(elem, et))
		})
		// the new List of code points is the String (R-03-STRING-4)
		e.p6OwnEnd()
		e.store(in.T[0], value{reg: cps, ty: "ptr"})
		return true
	case "from_text":
		if len(in.Pos) != 2 || len(in.T) != 1 || e.ll[in.T[0]] != "ptr" || in.Pos[1] < 0 || e.witness[in.Pos[1]] == nil {
			e.refuse("from_text-form")
		}
		et := e.witness[in.Pos[1]].Type
		rt := e.ti[in.T[0]]
		if et == nil || et.Kind != check.TkEnum || rt == nil || rt.Kind != check.TkRef || rt.Elem == nil || rt.Elem.Kind != check.TkSequence {
			e.refuse("from_text-of-%s", typeName(et))
		}
		s, st := e.plain(in.Pos[0])
		if !check.IsCodePointList(check.AsList(st)) || s.ty != "ptr" {
			e.refuse("from_text-text")
		}
		cps := s.reg // a String is the List of its code points, read in place
		out := e.reg()
		l.emitSeqNew(out, rt.Elem)
		e.p6Own(func() { e.drop(value{reg: out, ty: "ptr"}, rt.Elem) })
		okSlot := l.lyAlloca("i1")
		e.emit("store i1 true, ptr %s", okSlot)
		loop(cps, func(c string) {
			found, ord := "false", "0"
			for i := range et.EnumNames {
				code := glyphCode(et, i)
				if code < 0 {
					continue
				}
				eq := e.reg()
				e.emit("%s = icmp eq i64 %s, %d", eq, c, code)
				o := e.reg()
				e.emit("%s = select i1 %s, i64 %d, i64 %s", o, eq, i, ord)
				f := e.reg()
				e.emit("%s = or i1 %s, %s", f, found, eq)
				found, ord = f, o
			}
			addL, badL, joinL := l.b.FreshLabel("ftext_add"), l.b.FreshLabel("ftext_bad"), l.b.FreshLabel("ftext_join")
			e.emit("br i1 %s, label %%%s, label %%%s", found, addL, badL)
			l.b.StartBlock(addL)
			l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", out, ord)
			e.emit("br label %%%s", joinL)
			l.b.StartBlock(badL)
			e.emit("store i1 false, ptr %s", okSlot)
			e.emit("br label %%%s", joinL)
			l.b.StartBlock(joinL)
		})
		e.p6OwnEnd()
		okv := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: okv, Ty: "i1", Addr: okSlot})
		// NONE when some code point is no glyph of T: the List built so
		// far is given back
		okL, noneL, jn := l.b.FreshLabel("ftext_ok"), l.b.FreshLabel("ftext_none"), l.b.FreshLabel("ftext_end")
		e.emit("br i1 %s, label %%%s, label %%%s", okv, okL, noneL)
		l.b.StartBlock(okL)
		e.store(in.T[0], value{reg: out, ty: "ptr"})
		e.emit("br label %%%s", jn)
		l.b.StartBlock(noneL)
		e.drop(value{reg: out, ty: "ptr"}, rt.Elem)
		e.emit("store ptr null, ptr %s", e.slot[in.T[0]])
		e.emit("br label %%%s", jn)
		l.b.StartBlock(jn)
		return true
	}
	return false
}

// isDiscreteCallee: the call names Discrete's function, bare (after `use
// Discrete`) or qualified.
func isDiscreteCallee(l *lowerer, call *parse.CallExpr) bool {
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		sym := l.cr.Refs[f]
		return sym != nil && check.IsPackageMember(sym, "Discrete")
	case *parse.MemberExpr:
		obj, ok := f.Object.(*parse.IdentExpr)
		if !ok || obj.Name.Name != "Discrete" {
			return false
		}
		ps := l.cr.Refs[obj]
		return ps != nil && ps.Kind == check.SymPackage
	}
	return false
}
