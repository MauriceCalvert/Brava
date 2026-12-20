package lower

import (
	"fmt"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// The JSON mapping of a bounded type (§17.25, R-17-JSON-7..12; finding
// #2320): the lowerer's half. Package Json's codec (ordinary Brava,
// standard_source/Json/json.brava) checks the JSON against the
// schema of T (check.JsonSchema) and exchanges the value with the lowerer
// as a JsonTape, three Lists of leaves in the schema's order:
//
//	words  one word per structural or discrete leaf: a Boolean (0, 1), an
//	       optional's presence (0, 1), a list's count, a union's case index
//	       (0-based, declaration order), an enumeration's stored ordinal, a
//	       code point; on decoding also an integer (two's complement, two
//	       words, high first, for 128-bit storage) and a delta's scaled
//	       value (two words)
//	reals  a digits value (decoding)
//	texts  a String leaf; on encoding also every number, already written
//	       in its JSON form (the f-string form, R-17-FORMAT-2/-3)
//
// Three private intrinsics of package Json reach here:
// json_schema(T) (the schema as a static String), from_tape(T, tape) (the
// value of T a tape spells) and to_tape(value) (the tape of a value). The
// tape decoded here is the Brava codec's own output, built from the same
// schema, so it always fits T; the lowerer still bounds every read by the
// runtime's own List access.

type jtCursor struct {
	words, reals, texts string // the tape's Lists
	wi, ri, ti          string // their read positions (allocas)
}

type jtSink struct {
	words, reals, texts string // the Lists being built
}

func jtNotLowered(what string) {
	panic(fmt.Sprintf("json mapping: %s (finding #2320)", what))
}

// jsonDomainType is the concrete T of a JSON intrinsic call.
func (l *lowerer) jsonDomainType(x *parse.CallExpr, op string) *check.TypeInfo {
	t := check.JsonCallType(l.cr, x, op)
	if (t == nil || t.Kind == check.TkBad) && op == "to_tape" && len(x.Args) > 0 {
		t = l.exprTypeInfo(x.Args[0].Value)
	}
	if t == nil || t.Kind == check.TkBad {
		return nil
	}
	if l.instSubst != nil && openTI(t, 0) {
		t = l.substInstance(t, l.instSubst, 0)
	}
	t = l.lyCanon(t)
	if what := check.JsonUnmapped(t); what != "" {
		jtNotLowered(fmt.Sprintf("%s has no JSON mapping: it holds %s", check.DisplayName(l.cr, t), what))
	}
	return t
}

// lowerJsonCall lowers a JSON intrinsic (old core and OIR alike).
func (l *lowerer) lowerJsonCall(x *parse.CallExpr) (value, bool) {
	op := check.JsonCallOp(l.cr, x)
	switch op {
	case "json_schema", "from_tape", "to_tape":
	default:
		return value{}, false
	}
	t := l.jsonDomainType(x, op)
	if t == nil {
		return value{}, false
	}
	switch op {
	case "json_schema":
		s := l.staticString(check.JsonSchema(t))
		// a fresh String, as every call result is owned
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_seq_clone(ptr %s)", s.reg)
		return value{reg: r, ty: "ptr"}, true
	case "from_tape":
		if len(x.Args) < 2 {
			return value{}, false
		}
		tapeTI := l.cr.TypeOf[x.Args[1].Value]
		if tapeTI == nil {
			tapeTI = l.exprTypeInfo(x.Args[1].Value)
		}
		tape := coerce(l.b, l.lowerExprV(x.Args[1].Value), "ptr")
		gl, ok := l.layoutForTypeInfo(tapeTI)
		if !ok {
			jtNotLowered("the JsonTape group layout")
		}
		c := jtCursor{
			words: l.jtField(gl, tape, "words"),
			reals: l.jtField(gl, tape, "reals"),
			texts: l.jtField(gl, tape, "texts"),
			wi:    l.lyAlloca("i64"), ri: l.lyAlloca("i64"), ti: l.lyAlloca("i64"),
		}
		for _, s := range []string{c.wi, c.ri, c.ti} {
			l.b.Emit("store i64 0, ptr %s", s)
		}
		return l.jtDecode(c, t, 0), true
	default: // to_tape
		if len(x.Args) < 1 {
			return value{}, false
		}
		v := l.lowerExprV(x.Args[0].Value)
		if lt := ir.LLVMType(t); lt != v.ty {
			v = value{reg: coerce(l.b, v, lt), ty: lt}
		}
		tapeTI := l.cr.TypeOf[x]
		gl, ok := l.layoutForTypeInfo(tapeTI)
		if !ok || tapeTI == nil {
			jtNotLowered("the JsonTape group layout")
		}
		elemOf := func(name string) *check.TypeInfo {
			for _, f := range tapeTI.Fields {
				if f.Name == name {
					return seqElemTI(check.AsList(f.Type))
				}
			}
			jtNotLowered("a JsonTape without " + name)
			return nil
		}
		k := jtSink{}
		for _, part := range []struct {
			reg  *string
			name string
		}{{&k.words, "words"}, {&k.reals, "reals"}, {&k.texts, "texts"}} {
			r := l.b.FreshReg()
			l.emitSeqNewDesc(r, l.collDescriptorOf(check.TkSequence, elemOf(part.name)))
			*part.reg = r
		}
		l.jtEncode(k, t, v, 0)
		obj := l.allocObject(gl)
		l.inlineFieldInit(gl, obj)
		for _, f := range []struct{ name, reg string }{{"words", k.words}, {"reals", k.reals}, {"texts", k.texts}} {
			idx, ok := gl.fieldIndex(f.name)
			if !ok {
				jtNotLowered("a JsonTape without " + f.name)
			}
			fp := l.fieldGEP(gl, obj, idx)
			l.b.Emit("store ptr %s, ptr %s", f.reg, fp)
		}
		return value{reg: obj, ty: "ptr"}, true
	}
}

// jtField loads the List field name of the tape object.
func (l *lowerer) jtField(gl groupLayout, obj, name string) string {
	idx, ok := gl.fieldIndex(name)
	if !ok {
		jtNotLowered("a JsonTape without " + name)
	}
	fp := l.fieldGEP(gl, obj, idx)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: fp})
	return r
}

// jtNext reads the next i64 slot of seq at the position in slot.
func (l *lowerer) jtNext(seq, slot string) string {
	i := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: slot})
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "i64 @brava_rt_seq_at(ptr %s, i64 %s)", seq, i)
	n := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", n, i)
	l.b.Emit("store i64 %s, ptr %s", n, slot)
	return r
}

// jtWord reads one word as a value of LLVM type llt.
func (l *lowerer) jtWord(c jtCursor, llt string) value {
	w := l.jtNext(c.words, c.wi)
	switch llt {
	case "i64":
		return value{reg: w, ty: "i64"}
	case "i1":
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, 0", r, w)
		return value{reg: r, ty: "i1"}
	case "i8", "i16", "i32":
		r := l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to %s", r, w, llt)
		return value{reg: r, ty: llt}
	case "i128":
		lo := l.jtNext(c.words, c.wi)
		h := l.b.FreshReg()
		l.b.Emit("%s = zext i64 %s to i128", h, w)
		hs := l.b.FreshReg()
		l.b.Emit("%s = shl i128 %s, 64", hs, h)
		lz := l.b.FreshReg()
		l.b.Emit("%s = zext i64 %s to i128", lz, lo)
		r := l.b.FreshReg()
		l.b.Emit("%s = or i128 %s, %s", r, hs, lz)
		return value{reg: r, ty: "i128"}
	}
	jtNotLowered("a scalar of LLVM type " + llt)
	return vZero
}

// jtDecode builds the value of ti the tape spells from its cursor on.
func (l *lowerer) jtDecode(c jtCursor, ti *check.TypeInfo, depth int) value {
	if depth > 64 {
		jtNotLowered("a type nested too deeply")
	}
	if v := check.AsList(ti); v != nil && v.Kind == check.TkSequence {
		if check.IsCodePointList(v) {
			raw := l.jtNext(c.texts, c.ti)
			p := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %s to ptr", p, raw)
			r := l.b.FreshReg()
			l.emitRTCallAssign(r, "ptr @brava_rt_seq_clone(ptr %s)", p)
			return value{reg: r, ty: "ptr"}
		}
		return l.jtDecodeList(c, v, depth)
	}
	llt := ir.LLVMType(ti)
	switch ti.Kind {
	case check.TkBoolean, check.TkChar, check.TkEnum, check.TkByte, check.TkRange,
		check.TkIntegral, check.TkCountable, check.TkDecimal:
		return l.jtWord(c, llt)
	case check.TkReal:
		raw := l.jtNext(c.reals, c.ri)
		return slotDecode(l.b, raw, "double")
	case check.TkRef:
		return l.jtDecodeOptional(c, ti, depth)
	case check.TkGroup:
		return value{reg: l.jtDecodeGroup(c, ti, depth), ty: "ptr"}
	case check.TkUnion:
		return l.jtDecodeUnion(c, ti, depth)
	}
	jtNotLowered("a type of this kind")
	return vZero
}

func (l *lowerer) jtDecodeOptional(c jtCursor, ti *check.TypeInfo, depth int) value {
	llt := ir.LLVMType(ti)
	slot := l.lyAlloca(llt)
	present := l.jtWord(c, "i1")
	yesL := l.b.FreshLabel("jt_some")
	noL := l.b.FreshLabel("jt_none")
	endL := l.b.FreshLabel("jt_opt")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", present.reg, yesL, noL)
	l.b.StartBlock(yesL)
	iv := l.jtDecode(c, ti.Elem, depth+1)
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

func (l *lowerer) jtDecodeList(c jtCursor, ti *check.TypeInfo, depth int) value {
	elem := seqElemTI(ti)
	n := l.jtNext(c.words, c.wi)
	seq := l.b.FreshReg()
	l.emitSeqNewDesc(seq, l.collDescriptorOf(check.TkSequence, elem))
	iSlot := l.lyAlloca("i64")
	l.b.Emit("store i64 0, ptr %s", iSlot)
	headL := l.b.FreshLabel("jt_list")
	bodyL := l.b.FreshLabel("jt_elem")
	doneL := l.b.FreshLabel("jt_list_end")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	i := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, doneL)
	l.b.StartBlock(bodyL)
	ev := l.jtDecode(c, elem, depth+1)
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

func (l *lowerer) jtDecodeGroup(c jtCursor, ti *check.TypeInfo, depth int) string {
	gl := l.lyGroupLayout(ti)
	obj := l.allocObject(gl)
	l.inlineFieldInit(gl, obj)
	for _, f := range ti.Fields {
		v := l.jtDecode(c, f.Type, depth+1)
		idx, ok := gl.fieldIndex(f.Name)
		if !ok {
			jtNotLowered("a field missing from its struct layout")
		}
		if l.inlineFieldStoreValue(gl, obj, idx, v) {
			l.dropSeq(v) // the field holds its own copy (finding #1940)
			continue
		}
		fp := l.fieldGEP(gl, obj, idx)
		l.storeField(gl, fp, idx, coerce(l.b, v, gl.fieldTypes[idx]))
	}
	return obj
}

func (l *lowerer) jtDecodeUnion(c jtCursor, ut *check.TypeInfo, depth int) value {
	tag := l.jtNext(c.words, c.wi)
	if l.ordinalUnion(ut) {
		// a union of fieldless variants held as its ordinal
		r := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", r, tag)
		return value{reg: r, ty: "ptr"}
	}
	vls := l.lyVariants(ut)
	slot := l.lyAlloca("ptr")
	l.b.Emit("store ptr null, ptr %s", slot)
	endL := l.b.FreshLabel("jt_variant_end")
	for i, vl := range vls {
		hitL := l.b.FreshLabel("jt_variant")
		nextL := l.b.FreshLabel("jt_variant_next")
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", eq, tag, i)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, hitL, nextL)
		l.b.StartBlock(hitL)
		obj := l.allocVariant(vl)
		tp := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 0", tp, vl.typeName, obj)
		l.b.Emit("store %s %d, ptr %s", vl.tagType(), vl.tag, tp)
		for j := range vl.fieldNames {
			fti := l.jtCaseFieldType(ut, vl, i, j)
			v := l.jtDecode(c, fti, depth+1)
			fp := l.variantGEP(vl, obj, j)
			l.storePayload(vl, fp, j, coerce(l.b, v, vl.fieldTypes[j]))
		}
		l.b.Emit("store ptr %s, ptr %s", obj, slot)
		l.b.Emit("br label %%%s", endL)
		l.b.StartBlock(nextL)
	}
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
	r := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: r, Ty: "ptr", Addr: slot})
	return value{reg: r, ty: "ptr"}
}

// jtCaseFieldType is the type of payload field j of case i: a member
// case's one field is the member type itself.
func (l *lowerer) jtCaseFieldType(ut *check.TypeInfo, vl variantLayout, i, j int) *check.TypeInfo {
	if i < len(ut.Cases) && ut.Cases[i].Member {
		if j != 0 || ut.Cases[i].Type == nil {
			jtNotLowered("a union member with more than one payload slot")
		}
		return ut.Cases[i].Type
	}
	if j < len(vl.fieldTypeInfos) && vl.fieldTypeInfos[j] != nil {
		return vl.fieldTypeInfos[j]
	}
	return lyCaseFieldType(ut, i, j)
}

// jtPutWord appends the i64 w to the tape's words.
func (l *lowerer) jtPutWord(k jtSink, w string) {
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", k.words, w)
}

// jtPutText appends the owned String s to the tape's texts.
func (l *lowerer) jtPutText(k jtSink, s string) {
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", k.texts, slotEncode(l.b, value{reg: s, ty: "ptr"}))
}

// jtEncode appends the leaves of v, a value of ti, to the tape.
func (l *lowerer) jtEncode(k jtSink, ti *check.TypeInfo, v value, depth int) {
	if depth > 64 {
		jtNotLowered("a type nested too deeply")
	}
	if lv := check.AsList(ti); lv != nil && lv.Kind == check.TkSequence {
		seq := coerce(l.b, v, "ptr")
		if check.IsCodePointList(lv) {
			r := l.b.FreshReg()
			l.emitRTCallAssign(r, "ptr @brava_rt_seq_clone(ptr %s)", seq)
			l.jtPutText(k, r)
			return
		}
		l.jtEncodeList(k, lv, seq, depth)
		return
	}
	switch ti.Kind {
	case check.TkBoolean, check.TkChar, check.TkEnum:
		w := l.b.FreshReg()
		switch v.ty {
		case "i64":
			w = v.reg
		case "i1", "i8", "i16", "i32":
			l.b.Emit("%s = zext %s %s to i64", w, v.ty, v.reg)
		default:
			w = coerce(l.b, v, "i64")
		}
		l.jtPutWord(k, w)
	case check.TkByte, check.TkRange, check.TkIntegral, check.TkCountable, check.TkDecimal, check.TkReal:
		if s, ok := l.singleToString(v, ti); ok {
			l.jtPutText(k, s.reg)
			return
		}
		s := l.formatValue(nil, ti, v)
		l.jtPutText(k, s.reg)
	case check.TkRef:
		present := l.lyPresentFlag(v)
		z := l.b.FreshReg()
		l.b.Emit("%s = zext i1 %s to i64", z, present)
		l.jtPutWord(k, z)
		yesL := l.b.FreshLabel("jt_some")
		endL := l.b.FreshLabel("jt_opt")
		l.b.Emit("br i1 %s, label %%%s, label %%%s", present, yesL, endL)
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
		l.jtEncode(k, ti.Elem, iv, depth+1)
		l.b.Emit("br label %%%s", endL)
		l.b.StartBlock(endL)
	case check.TkGroup:
		gl := l.lyGroupLayout(ti)
		obj := coerce(l.b, v, "ptr")
		for _, f := range ti.Fields {
			idx, ok := gl.fieldIndex(f.Name)
			if !ok {
				jtNotLowered("a field missing from its struct layout")
			}
			fp := l.fieldGEP(gl, obj, idx)
			r := l.loadField(gl, fp, idx, nil)
			l.jtEncode(k, f.Type, value{reg: r, ty: gl.fieldTypes[idx]}, depth+1)
		}
	case check.TkUnion:
		l.jtEncodeUnion(k, ti, coerce(l.b, v, "ptr"), depth)
	default:
		jtNotLowered("a type of this kind")
	}
}

func (l *lowerer) jtEncodeList(k jtSink, ti *check.TypeInfo, seq string, depth int) {
	elem := seqElemTI(ti)
	n := l.b.FreshReg()
	l.emitRTCallAssign(n, "i64 @brava_rt_seq_length(ptr %s)", seq)
	l.jtPutWord(k, n)
	iSlot := l.lyAlloca("i64")
	l.b.Emit("store i64 0, ptr %s", iSlot)
	headL := l.b.FreshLabel("jt_list")
	bodyL := l.b.FreshLabel("jt_elem")
	doneL := l.b.FreshLabel("jt_list_end")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	i := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, doneL)
	l.b.StartBlock(bodyL)
	raw := l.b.FreshReg()
	l.emitRTCallAssign(raw, "i64 @brava_rt_seq_at(ptr %s, i64 %s)", seq, i)
	ev := slotDecode(l.b, raw, ir.LLVMType(elem))
	l.jtEncode(k, elem, ev, depth+1)
	inc := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", inc, i)
	l.b.Emit("store i64 %s, ptr %s", inc, iSlot)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
}

func (l *lowerer) jtEncodeUnion(k jtSink, ut *check.TypeInfo, u string, depth int) {
	if l.ordinalUnion(ut) {
		w := l.b.FreshReg()
		l.b.Emit("%s = ptrtoint ptr %s to i64", w, u)
		l.jtPutWord(k, w)
		return
	}
	vls := l.lyVariants(ut)
	tag := l.unionTag(ut, u)
	endL := l.b.FreshLabel("jt_variant_end")
	for i, vl := range vls {
		hitL := l.b.FreshLabel("jt_variant")
		nextL := l.b.FreshLabel("jt_variant_next")
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", eq, tag, vl.tag)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, hitL, nextL)
		l.b.StartBlock(hitL)
		l.jtPutWord(k, fmt.Sprintf("%d", i))
		for j := range vl.fieldNames {
			fti := l.jtCaseFieldType(ut, vl, i, j)
			fp := l.variantGEP(vl, u, j)
			r := l.loadPayload(vl, fp, j, nil)
			l.jtEncode(k, fti, value{reg: r, ty: vl.fieldTypes[j]}, depth+1)
		}
		l.b.Emit("br label %%%s", endL)
		l.b.StartBlock(nextL)
	}
	l.b.Emit("br label %%%s", endL)
	l.b.StartBlock(endL)
}
