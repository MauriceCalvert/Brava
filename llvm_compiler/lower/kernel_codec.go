package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// Kernel's compiler primitives (§17.48, standard_source/Kernel/kernel.brava):
//
//   - encoded_words(input: K) return List(KernelWord): K in the word layout
//     of R-17-KERNEL-9, the buffer a GPU reads at binding 0;
//   - encoded_textures(input: K) return List(Raster): the Raster members of
//     K, in declaration order (the textures at bindings 2 + i);
//   - decoded_input(shade, words, textures) return K: K again, from those
//     words and textures (the CPU runner reads its input from the very
//     words a GPU reads, R-17-KERNEL-11);
//   - compiled_kernel(f): evaluated by the compile-time evaluator only
//     (check.cteKernelPrimitive); never run.
//
// Each is lowered per K, in the instance of the generic Kernel function
// that calls it. Words are the 32-bit two's-complement or unsigned values
// held in KernelWord (0 .. 2**32 - 1) slots.
//
// Kernel's CPU runner (kernelRunnerRecord) is the closure record the
// compile-time value of `compiled_kernel(f)` carries: its code calls the
// instance of Kernel's run_input over f's K with f's own constant closure
// record, so the per-pixel call of f inside Image.render is a call of a
// known function (inlined by LLVM).

// kernelWordCount is the number of words a value of type ti occupies in
// the input buffer (R-17-KERNEL-9).
func kernelWordCount(ti *check.TypeInfo) int64 {
	ti = check.AsList(ti)
	switch {
	case ti == nil:
		return 0
	case kernelRaster(ti):
		return 0
	case ti.Kind == check.TkGroup:
		var n int64
		for _, f := range ti.Fields {
			n += kernelWordCount(f.Type)
		}
		return n
	case ti.Kind == check.TkUnion:
		var most int64
		for _, c := range ti.Cases {
			var n int64
			if c.Member || c.Type != nil {
				n = kernelWordCount(c.Type)
			}
			for _, f := range c.Fields {
				n += kernelWordCount(f.Type)
			}
			if n > most {
				most = n
			}
		}
		return 1 + most
	case ti.Kind == check.TkSequence && ti.BoundedCap > 0:
		return 1 + ti.BoundedCap*kernelWordCount(seqElemTI(ti))
	}
	return 1
}

// kernelRaster reports Image's Raster class.
func kernelRaster(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkClass && ti.ClassName == "Raster"
}

// kernelSigned reports a scalar whose words are two's complement.
func kernelSigned(ti *check.TypeInfo) bool {
	switch ti.Kind {
	case check.TkDecimal:
		lo, _ := ti.DecimalUnits()
		return lo.Sign() < 0
	case check.TkRange, check.TkIntegral, check.TkCountable:
		lo, _, ok := check.LayoutScalarBounds(ti)
		return ok && lo.Sign() < 0
	}
	return false
}

// lowerKernelPrimitive lowers a call of one of Kernel's primitives.
func (l *lowerer) lowerKernelPrimitive(x *parse.CallExpr, op string) (value, bool) {
	arg := func(i int) value {
		if i >= len(x.Args) {
			panic(fmt.Sprintf("lower: Kernel.%s with %d arguments", op, len(x.Args)))
		}
		return l.lowerExprV(x.Args[i].Value)
	}
	switch op {
	case "encoded_words", "encoded_textures":
		kt := l.cr.TypeOf[x.Args[0].Value]
		v := arg(0)
		if kt == nil || hasTypeParam(kt) || kt.Kind == check.TkTypeParam {
			return value{reg: "null", ty: "ptr"}, true // an erased body: never run
		}
		fn := l.kernelCodecFn(op, kt, seqElemTI(l.cr.TypeOf[x]))
		r := l.b.FreshReg()
		l.b.Emit("%s = call ptr %s(%s %s)", r, fn, ir.LLVMType(kt), coerce(l.b, v, ir.LLVMType(kt)))
		return value{reg: r, ty: "ptr"}, true
	case "decoded_input":
		// K from the kernel function's type: the call's own type is the
		// callee's signature node, never overwritten by the instance
		var kt *check.TypeInfo
		if ft := l.cr.TypeOf[x.Args[0].Value]; ft != nil && ft.Kind == check.TkFunc && len(ft.Params) == 2 {
			kt = ft.Params[1]
		}
		words := coerce(l.b, arg(1), "ptr")
		textures := coerce(l.b, arg(2), "ptr")
		if kt == nil || hasTypeParam(kt) || kt.Kind == check.TkTypeParam {
			return value{reg: "null", ty: "ptr"}, true // an erased body: never run
		}
		fn := l.kernelCodecFn(op, kt, nil)
		ty := ir.LLVMType(kt)
		r := l.b.FreshReg()
		l.b.Emit("%s = call %s %s(ptr %s, ptr %s)", r, ty, fn, words, textures)
		return value{reg: r, ty: ty}, true
	case "compiled_kernel":
		// evaluated at compile time only (the constant Kernel.shader
		// initialises); the erased body of `shader` is never run
		return value{reg: "null", ty: "ptr"}, true
	}
	return value{}, false
}

// kernelCodecFn returns (emitting on first use) the function of one of
// Kernel's primitives over the input type kt: the words or the textures
// of a K, `ptr (K)`, or its decoder, `K (ptr words, ptr textures)`. A
// function of its own, as Layout's codecs are: the value it makes is a
// call's fresh result to the caller's ownership check (W3).
func (l *lowerer) kernelCodecFn(op string, kt, elem *check.TypeInfo) string {
	key := op + "|" + l.instanceTypeName(kt)
	if l.kernelRunners == nil {
		l.kernelRunners = map[string]bool{}
	}
	name := "@\"__brava_kernel." + sanitizeTypeName(key) + "\""
	if l.kernelRunners[name] {
		return name
	}
	l.kernelRunners[name] = true
	ty := ir.LLVMType(kt)
	saveFn, saveBlk := l.b.Fn, l.b.Block
	defer func() { l.b.Fn, l.b.Block = saveFn, saveBlk }()
	switch op {
	case "decoded_input":
		l.b.NewFunction(fmt.Sprintf("internal %s %s(ptr %%k.words, ptr %%k.textures)", ty, name), name)
		l.b.StartBlock("entry")
		pos := l.lyAlloca("i64")
		l.b.Emit("store i64 0, ptr %s", pos)
		tex := l.lyAlloca("i64")
		l.b.Emit("store i64 0, ptr %s", tex)
		v := l.kernelDecode(kernelDec{words: "%k.words", textures: "%k.textures", pos: pos, tex: tex}, kt)
		l.b.Emit("ret %s %s", ty, coerce(l.b, v, ty))
	default:
		l.b.NewFunction(fmt.Sprintf("internal ptr %s(%s %%k.v)", name, ty), name)
		l.b.StartBlock("entry")
		seq := l.b.FreshReg()
		l.emitSeqNewDesc(seq, l.collDescriptorOf(check.TkSequence, elem))
		if op == "encoded_words" {
			l.kernelEncode(seq, kt, value{reg: "%k.v", ty: ty})
		} else {
			l.kernelTextures(seq, kt, value{reg: "%k.v", ty: ty})
		}
		l.b.Emit("ret ptr %s", seq)
	}
	return name
}

// kernelAppend appends the word w (an i64 holding 0 .. 2**32 - 1).
func (l *lowerer) kernelAppend(seq, w string) {
	l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", seq, w)
}

// kernelWordOf is the word of the scalar v of type ti.
func (l *lowerer) kernelWordOf(ti *check.TypeInfo, v value) string {
	var wide string
	switch v.ty {
	case "i128":
		t := l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to i64", t, v.reg)
		wide = t
	case "i64":
		wide = v.reg
	default:
		wide = coerce(l.b, v, "i64") // Boolean, Byte, enumeration: zero-extended
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = and i64 %s, 4294967295", r, wide)
	return r
}

// kernelEncode appends the words of v (type ti) to seq.
func (l *lowerer) kernelEncode(seq string, ti *check.TypeInfo, v value) {
	ti = check.AsList(ti)
	switch {
	case kernelRaster(ti):
		return
	case ti.Kind == check.TkGroup:
		gl, ok := l.layoutForTypeInfo(ti)
		if !ok {
			panic("lower: Kernel input group without a layout")
		}
		obj := coerce(l.b, v, "ptr")
		for _, f := range ti.Fields {
			idx, ok := gl.fieldIndex(f.Name)
			if !ok {
				panic("lower: Kernel input field missing from its layout")
			}
			fp := l.fieldGEP(gl, obj, idx)
			r := l.loadField(gl, fp, idx, nil)
			l.kernelEncode(seq, l.instFieldType(ti, f.Type), value{reg: r, ty: gl.fieldTypes[idx]})
		}
	case ti.Kind == check.TkUnion:
		l.kernelEncodeUnion(seq, ti, coerce(l.b, v, "ptr"))
	case ti.Kind == check.TkSequence && ti.BoundedCap > 0:
		elem := seqElemTI(ti)
		s := coerce(l.b, v, "ptr")
		n := l.seqCount(s)
		l.kernelAppend(seq, n)
		i := l.lyAlloca("i64")
		l.b.Emit("store i64 0, ptr %s", i)
		head, body, done := l.b.FreshLabel("k_enc_list"), l.b.FreshLabel("k_enc_elem"), l.b.FreshLabel("k_enc_list_end")
		l.b.Emit("br label %%%s", head)
		l.b.StartBlock(head)
		iv := l.b.FreshReg()
		l.b.Emit("%s = load i64, ptr %s", iv, i)
		more := l.b.FreshReg()
		l.b.Emit("%s = icmp slt i64 %s, %s", more, iv, n)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", more, body, done)
		l.b.StartBlock(body)
		raw := l.seqAt(s, iv)
		l.kernelEncode(seq, elem, slotDecode(l.b, raw, ir.LLVMType(elem)))
		inc := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, 1", inc, iv)
		l.b.Emit("store i64 %s, ptr %s", inc, i)
		l.b.Emit("br label %%%s", head)
		l.b.StartBlock(done)
		// the unused slots: (N - n) * words(T) zero words
		pad := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %d, %s", pad, ti.BoundedCap, n)
		zeros := l.b.FreshReg()
		l.b.Emit("%s = mul i64 %s, %d", zeros, pad, kernelWordCount(elem))
		l.kernelZeros(seq, zeros)
	default:
		l.kernelAppend(seq, l.kernelWordOf(ti, v))
	}
}

// kernelZeros appends n (a register or a literal) zero words.
func (l *lowerer) kernelZeros(seq, n string) {
	if n == "0" {
		return
	}
	i := l.lyAlloca("i64")
	l.b.Emit("store i64 0, ptr %s", i)
	head, body, done := l.b.FreshLabel("k_zero"), l.b.FreshLabel("k_zero_word"), l.b.FreshLabel("k_zero_end")
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(head)
	iv := l.b.FreshReg()
	l.b.Emit("%s = load i64, ptr %s", iv, i)
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, iv, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, body, done)
	l.b.StartBlock(body)
	l.kernelAppend(seq, "0")
	inc := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", inc, iv)
	l.b.Emit("store i64 %s, ptr %s", inc, i)
	l.b.Emit("br label %%%s", head)
	l.b.StartBlock(done)
}

// kernelUnionOrdinal is the 0-based ordinal of the variant of the union
// value u.
func (l *lowerer) kernelUnionOrdinal(ut *check.TypeInfo, u string) string {
	if l.ordinalUnion(ut) {
		r := l.b.FreshReg()
		l.b.Emit("%s = ptrtoint ptr %s to i64", r, u)
		return r
	}
	tag := l.unionTag(ut, u)
	out := "0"
	for i, vl := range l.lyVariants(ut) {
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", eq, tag, vl.tag)
		s := l.b.FreshReg()
		l.b.Emit("%s = select i1 %s, i64 %d, i64 %s", s, eq, i, out)
		out = s
	}
	return out
}

// kernelEncodeUnion appends a union's ordinal and its variant's members,
// padded with zero words to the largest variant's.
func (l *lowerer) kernelEncodeUnion(seq string, ut *check.TypeInfo, u string) {
	ord := l.kernelUnionOrdinal(ut, u)
	l.kernelAppend(seq, ord)
	most := kernelWordCount(ut) - 1
	if l.ordinalUnion(ut) {
		l.kernelZeros(seq, fmt.Sprintf("%d", most))
		return
	}
	done := l.b.FreshLabel("k_enc_union_end")
	for i, vl := range l.lyVariants(ut) {
		hit, next := l.b.FreshLabel("k_enc_variant"), l.b.FreshLabel("k_enc_variant_next")
		eq := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i64 %s, %d", eq, ord, i)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, hit, next)
		l.b.StartBlock(hit)
		var used int64
		for j := range vl.fieldNames {
			fti := kernelVariantField(ut, vl, i, j)
			fp := l.variantGEP(vl, u, j)
			r := l.loadPayload(vl, fp, j, nil)
			l.kernelEncode(seq, fti, value{reg: r, ty: vl.fieldTypes[j]})
			used += kernelWordCount(fti)
		}
		l.kernelZeros(seq, fmt.Sprintf("%d", most-used))
		l.b.Emit("br label %%%s", done)
		l.b.StartBlock(next)
	}
	l.b.Emit("br label %%%s", done)
	l.b.StartBlock(done)
}

// kernelVariantField is the type of payload field j of variant i.
func kernelVariantField(ut *check.TypeInfo, vl variantLayout, i, j int) *check.TypeInfo {
	if j < len(vl.fieldTypeInfos) && vl.fieldTypeInfos[j] != nil {
		return vl.fieldTypeInfos[j]
	}
	if c := ut.Cases[i]; (c.Member || c.Type != nil) && j == 0 {
		return c.Type
	}
	return lyCaseFieldType(ut, i, j)
}

// kernelTextures appends, retained, the Raster members of v (type ti) to
// seq, in declaration order.
func (l *lowerer) kernelTextures(seq string, ti *check.TypeInfo, v value) {
	ti = check.AsList(ti)
	switch {
	case kernelRaster(ti):
		p := coerce(l.b, v, "ptr")
		l.walkHeld("retain", value{reg: p, ty: "ptr"}, ti)
		w := l.b.FreshReg()
		l.b.Emit("%s = ptrtoint ptr %s to i64", w, p)
		l.kernelAppend(seq, w)
	case ti.Kind == check.TkGroup:
		if !kernelHoldsRaster(ti) {
			return
		}
		gl, _ := l.layoutForTypeInfo(ti)
		obj := coerce(l.b, v, "ptr")
		for _, f := range ti.Fields {
			ft := l.instFieldType(ti, f.Type)
			if !kernelHoldsRaster(ft) {
				continue
			}
			idx, _ := gl.fieldIndex(f.Name)
			fp := l.fieldGEP(gl, obj, idx)
			r := l.loadField(gl, fp, idx, nil)
			l.kernelTextures(seq, ft, value{reg: r, ty: gl.fieldTypes[idx]})
		}
	}
}

// kernelHoldsRaster reports a type with a Raster member (a group's, at any
// depth the eligibility rules allow: R-11-KERNEL-3 keeps them direct).
func kernelHoldsRaster(ti *check.TypeInfo) bool {
	ti = check.AsList(ti)
	if kernelRaster(ti) {
		return true
	}
	if ti != nil && ti.Kind == check.TkGroup {
		for _, f := range ti.Fields {
			if kernelHoldsRaster(f.Type) {
				return true
			}
		}
	}
	return false
}

// kernelDec is the state of a decode: the words and textures read, and
// the slots of the next word's and next texture's 0-based positions.
type kernelDec struct {
	words, textures, pos, tex string
}

// kernelNextWord reads the next word, as an i64 holding 0 .. 2**32 - 1.
func (l *lowerer) kernelNextWord(d kernelDec) string {
	p := l.b.FreshReg()
	l.b.Emit("%s = load i64, ptr %s", p, d.pos)
	w := l.seqAt(d.words, p)
	n := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, 1", n, p)
	l.b.Emit("store i64 %s, ptr %s", n, d.pos)
	return w
}

// kernelSkip advances the word position by n (a register or literal).
func (l *lowerer) kernelSkip(d kernelDec, n string) {
	if n == "0" {
		return
	}
	p := l.b.FreshReg()
	l.b.Emit("%s = load i64, ptr %s", p, d.pos)
	q := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, %s", q, p, n)
	l.b.Emit("store i64 %s, ptr %s", q, d.pos)
}

// kernelScalarOf is the scalar of type ti a word holds.
func (l *lowerer) kernelScalarOf(ti *check.TypeInfo, w string) value {
	ty := ir.LLVMType(ti)
	if kernelSigned(ti) {
		t := l.b.FreshReg()
		l.b.Emit("%s = trunc i64 %s to i32", t, w)
		r := l.b.FreshReg()
		l.b.Emit("%s = sext i32 %s to %s", r, t, ty)
		return value{reg: r, ty: ty}
	}
	switch ty {
	case "i64":
		return value{reg: w, ty: ty}
	case "i128":
		r := l.b.FreshReg()
		l.b.Emit("%s = zext i64 %s to i128", r, w)
		return value{reg: r, ty: ty}
	case "i1":
		r := l.b.FreshReg()
		l.b.Emit("%s = icmp ne i64 %s, 0", r, w)
		return value{reg: r, ty: ty}
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i64 %s to %s", r, w, ty)
	return value{reg: r, ty: ty}
}

// kernelDecode reads a value of type ti; a group, union or List is fresh
// and owned, a Raster retained.
func (l *lowerer) kernelDecode(d kernelDec, ti *check.TypeInfo) value {
	ti = check.AsList(ti)
	switch {
	case kernelRaster(ti):
		t := l.b.FreshReg()
		l.b.Emit("%s = load i64, ptr %s", t, d.tex)
		raw := l.seqAt(d.textures, t)
		n := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, 1", n, t)
		l.b.Emit("store i64 %s, ptr %s", n, d.tex)
		p := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", p, raw)
		l.walkHeld("retain", value{reg: p, ty: "ptr"}, ti)
		return value{reg: p, ty: "ptr"}
	case ti.Kind == check.TkGroup:
		gl, ok := l.layoutForTypeInfo(ti)
		if !ok {
			panic("lower: Kernel input group without a layout")
		}
		obj := l.allocObject(gl)
		l.inlineFieldInit(gl, obj)
		for _, f := range ti.Fields {
			idx, _ := gl.fieldIndex(f.Name)
			v := l.kernelDecode(d, l.instFieldType(ti, f.Type))
			if l.inlineFieldStoreValue(gl, obj, idx, v) {
				l.dropSeq(v)
				continue
			}
			fp := l.fieldGEP(gl, obj, idx)
			l.storeField(gl, fp, idx, coerce(l.b, v, gl.fieldTypes[idx]))
		}
		return value{reg: obj, ty: "ptr"}
	case ti.Kind == check.TkUnion:
		return l.kernelDecodeUnion(d, ti)
	case ti.Kind == check.TkSequence && ti.BoundedCap > 0:
		elem := seqElemTI(ti)
		n := l.kernelNextWord(d)
		seq := l.b.FreshReg()
		l.emitSeqNewDesc(seq, l.collDescriptorOf(check.TkSequence, elem))
		i := l.lyAlloca("i64")
		l.b.Emit("store i64 0, ptr %s", i)
		head, body, done := l.b.FreshLabel("k_dec_list"), l.b.FreshLabel("k_dec_elem"), l.b.FreshLabel("k_dec_list_end")
		l.b.Emit("br label %%%s", head)
		l.b.StartBlock(head)
		iv := l.b.FreshReg()
		l.b.Emit("%s = load i64, ptr %s", iv, i)
		more := l.b.FreshReg()
		l.b.Emit("%s = icmp ult i64 %s, %s", more, iv, n)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", more, body, done)
		l.b.StartBlock(body)
		ev := l.kernelDecode(d, elem)
		l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", seq, slotEncode(l.b, ev))
		iv2 := l.b.FreshReg()
		l.b.Emit("%s = load i64, ptr %s", iv2, i)
		inc := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, 1", inc, iv2)
		l.b.Emit("store i64 %s, ptr %s", inc, i)
		l.b.Emit("br label %%%s", head)
		l.b.StartBlock(done)
		pad := l.b.FreshReg()
		l.b.Emit("%s = sub i64 %d, %s", pad, ti.BoundedCap, n)
		skip := l.b.FreshReg()
		l.b.Emit("%s = mul i64 %s, %d", skip, pad, kernelWordCount(elem))
		l.kernelSkip(d, skip)
		return value{reg: seq, ty: "ptr"}
	}
	return l.kernelScalarOf(ti, l.kernelNextWord(d))
}

// kernelDecodeUnion reads a union: its ordinal, then its variant's
// members and the padding to the largest variant's.
func (l *lowerer) kernelDecodeUnion(d kernelDec, ut *check.TypeInfo) value {
	ord := l.kernelNextWord(d)
	most := kernelWordCount(ut) - 1
	if l.ordinalUnion(ut) {
		l.kernelSkip(d, fmt.Sprintf("%d", most))
		p := l.b.FreshReg()
		l.b.Emit("%s = inttoptr i64 %s to ptr", p, ord)
		return value{reg: p, ty: "ptr"}
	}
	slot := l.lyAlloca("ptr")
	done := l.b.FreshLabel("k_dec_union_end")
	vls := l.lyVariants(ut)
	for i, vl := range vls {
		hit, next := l.b.FreshLabel("k_dec_variant"), l.b.FreshLabel("k_dec_variant_next")
		eq := l.b.FreshReg()
		if i == len(vls)-1 {
			// the last variant takes every remaining ordinal: words come
			// only from bind, so none other occurs
			l.b.Emit("br label %%%s", hit)
		} else {
			l.b.Emit("%s = icmp eq i64 %s, %d", eq, ord, i)
			l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, hit, next)
		}
		l.b.StartBlock(hit)
		obj := l.allocVariant(vl)
		tp := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 0", tp, vl.typeName, obj)
		l.b.Emit("store %s %d, ptr %s", vl.tagType(), vl.tag, tp)
		var used int64
		for j := range vl.fieldNames {
			fti := kernelVariantField(ut, vl, i, j)
			v := l.kernelDecode(d, fti)
			fp := l.variantGEP(vl, obj, j)
			l.storePayload(vl, fp, j, coerce(l.b, v, vl.fieldTypes[j]))
			used += kernelWordCount(fti)
		}
		l.kernelSkip(d, fmt.Sprintf("%d", most-used))
		l.b.Emit("store ptr %s, ptr %s", obj, slot)
		l.b.Emit("br label %%%s", done)
		if i < len(vls)-1 {
			l.b.StartBlock(next)
		}
	}
	l.b.StartBlock(done)
	r := l.b.FreshReg()
	l.b.Emit("%s = load ptr, ptr %s", r, slot)
	return value{reg: r, ty: "ptr"}
}

// kernelRunnerRecord is the constant closure record of the CPU runner of
// the kernel sym (a top-level function f(PixelPoint, K) return Pixel):
// `{ptr code, ptr null}`, where code(env, size, words, textures) calls
// Kernel's run_input instance over K with f's constant closure record.
func (l *lowerer) kernelRunnerRecord(sym *check.Symbol, fclo string) string {
	name := "@\"brava_kernel_run." + strings.Trim(fclo[1:], "\"") + "\""
	rec := "@\"brava_kernel_rec." + strings.Trim(fclo[1:], "\"") + "\""
	if l.kernelRunners == nil {
		l.kernelRunners = map[string]bool{}
	}
	if l.kernelRunners[rec] {
		return rec
	}
	l.kernelRunners[rec] = true
	fd, rcr, base := l.kernelRunInput()
	rsym := rcr.Symbols[fd]
	if rsym == nil || rsym.Type == nil || len(rsym.Type.Params) != 4 || len(rsym.Type.Returns) != 1 {
		panic("lower: Kernel.run_input has an unexpected signature")
	}
	args := []*check.TypeInfo{sym.Type, rsym.Type.Params[1], rsym.Type.Params[2], rsym.Type.Params[3]}
	inst, _, ok := l.instantiateTypes(fd, base, args, rsym.Type.Returns[0])
	if !ok {
		panic(fmt.Sprintf("lower: no instance of Kernel.run_input for the kernel %s", sym.Name))
	}
	saved := l.b
	l.b = ir.NewBuilder(saved.Mod)
	l.b.NewFunction(fmt.Sprintf("internal ptr %s(ptr %%env, ptr %%size, ptr %%words, ptr %%textures)", name), name)
	l.b.StartBlock("entry")
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s, ptr %%size, ptr %%words, ptr %%textures)", r, inst, fclo)
	l.b.Emit("ret ptr %s", r)
	l.b = saved
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant { ptr, ptr } { ptr %s, ptr null }", rec, name))
	return rec
}

// kernelRunInput finds Kernel's private run_input: its declaration, the
// CheckResult that checked it and its base mangled name.
func (l *lowerer) kernelRunInput() (*parse.FunctionDecl, *check.CheckResult, string) {
	for _, ext := range l.externs {
		if ext.Pkg == nil || ext.CR == nil || ext.Pkg.Name != "Kernel" {
			continue
		}
		for _, f := range ext.Pkg.Files {
			for _, d := range f.Decls {
				pd, ok := d.(*parse.PackageDecl)
				if !ok {
					continue
				}
				for _, m := range pd.Decls {
					if fd, ok := m.(*parse.FunctionDecl); ok && fd.Name.Name == "run_input" {
						return fd, ext.CR, ir.Mangle(ext.Pkg.Name, fd.Name.Name)
					}
				}
			}
		}
	}
	panic("lower: Kernel.run_input is not loaded (a kernel's CPU runner, §17.48)")
}
