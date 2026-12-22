package lower

// This file lowers atom-shaped expressions: string literals (plain
// and f-string), identifier references, unary operators, and the
// string concatenation operator. Atoms are leaf or near-leaf nodes
// in the expression tree — they evaluate without dispatching into
// call, member, or binary-operator machinery.

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/facts"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
)

// lowerString lowers a StringLiteral to a static String: a pointer to a
// constant global carrying the length header and the bytes
// (staticString), so evaluating a literal allocates nothing.
//
// The textual form of x.Text includes the leading `f` (if any) and the
// surrounding quotes; we strip them here. Doubled-quote escapes (`""`)
// become a single literal double quote.
//
// f-strings whose Parts list has been populated by the parser are
// lowered as a chain of List concatenations (a String is a
// List(CodePoint)), so `f"hello, {name}"` evaluates to the joined text.
func (l *lowerer) lowerString(x *parse.StringLiteral) value {
	if x.IsFmt && len(x.Parts) > 0 {
		return l.lowerFmtString(x)
	}
	body := stripStringDelims(x.Text)
	if el := subsetListElem(l.cr.TypeOf[x]); el != nil {
		// typed by its slot as a List of a glyph subset (an Ascii,
		// R-02-GLYPH-4): the subset's own slot width
		return l.staticSubsetList(body, el)
	}
	out := l.staticString(body).reg
	return value{reg: out, ty: "ptr"}
}

// stringLiteralText is the text of a String literal without
// interpolation, as lowerString and lowerFmtString read it.
func (l *lowerer) stringLiteralText(x *parse.StringLiteral) string {
	if x.IsFmt && len(x.Parts) > 0 {
		var sb strings.Builder
		for _, p := range x.Parts {
			sb.WriteString(p.Text)
		}
		return sb.String()
	}
	return stripStringDelims(x.Text)
}

// lowerFmtString folds an f-string's Parts list into a chain of List
// concatenations (concatOwned). Literal segments are static Strings; expression segments are dispatched through a generic
// to_string helper provided by the runtime (emitted as an extern).
func (l *lowerer) lowerFmtString(x *parse.StringLiteral) value {
	if !check.FmtInterpolates(x) {
		// No interpolation: the text is a static String (finding #592).
		var sb strings.Builder
		for _, p := range x.Parts {
			sb.WriteString(p.Text)
		}
		return l.staticString(sb.String())
	}
	var acc value
	first := true
	for _, p := range x.Parts {
		var piece value
		if p.IsExpr {
			// exprTypeInfo, not a bare TypeOf read: inferred locals
			// and member access on them carry no per-expression type
			// (findings #428/#415/#429 — the rebox arms need it).
			ti := l.exprTypeInfo(p.Expr)
			if v, ok := l.exactWordArith(p.Expr); ok {
				piece = l.toStringCall(v, false) // the exact intermediate (finding #953)
			} else {
				piece = l.formatValue(p.Expr, ti, l.lowerExprV(p.Expr))
			}
		} else {
			r := l.staticString(p.Text).reg
			piece = value{reg: r, ty: "ptr"}
		}
		if first {
			acc = piece
			first = false
			continue
		}
		acc = value{reg: l.concatOwned(acc.reg, piece.reg), ty: "ptr"}
	}
	if first {
		// Empty f-string — return the empty literal.
		return l.lowerString(&parse.StringLiteral{Text: `""`})
	}
	return acc
}

// formatValue converts an already-evaluated value to its String form, as
// f-string interpolation shows it: `delta` types through the fixed-point
// formatter (exactly the type's own places, R-17-FORMAT-3), enumeration
// values as their variant names, everything else through toStringCall. The
// expression is consulted only for its type, never evaluated again — `say`
// relies on that to evaluate its argument once.
func (l *lowerer) formatValue(expr parse.Expr, ti *check.TypeInfo, v value) value {
	// A range value formats as its bounds, `lo..hi`, each as a value of
	// its element type (R-06-BUILTIN-1, finding #1075).
	if ir.IsRangeRep(v.ty) {
		return l.formatRange(expr, ti, v)
	}
	// A String, a List of code points (a List of a CodePoint subset among
	// them, R-02-SUBSET-3, finding #568; R-03-STRING-4), shows as itself:
	// the text is owned like every other value's, so it takes its own
	// reference; a bounded one may live in a frame block (R-17-BOUNDED-2):
	// its text is a copy, never the block itself.
	if lt := check.AsList(ti); check.IsCodePointList(lt) {
		if v.ty != "ptr" {
			// (a String read from an i64 collection slot, finding #428)
			v = value{reg: coerce(l.b, v, "ptr"), ty: "ptr"}
		}
		if lt.BoundedCap > 0 {
			r := l.b.FreshReg()
			l.emitRTCallAssign(r, "ptr @brava_rt_seq_clone(ptr %s)", v.reg)
			return value{reg: r, ty: "ptr"}
		}
		return l.codePointListText(v)
	}
	// An `@T` scalar read after its `?` guard (`if v? ... f"{v}"`) is the
	// inline `{i1, T}` optional; it prints as its payload T (finding #466:
	// found with Position(xs)'try, and equally broken for `get(m, k)`).
	if ti != nil && ti.Kind == check.TkRef && ti.Elem != nil && strings.HasPrefix(v.ty, "{i1, ") {
		payloadTy := v.ty[len("{i1, ") : len(v.ty)-1]
		r := l.b.FreshReg()
		l.b.Emit("%s = extractvalue %s %s, 1", r, v.ty, v.reg)
		return l.formatValue(expr, ti.Elem, value{reg: r, ty: payloadTy})
	}
	// A collection-backed `@T` (`first(xs)`, `last(xs)`) rides a raw i64
	// slot, NONE being 0; read after its `?` guard it formats as T.
	if ti != nil && ti.Kind == check.TkRef && ti.Elem != nil && v.ty == "i64" {
		if ti.Elem.Kind == check.TkBoolean {
			v = value{reg: coerce(l.b, v, "i1"), ty: "i1"}
		}
		return l.formatValue(expr, ti.Elem, v)
	}
	// Finding #48 M5/M6: a `digits N` type (TkReal with Exact=true) gets
	// the fixed-point formatter instead of the generic double→string path.
	if isExactReal(ti) {
		// M2 of finding #52: delta types lower as i128 scaled by 10^K
		// (K = ti.DecScale). Until i128 string formatting lands as raw IR,
		// the lowerer narrows i128 to i64.
		naturalK := int64(ti.DecScale)
		requested := naturalK
		scaled128 := coerce(l.b, v, "i128")
		scaled64 := l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to i64", scaled64, scaled128)
		// Finding #273: a scaled value that does not fit i64 is formatted
		// from its full i128 below.
		back128 := l.b.FreshReg()
		l.b.Emit("%s = sext i64 %s to i128", back128, scaled64)
		fits := l.b.FreshReg()
		l.b.Emit("%s = icmp eq i128 %s, %s", fits, scaled128, back128)
		fitsL := l.b.FreshLabel("dec_fits")
		ovfL := l.b.FreshLabel("dec_overflow")
		l.b.Emit("br i1 %s, label %%%s, label %%%s", fits, fitsL, ovfL)
		l.b.StartBlock(ovfL)
		// a scaled value past the i64 word is formatted from its full i128
		// (finding #273, #870): no narrowing, no panic
		wideText := l.decWideToString(scaled128, naturalK)
		doneL := l.b.FreshLabel("dec_done")
		l.b.Emit("br label %%%s", doneL)
		l.b.StartBlock(fitsL)
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_decimal_to_string(i64 %s, i64 %d, i64 %d)",
			scaled64, naturalK, requested)
		l.b.Emit("br label %%%s", doneL)
		l.b.StartBlock(doneL)
		res := l.b.FreshReg()
		l.b.Emit("%s = phi ptr [%s, %%%s], [%s, %%%s]", res, wideText.reg, ovfL, r, fitsL)
		if naturalK == 0 {
			// A `delta 1.0` value prints one place, `5.0`: a printed real
			// always shows its decimal point (R-17-FORMAT-3, FX14).
			dot := l.staticString(".0").reg
			return value{reg: l.concatOwned(res, dot), ty: "ptr"}
		}
		return value{reg: res, ty: "ptr"}
	}
	// A CodePoint formats as its glyph (R-02-GLYPH-7).
	if ti != nil && ti.Kind == check.TkChar && v.ty != "ptr" {
		cp := coerce(l.b, v, "i64")
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_code_point_text(i64 %s)", cp)
		return value{reg: r, ty: "ptr"}
	}
	// Finding #417 / R-03-FSTR: an enumeration value interpolates as its
	// variant name (`Monday`), exactly as `image(v)` does — not as its ordinal.
	if ti != nil && ti.Kind == check.TkEnum {
		variants := l.enumVariantNames(expr)
		if len(variants) == 0 && len(ti.EnumNames) > 0 {
			// The payload of an `@T` read after its `?` guard: expr is
			// typed @T, so the names come from ti (finding #470).
			variants = enumDisplayNames(ti, ti.EnumNames)
		}
		if len(variants) > 0 {
			return l.emitEnumImageSwitch(v, variants)
		}
	}
	// Finding #415 (inverse of #428): an INTEGER-kinded value riding a ptr
	// slot (an erased generic group field) would pass toStringCall's ptr
	// arm as if it were a String; unbox to i64 first.
	if ti != nil && v.ty == "ptr" {
		switch {
		case check.IsWide(ti):
			v = value{reg: coerce(l.b, v, "i128"), ty: "i128"}
		case ti.Kind == check.TkRange, ti.Kind == check.TkByte, ti.Kind == check.TkIntegral,
			ti.Kind == check.TkCountable, ti.Kind == check.TkEnum:
			v = value{reg: coerce(l.b, v, "i64"), ty: "i64"}
		}
	}
	// An unsigned 64-bit word prints its unsigned value (finding #506).
	if check.IsWord(ti) && v.ty == "i64" {
		return l.uintToString(v)
	}
	if v.ty == "i128" && (check.IsWideUnsigned(ti) || l.regUnsigned(v.reg)) {
		return l.uwideToString(v.reg) // finding #722
	}
	// An `@G` / `@C` field holding a group or class: NONE when absent, else
	// the present value in its own form (finding #994).
	if ti != nil && ti.Kind == check.TkRef && ti.Elem != nil && v.ty == "ptr" &&
		(ti.Elem.Kind == check.TkGroup || ti.Elem.Kind == check.TkClass) {
		isNone := l.b.FreshReg()
		l.b.Emit("%s = icmp eq ptr %s, null", isNone, v.reg)
		noneL := l.b.FreshLabel("fmt_none")
		someL := l.b.FreshLabel("fmt_some")
		doneL := l.b.FreshLabel("fmt_ref_done")
		l.b.Emit("br i1 %s, label %%%s, label %%%s", isNone, noneL, someL)
		l.b.StartBlock(noneL)
		noneV := l.staticString("NONE").reg
		l.b.Emit("br label %%%s", doneL)
		l.b.StartBlock(someL)
		some := l.formatValue(expr, ti.Elem, v)
		someEnd := l.b.Block.Label
		l.b.Emit("br label %%%s", doneL)
		l.b.StartBlock(doneL)
		r := l.b.FreshReg()
		l.b.Emit("%s = phi ptr [%s, %%%s], [%s, %%%s]", r, noneV, noneL, some.reg, someEnd)
		return value{reg: r, ty: "ptr"}
	}
	// A Formattable class or group that declares its own
	// `to_string(x: T) return String` prints through it (R-03-FSTR-2:
	// "to_string is inserted"), local or consumed (`Clock.Duration`,
	// finding #521: the handle used to be passed on as if it were a String).
	if ti != nil && (ti.Kind == check.TkClass || ti.Kind == check.TkGroup) && v.ty == "ptr" {
		if e, ok := l.declaredToString(ti); ok {
			r := l.b.FreshReg()
			l.b.Emit("%s = call ptr %s(ptr %s)", r, e.mangled, v.reg)
			return value{reg: r, ty: "ptr"}
		}
		if ti.Kind == check.TkGroup {
			if s, ok := l.derivedGroupString(ti, v); ok {
				return s
			}
		}
	}
	if s, ok := l.singleToString(v, ti); ok {
		return s
	}
	return l.toStringCall(v, signedNarrowType(ti))
}

// derivedGroupString formats a group value as its derived Formattable form,
// `Name(field = value, ...)` with the fields in declaration order, each in
// its own default form (R-04-CONTRACT-8, R-17-FORMAT-5). ok is false when
// the group has no known layout (a parameterised group).
func (l *lowerer) derivedGroupString(ti *check.TypeInfo, v value) (value, bool) {
	name := l.baseTypeName(ti)
	gl, ok := l.groupLayouts[name]
	if ok && gl.generic {
		// an instance of a generic group: its own cell (inst_layout.go),
		// its fields' types its owner's (the arguments substituted)
		gl, ok = l.layoutForTypeInfo(ti)
		if !ok || gl.generic || l.layoutOwner[gl.typeName] == nil {
			return value{}, false
		}
		ti = l.layoutOwner[gl.typeName]
	}
	if !ok || len(gl.fieldNames) != len(ti.Fields) {
		return value{}, false
	}
	// One emitted function per group (per instance's cell), recorded
	// before its body so a recursive group's nested values call it
	// (finding #994).
	fn, seen := l.groupFmtFns[gl.typeName]
	if !seen {
		if l.groupFmtFns == nil {
			l.groupFmtFns = map[string]string{}
		}
		fn = "@brava_fmt_group." + sanitizeTypeName(gl.typeName)
		l.groupFmtFns[gl.typeName] = fn
		l.emitGroupFormatFn(fn, name, gl, ti)
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call ptr %s(ptr %s)", r, fn, v.reg)
	return value{reg: r, ty: "ptr"}, true
}

// emitGroupFormatFn emits `ptr fn(ptr %v)`: the derived Formattable form of
// the group value %v.
func (l *lowerer) emitGroupFormatFn(fn, name string, gl groupLayout, ti *check.TypeInfo) {
	saved := l.b
	l.b = ir.NewBuilder(saved.Mod)
	defer func() { l.b = saved }()
	l.b.NewFunction(fmt.Sprintf("internal ptr %s(ptr %%v)", fn), fn)
	l.b.StartBlock("entry")
	v := value{reg: "%v", ty: "ptr"}
	lit := func(text string) string {
		r := l.staticString(text).reg
		return r
	}
	cat := l.concatOwned // (each piece owned, given back once joined)
	acc := lit(name + "(")
	for i, fname := range gl.fieldNames {
		sep := fname + " = "
		if i > 0 {
			sep = ", " + sep
		}
		acc = cat(acc, lit(sep))
		fp := l.fieldGEP(gl, v.reg, i)
		fv := l.loadField(gl, fp, i, nil)
		var piece value
		if ft := ti.Fields[i].Type; ft != nil && ft.Kind == check.TkSequence && setElemType(ft) != nil && !check.IsText(ft) {
			// a List other than List(CodePoint): a String formats as
			// its text (formatValue, below)
			piece = l.seqFormat(ft, fv)
		} else if ft != nil && ft.Kind == check.TkSet && setElemType(ft) != nil {
			piece = l.seqFormatKind("Set(", setElemType(ft), nil, fv)
		} else if kt, vt, isMap := mapKeyValTypes0(ft); isMap && kt != nil && vt != nil {
			piece = l.seqFormatKind("Map(", kt, vt, fv)
		} else {
			piece = l.formatValue(nil, ti.Fields[i].Type, value{reg: fv, ty: gl.fieldTypes[i]})
		}
		acc = cat(acc, piece.reg)
	}
	l.b.Emit("ret ptr %s", cat(acc, lit(")")))
}

// seqFormat formats a List field as `List(e1, e2, ...)`, each element in
// its own default form (R-17-FORMAT-5: each field value in its own
// default form; the form mirrors the List constructor). seq is the field's
// seq handle (heap seq or inline bounded block alike).
func (l *lowerer) seqFormat(ti *check.TypeInfo, seq string) value {
	return l.seqFormatKind("List(", setElemType(ti), nil, seq)
}

// seqFormatKind formats the seq handle of a List, Set or Map field as
// `prefix e1, e2, ...)` (finding #862): a List and a Set print their
// elements, a Map (valTI non-nil: the seq holds key, value slot pairs) prints
// `k = v` entries, each part in its own default form.
func (l *lowerer) seqFormatKind(prefix string, et, valTI *check.TypeInfo, seq string) value {
	ety := ir.LLVMType(et)
	stride := 1
	orig := seq
	if valTI != nil {
		stride = 2
		seq = l.emitCollOrdered(orig) // a Map prints ascending
	}
	n := l.seqCount(seq)
	accSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca ptr", accSlot)
	l.b.Emit("store ptr %s, ptr %s", l.staticString(prefix).reg, accSlot)
	iSlot := l.b.FreshReg()
	l.b.Emit("%s = alloca i64", iSlot)
	l.b.Emit("store i64 0, ptr %s", iSlot)
	headL := l.b.FreshLabel("seqfmt_head")
	bodyL := l.b.FreshLabel("seqfmt_body")
	doneL := l.b.FreshLabel("seqfmt_done")
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	i := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: i, Ty: "i64", Addr: iSlot})
	more := l.b.FreshReg()
	l.b.Emit("%s = icmp slt i64 %s, %s", more, i, n)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", more, bodyL, doneL)
	l.b.StartBlock(bodyL)
	decode := func(ty *check.TypeInfo, idx string) value {
		lt := ir.LLVMType(ty)
		raw := l.seqAt(seq, idx)
		if lt == "ptr" {
			r := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %s to ptr", r, raw)
			return value{reg: r, ty: "ptr"}
		}
		return slotDecode(l.b, raw, lt)
	}
	_ = ety
	piece := l.formatValue(nil, et, decode(et, i)).reg
	if valTI != nil {
		i1 := l.b.FreshReg()
		l.b.Emit("%s = add i64 %s, 1", i1, i)
		vpiece := l.formatValue(nil, valTI, decode(valTI, i1)).reg
		eq := l.staticString(" = ").reg
		piece = l.concatOwned(l.concatOwned(piece, eq), vpiece)
	}
	acc := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: acc, Ty: "ptr", Addr: accSlot})
	isFirst := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i64 %s, 0", isFirst, i)
	// (the operands' registers are made before the select's: numbered
	// registers must be defined in order)
	empty, comma := l.staticString("").reg, l.staticString(", ").reg
	sep := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, ptr %s, ptr %s", sep, isFirst, empty, comma)
	a2 := l.concatOwned(l.concatOwned(acc, sep), piece)
	l.b.Emit("store ptr %s, ptr %s", a2, accSlot)
	i2 := l.b.FreshReg()
	l.b.Emit("%s = add i64 %s, %d", i2, i, stride)
	l.b.Emit("store i64 %s, ptr %s", i2, iSlot)
	l.b.Emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
	if seq != orig {
		l.emitCollOrderedDone(orig, seq)
	}
	last := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: last, Ty: "ptr", Addr: accSlot})
	closing := l.staticString(")").reg
	return value{reg: l.concatOwned(last, closing), ty: "ptr"}
}

// declaredToString returns the linked `to_string(x: T) return String`
// function whose one parameter is the class or group type ti, declared in
// this unit or in a consumed package. Types are matched by identity (the
// loader shares TypeInfo nodes across units), then by declared name.
func (l *lowerer) declaredToString(ti *check.TypeInfo) (funcEntry, bool) {
	paramOf := func(fd *parse.FunctionDecl) *check.TypeInfo {
		if sym := l.cr.Symbols[fd]; sym != nil && sym.Type != nil && len(sym.Type.Params) == 1 {
			return sym.Type.Params[0]
		}
		for _, ext := range l.externs {
			if ext.CR == nil {
				continue
			}
			if sym := ext.CR.Symbols[fd]; sym != nil && sym.Type != nil && len(sym.Type.Params) == 1 {
				return sym.Type.Params[0]
			}
		}
		return nil
	}
	want := l.baseTypeName(ti)
	var byName []funcEntry
	for fd, e := range l.funcByDecl {
		if fd == nil || fd.Name.Name != "to_string" || len(fd.Params) != 1 || e.mangled == "" || e.intrinsicName != "" {
			continue
		}
		pt := paramOf(fd)
		if pt == nil {
			continue
		}
		if pt == ti {
			return e, true
		}
		if pt.Kind == ti.Kind && want != "" && l.baseTypeName(pt) == want {
			byName = append(byName, e)
		}
	}
	if len(byName) == 0 {
		return funcEntry{}, false
	}
	sort.Slice(byName, func(i, j int) bool { return byName[i].mangled < byName[j].mangled })
	return byName[0], true
}

// isExactReal reports whether ti is a `delta D` Ada-style fixed-point
// type. Post-2026-05 finding #68 (TkExact→TkDecimal sweep): the kind
// alone is the source of truth; the legacy Exact bool flag is gone.
func isExactReal(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkDecimal
}

// toStringCall wraps a value in the appropriate runtime conversion
// call. Integers use brava_rt_int_to_string, doubles
// brava_rt_real_to_string, strings are passed through, everything
// else degrades to a runtime "<value>" placeholder.
//
// `signed` reports whether the source Brava type is a signed integer
// (a range subtype whose lower bound is negative, or a signed Hardware
// fixed-width int). It only matters for the narrow i8/i32 widening
// below: a signed value must be sign-extended so its negative
// representation survives, an unsigned value (Byte, Character, enum
// ordinal) zero-extended so values past the sign bit print as their
// natural magnitude (finding #270, was #119). Callers derive it from
// the argument's TypeInfo via signedNarrowType.
func (l *lowerer) toStringCall(v value, signed bool) value {
	switch v.ty {
	case "ptr":
		return v
	case "i64":
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_int_to_string(i64 %s)", v.reg)
		return value{reg: r, ty: "ptr"}
	case "double":
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_real_to_string(double %s)", v.reg)
		return value{reg: r, ty: "ptr"}
	case "i128":
		if l.regUnsigned(v.reg) {
			return l.uwideToString(v.reg) // an unsigned wide range (finding #722)
		}
		return l.wideToString(v.reg) // a wide range (finding #514)
	case "i1":
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_bool_to_string(i1 %s)", v.reg)
		return value{reg: r, ty: "ptr"}
	case "i8", "i32":
		// Narrow integer registers (Byte, range subtypes, Hardware.Int8 /
		// Int32, enum ordinals) must be widened to i64 before the
		// int_to_string runtime call accepts them — opt rejects an
		// untyped i8/i32 register fed to an `i64`-declared parameter.
		// sext for signed sources preserves the negative value; zext for
		// unsigned ones (Byte 128..255, codepoints, enum ordinals) keeps
		// the natural magnitude (finding #270).
		ext := "zext"
		if signed {
			ext = "sext"
		}
		widened := l.b.FreshReg()
		l.b.Emit("%s = %s %s %s to i64", widened, ext, v.ty, v.reg)
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "ptr @brava_rt_int_to_string(i64 %s)", widened)
		return value{reg: r, ty: "ptr"}
	}
	l.errorf("toStringCall: unrecognised type %q", v.ty)
	return vNull
}

// signedNarrowType reports whether ti is a signed integer type for the
// purpose of narrow-int string widening (finding #270): a range
// subtype with a negative lower bound, or a signed Hardware
// fixed-width int. Unsigned ranges (Byte 0..255, codepoints), enum
// ordinals, and unsigned Hardware ints return false and are
// zero-extended. A nil ti (type info unavailable) defaults to
// unsigned, preserving the historical zext behaviour.
func signedNarrowType(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	if ti.HwBits != 0 {
		return ti.HwSigned
	}
	return ti.Kind == check.TkRange && ti.Low < 0
}

// stripStringDelims is the text a String literal denotes: its delimiters
// removed, `""` unescaped and a triple-quoted body normalised
// (parse.StringLiteralBody, shared with the compile-time evaluator).
func stripStringDelims(text string) string {
	return parse.StringLiteralBody(text)
}

// lowerIdent emits a reference to a previously bound local or global.
// Parameters share the name of their Brava declaration (`%name`);
// unknown names degrade to a zero constant.
func (l *lowerer) lowerIdent(x *parse.IdentExpr) value {
	v := l.lowerIdentStorage(x)
	if t, ok := l.cr.NarrowedReads[x]; ok {
		return l.checkedNarrowedPayload(v, t)
	}
	return v
}

// checkedNarrowedPayload is narrowedPayload of a read a `?` guard narrowed.
// A debug build first tests the same loaded Option for presence, since a
// change at a stop can make the guard stale (docs/implement/debugging_plan.md DD-6).
func (l *lowerer) checkedNarrowedPayload(v value, t *check.TypeInfo) value {
	if l.debugMode && (isInlineOpt(v.ty) || v.ty == "ptr" && ir.LLVMType(t) == "ptr") {
		present := l.b.FreshReg()
		if v.ty == "ptr" {
			l.b.Emit("%s = icmp ne ptr %s, null", present, v.reg)
		} else {
			l.b.Emit("%s = extractvalue %s %s, 0", present, v.ty, v.reg)
		}
		l.emitCheck(facts.CheckAssert, present, panicWith("AssertError: read of an absent Option"))
	}
	return narrowedPayload(l.b, v, t)
}

// narrowedPayload reads a `@T` value narrowed by its `?` guard as the T
// it holds (R-08-CHECK-2, findings #538/#539): the payload of an inline
// `{i1, T}` box, or the pointer itself for a pointer-shaped T (a String,
// collection, group, class or union), whose optional is that pointer.
func narrowedPayload(b *ir.Builder, v value, t *check.TypeInfo) value {
	want := ir.LLVMType(t)
	if v.ty == want {
		return v
	}
	if strings.HasPrefix(v.ty, "{i1, ") && strings.HasSuffix(v.ty, "}") {
		r := b.FreshReg()
		b.Emit("%s = extractvalue %s %s, 1", r, v.ty, v.reg)
		v = value{reg: r, ty: v.ty[len("{i1, ") : len(v.ty)-1]}
		if v.ty == want {
			return v
		}
	}
	return value{reg: coerce(b, v, want), ty: want}
}

// lowerIdentStorage reads an identifier as its storage holds it.
func (l *lowerer) lowerIdentStorage(x *parse.IdentExpr) value {
	// Parameter reference — we name LLVM parameters with the same
	// identifier the source uses (see functionSignature).
	// A query binder (`.from(s).where(s > 80)`) the checker left
	// unresolved names the element, not an earlier local of the same name
	// whose scope has ended (a `for s in ...` loop variable).
	if _, dsl := l.currentDSL(); dsl && l.cr.Refs[x] == nil {
		if v, ok := l.lowerDSLIdent(x); ok {
			return v
		}
	}
	// A narrowed case subject used as the whole union (finding #893).
	if v, ok := l.narrowedWhole(x); ok {
		return v
	}
	// Check local bindings first (TypedVarDecl with init).
	if v, ok := l.localBindings[x.Name.Name]; ok {
		return v
	}
	if sym, ok := l.cr.Refs[x]; ok && sym != nil {
		switch sym.Kind {
		case check.SymParameter:
			// Finding #245: a `mutable` parameter materialised into a
			// stack slot at entry is read through the slot, exactly like
			// a mutable local — otherwise a read after `x = …` would
			// still observe the original `%name` SSA argument.
			if ms, ok := l.mutSlots[sym.Name]; ok {
				r := l.b.FreshReg()
				l.b.EmitLoad(ir.Load{Dst: r, Ty: ms.ty, Addr: ms.reg})
				return value{reg: r, ty: ms.ty}
			}
			return value{
				reg: paramReg(sym.Name),
				ty:  ir.LLVMType(sym.Type),
			}
		case check.SymVariable:
			if ms, ok := l.mutSlots[sym.Name]; ok {
				r := l.b.FreshReg()
				l.b.EmitLoad(ir.Load{Dst: r, Ty: ms.ty, Addr: ms.reg})
				return value{reg: r, ty: ms.ty}
			}
			return value{
				reg: "%" + sym.Name,
				ty:  ir.LLVMType(sym.Type),
			}
		case check.SymConstant:
			if sym.Name == "TRUE" || sym.Name == "true" {
				return vTrue
			}
			if sym.Name == "FALSE" || sym.Name == "false" {
				return vFalse
			}
			if sym.Name == "NONE" || sym.Name == "none" {
				return vNull // law: BL-4 NONE is the null pointer
			}
			// A named member of CodePoint (`Tab`, R-02-CODE-2) is its scalar.
			if check.IsCodePointMember(sym) {
				code, _ := check.CodePointMemberCode(sym.Name)
				return value{reg: strconv.FormatInt(code, 10), ty: "i64"}
			}
			// Enum variant — return the ordinal as i8.
			if sym.Type != nil && sym.Type.Kind == check.TkEnum {
				if td, ok := sym.Decl.(*parse.TypeDecl); ok {
					if et, ok := td.Body.(*parse.EnumType); ok {
						for i, v := range et.Variants {
							if v.Name == sym.Name {
								return value{reg: fmt.Sprintf("%d", i), ty: ir.LLVMType(sym.Type)}
							}
						}
					}
				}
			}
			// Union unit-variant. Brief 49 (finding #40): when the
			// variant has a parsed UnionTypeBody layout, lower the
			// reference to a tag-only allocation so the value has the
			// same ptr-shape as a parametric variant constructor and
			// case-on-union tag-compare dispatch can read the tag from
			// offset 0. The variantLayouts map is the authoritative
			// guard — user-defined union variants are bound without a
			// Type field on the SymConstant (resolve.go:234-242).
			// Without a parsed layout (universe-bound
			// Panic.SinkOutcome — Continue / Stop /
			// StopSuppressPropagation), fall back to the legacy i64
			// ordinal, which `brava_rt_panic_register` consumes
			// directly.
			if _, ok := l.variantLayouts[sym.Name]; ok {
				return l.lowerNullaryVariantRef(sym.Name)
			}
			if sym.Type != nil && sym.Type.Kind == check.TkUnion {
				for i, uc := range sym.Type.Cases {
					if uc.Name == sym.Name {
						return value{reg: fmt.Sprintf("%d", i), ty: "i64"}
					}
				}
			}
			// User-defined constant — evaluate its init expression.
			if cd, ok := sym.Decl.(*parse.ConstDecl); ok && cd.Init != nil {
				return l.lowerConstRead(cd)
			}
		case check.SymType:
			// Finding #289 (cluster A4) — a bare type name in value
			// position is a *generic type witness*: the first argument
			// of a call to a function/intrinsic whose corresponding
			// parameter is a type parameter (`find_first(Index, …)`,
			// `Discrete.parse(Day, …)`, the element type inside
			// `List(Score).fill(…)`). The backend erases type parameters
			// to `ptr` (functionSignature emits a `ptr %T` slot), so the
			// witness occupies a real argument slot but its runtime value
			// is never read — the callee uses the *type*, resolved at
			// compile time from cr.TypeOf, not the passed value. Lower it
			// to a benign null placeholder rather than folding to vZero
			// with a W_LOWER (the silent-fold class this sweep closes).
			// Types are not first-class values in Brava, so a SymType in
			// value position can only be such a witness; the checker has
			// already accepted the use site.
			return vNull
		case check.SymFunction:
			if v, ok := l.functionValueV(sym); ok {
				return v
			}
		}
	}
	// Finding #47 M8a — Query DSL element-binding fallback. The
	// resolver leaves bare identifiers inside a DSL combinator argument
	// un-Ref'd (check/resolve.go:1112 dslPermissive). Resolve them
	// against the current DSL context: a name matching a field of the
	// element's group / class lowers to a load against the element
	// pointer.
	if v, ok := l.lowerDSLIdent(x); ok {
		return v
	}
	// A bare StringOps line ending after `use StringOps` (`"a" & CRLF`) is
	// the static String the qualified `StringOps.CRLF` is (finding #672).
	if sym := l.cr.Refs[x]; sym != nil && check.IsPackageMember(sym, "StringOps") {
		if text, ok := stringOpsText[x.Name.Name]; ok {
			return l.staticString(text)
		}
	}
	// Universe-constant name fallback. TRUE/FALSE/NONE are universe
	// SymConstants with fixed representations (check/universe.go). The
	// SymConstant arm above resolves them when cr.Refs[x] is populated,
	// but a stdlib group's field-default expression is lowered against
	// the importer's CheckResult — which never visited the stdlib AST —
	// so cr.Refs[x] is empty and the arm is skipped (e.g. `restartable:
	// Boolean = FALSE` in system_manifest.brava, reached via
	// lowerConstructor's default application). A shadowing local would
	// have been Ref'd and handled above, so by the time we reach here an
	// unresolved TRUE/FALSE/NONE can only be the universe constant.
	switch x.Name.Name {
	case "TRUE", "true":
		return vTrue
	case "FALSE", "false":
		return vFalse
	case "NONE", "none":
		return vNull
	}
	l.errorf("lowerIdent: unresolved name %q", x.Name.Name)
	return vZero
}

// lowerDSLIdent resolves a bare identifier against the current DSL
// element-binding context. For a group / class element type, a name
// matching a declared field lowers to a getelementptr + load against
// the element pointer. Returns (value, true) when the lookup
// succeeds; otherwise the caller's unresolved-name diagnostic fires.
func (l *lowerer) lowerDSLIdent(x *parse.IdentExpr) (value, bool) {
	ctx, ok := l.currentDSL()
	if !ok {
		return value{}, false
	}
	// `it` / `current` are the implicit whole-element references. Scalar
	// element types (range subtypes, Byte, enums) carry no fields, so a
	// bare `it` inside a DSL predicate / projection denotes the element
	// value directly. Finding #123 M3 — without this, scalar `it`
	// fell through to the unresolved-name path and folded to vZero
	// (e.g. `items.where(it > 15)` lowered as `0 > 15`, always false).
	if x.Name.Name == "it" || x.Name.Name == "current" {
		return ctx.elemValue, true
	}
	if v, _, ok := l.dslMapEntryField(x); ok {
		return v, true
	}
	// Map two-binder form (§9.6.3 rule 4, finding #302): `.from(k, v)`
	// binds the entry's key and value by name.
	if ctx.keyName != "" && x.Name.Name == ctx.keyName {
		return ctx.keyValue, true
	}
	if ctx.valName != "" && x.Name.Name == ctx.valName {
		return ctx.elemValue, true
	}
	// A declared group / class field of the element lowers to a GEP load.
	if ctx.elemTypeName != "" {
		if gl, ok := l.dslElemLayout(ctx); ok {
			if idx, found := gl.fieldIndex(x.Name.Name); found {
				objReg := coerce(l.b, ctx.elemValue, "ptr")
				fp := l.fieldGEP(gl, objReg, idx)
				fieldTy := gl.fieldTypes[idx]
				r := l.loadField(gl, fp, idx, nil)
				return value{reg: l.inlineFieldRead(gl, idx, r, nil), ty: fieldTy}, true
			}
		}
	}
	// Finding #253 — bare reference to the *whole* element via the query
	// alias (`xs e .where(e == V)`). The resolver runs dslPermissive
	// inside a combinator argument, so the alias stays un-Ref'd; an
	// unresolved bare identifier inside a DSL context that names neither a
	// real symbol nor a field of the element denotes the element value
	// itself. For a scalar element (no fields) this is the only
	// whole-element spelling besides `it`/`current`. Mirrors the alias
	// handling on the member-access path (expr_member.go). Without it the
	// alias folded to vZero (0): a scalar predicate saw every element as 0
	// and matched nothing, and a downstream narrowing could panic
	// ConversionOverflow when 0 is outside the element type's range.
	if _, hasRef := l.cr.Refs[x]; !hasRef {
		return ctx.elemValue, true
	}
	return value{}, false
}

// lowerUnary emits negation and complement in the operand’s representation.
func (l *lowerer) lowerUnary(x *parse.UnaryExpr) value {
	if x.Op == scan.MINUS && l.isWideNeg(x) {
		// `-a` whose exact value leaves the signed 64-bit word (`-a` of
		// the smallest 64-bit value, of a Word64): exact at 128 bits,
		// checked where it is bound (R-02-INT_RANGE-3, FX14: `sub i64`
		// wrapped -(2 ** 63) to itself and a word's negation to a word).
		return l.narrowWideTo(l.lowerWide(x), l.cr.TypeOf[x])
	}
	l.markIntermediates(x)
	v := l.lowerExprV(x.X)
	switch x.Op {
	case scan.MINUS:
		if v.ty == "double" {
			r := l.b.FreshReg()
			l.b.Emit("%s = fneg double %s", r, v.reg)
			l.approxNegBindCheck(x, r)
			return value{reg: r, ty: "double"}
		}
		// Finding #309: a delta operand (i128 storage) negates at i128
		// directly — the old trunc-to-i64 / negate / widen-back round-trip
		// both mis-ordered the SSA registers and zext'd a negative result.
		if v.ty == "i128" {
			r := l.b.FreshReg()
			l.b.Emit("%s = sub i128 0, %s", r, v.reg)
			return value{reg: r, ty: "i128"}
		}
		// coerce may emit instructions; the result register must be
		// allocated after it (finding #309 — out-of-order SSA otherwise).
		vReg := coerce(l.b, v, "i64")
		r := l.b.FreshReg()
		l.b.Emit("%s = sub i64 0, %s", r, vReg)
		return value{reg: r, ty: "i64"}
	case scan.KW_NOT:
		vReg := asI1(l.b, v)
		r := l.b.FreshReg()
		l.b.Emit("%s = xor i1 %s, true", r, vReg)
		return value{reg: r, ty: "i1"}
	case scan.KW_BNOT:
		// Bitwise complement: xor with -1 (all-ones for any integer width).
		r := l.b.FreshReg()
		l.b.Emit("%s = xor %s %s, -1", r, v.ty, v.reg)
		return value{reg: r, ty: v.ty}
	case scan.AT:
		// For scalar types, build an inline {i1, T} present-value pair.
		if isIntType(v.ty) || v.ty == "i1" || v.ty == "double" {
			boxTy := "{i1, " + v.ty + "}"
			tmp := l.b.FreshReg()
			l.b.Emit("%s = insertvalue %s zeroinitializer, i1 true, 0", tmp, boxTy)
			r2 := l.b.FreshReg()
			l.b.Emit("%s = insertvalue %s %s, %s %s, 1", r2, boxTy, tmp, v.ty, v.reg)
			return value{reg: r2, ty: boxTy}
		}
		return v
	}
	return v
}

// codePointListText is the String of a List of code points: the List
// itself when its slots are a String's, since a String is a List(CodePoint)
// and a List of a CodePoint subset is a String (R-02-SUBSET-3, R-03-STRING-4,
// finding #568); a copy in a String's slots when they are narrower (an
// Ascii's one byte, R-17-LIST-15). The result is an owned reference (the
// List is only read: it takes one).
func (l *lowerer) codePointListText(v value) value {
	// a List of a glyph subset whose slots are narrower than a String's (an
	// Ascii's one-byte slots) is copied into a String's slots; one whose
	// width is the String's is read in place (widenListSlots)
	return l.widenListSlots(v, stringTI)
}

// codePointText turns a CodePoint operand (its scalar, i64) into the
// one-code-point String it joins as (R-03-CLASS-4); any other value is
// returned unchanged.
func (l *lowerer) codePointText(e parse.Expr, v value) value {
	ti := l.exprTypeInfo(e)
	if ti == nil || ti.Kind != check.TkChar || v.ty == "ptr" {
		return v
	}
	cp := coerce(l.b, v, "i64")
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "ptr @brava_rt_code_point_text(i64 %s)", cp)
	return value{reg: r, ty: "ptr"}
}

// lowerConcat is `&`: List concatenation (R-17-LIST-6), a String's among
// them (a List(CodePoint)), a CodePoint operand joining as its one-element
// String (codePointText).
func (l *lowerer) lowerConcat(x *parse.ConcatExpr) value {
	if v, ok := l.lowerParserSequence(x); ok {
		return v
	}
	lhs := l.codePointText(x.Left, l.lowerExprV(x.Left))
	rhs := l.codePointText(x.Right, l.lowerExprV(x.Right))
	lhsReg := coerce(l.b, lhs, "ptr")
	rhsReg := coerce(l.b, rhs, "ptr")
	r := l.b.FreshReg()
	// Finding #152 — `&` concatenates Lists via seq_concat (the same
	// primitive merge uses, #149); a String is a List(CodePoint).
	// (Parser sequence `&` is a separate, 2.8-deferred path.)
	if ti := check.AsList(l.cr.TypeOf[x.Left]); ti != nil && ti.Kind == check.TkSequence {
		if tr, ok := l.emitTypedSeqPtr("seq_concat", listElem(ti), "ptr "+lhsReg, "ptr "+rhsReg); ok {
			return value{reg: tr, ty: "ptr"}
		}
	}
	l.emitRTCallAssign(r, "ptr @brava_rt_seq_concat(ptr %s, ptr %s)", lhsReg, rhsReg)
	return value{reg: r, ty: "ptr"}
}

// mapKeyValTypes0 is mapKeyValTypes for a possibly nil type that is not a
// Map (ok is false for those).
func mapKeyValTypes0(ti *check.TypeInfo) (keyTI, valTI *check.TypeInfo, ok bool) {
	if ti == nil || ti.Kind != check.TkCollection {
		return nil, nil, false
	}
	return mapKeyValTypes(ti)
}

// functionValueV is a top-level function sym in value position: its
// private constant closure record (#322), the function's own signature
// adapted to the function-type ABI (finding #721). Shared by both paths;
// false when sym is not a known function.
func (l *lowerer) functionValueV(sym *check.Symbol) (value, bool) {
	var e funcEntry
	ok := false
	if ext := l.foreignExtern(); ext != nil {
		// a consumed package's code lowered here (an instance, a
		// constant's initialiser): its own function, private ones
		// included, by the symbol it links under
		if fd, isFn := sym.Decl.(*parse.FunctionDecl); isFn && fd.Body != nil && fd.IntrinsicName == "" && !mentionsTypeParamFn(sym.Type) {
			e, ok = l.foreignFnEntry(*ext, fd)
		}
	}
	if !ok {
		// The declaration's own entry first: a function of a used package
		// is registered by declaration (and under `<Pkg>_<name>`), never
		// under its bare name (registerExternDecl), so the bare-name table
		// alone misses it (finding #2250).
		if fd, isFn := sym.Decl.(*parse.FunctionDecl); isFn {
			if fe, found := l.funcByDecl[fd]; found && fe.mangled != "" && fe.intrinsicName == "" && !fe.gatewayIntrinsic {
				e, ok = fe, true
			}
		}
	}
	if !ok {
		e, ok = l.knownFuncs[sym.Name]
	}
	if !ok {
		return value{}, false
	}
	// The function's own signature, adapted to the function-type ABI
	// (finding #721); a Word64 parameter or result is unsigned (#1160).
	innerRet, inner := funcOwnLLVM(sym.Type)
	outerRet, outer := funcTypeLLVM(sym.Type)
	var unsigned, unsignedRets []bool
	if sym.Type != nil {
		for _, p := range sym.Type.Params {
			unsigned = append(unsigned, check.IsWord(p))
		}
		for _, r := range sym.Type.Returns {
			unsignedRets = append(unsignedRets, check.IsWord(r))
		}
	}
	return value{reg: l.closureForAdapt(e.mangled, sym.Name, outerRet, innerRet, outer, inner, unsigned, unsignedRets), ty: "ptr"}, true
}

// isWideNeg reports whether x, an integer negation, has a worst case that
// does not fit the signed 64-bit word.
func (l *lowerer) isWideNeg(x *parse.UnaryExpr) bool {
	if ti := l.cr.TypeOf[x.X]; ti == nil || ti.Kind == check.TkDecimal || ti.Kind == check.TkReal {
		return false
	}
	iv, ok := check.IntIntervalOf(l.cr, x)
	return ok && iv.Runtime && !iv.FitsI64()
}
