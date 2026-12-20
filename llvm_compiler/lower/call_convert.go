package lower

import (
	"math/big"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
)

// lowerConstructor lowers `Type(field = value, ...)` into an obj_new
// call followed by a field_set per named argument. Positional
// arguments are matched to field names by index if the type's field
// layout is known; otherwise a synthetic `_N` key is used so the
// runtime can still retrieve them.
// lowerConstructor lowers `Type(field = value, ...)` into either:
//   - (known layout) brava_rt_alloc + getelementptr inbounds + store per field
//   - (fallback) brava_rt_obj_new + field_set per field
//
// The fast path uses the group's declared-order struct layout so that
// field access is a direct pointer offset rather than a dictionary lookup.
// The fallback applies when the group is generic or the checker did not
// resolve the field layout.
// parseInt64Literal parses the raw text of a Brava integer literal as
// captured by parse_expr.go's INT-keyed Map arg branch. Underscores
// (Brava digit grouping) are stripped before delegating to strconv.
// Hex / octal / binary literal prefixes are recognised. Returns
// ok=false on parse failure so callers can decide whether to fall
// back to the String wrap path. Used by lowerConstructor for
// finding #113's numeric-Map-key fix.
func parseInt64Literal(s string) (int64, bool) {
	clean := strings.ReplaceAll(s, "_", "")
	base := 10
	switch {
	case strings.HasPrefix(clean, "0x") || strings.HasPrefix(clean, "0X"):
		clean = clean[2:]
		base = 16
	case strings.HasPrefix(clean, "0b") || strings.HasPrefix(clean, "0B"):
		clean = clean[2:]
		base = 2
	case strings.HasPrefix(clean, "0o") || strings.HasPrefix(clean, "0O"):
		clean = clean[2:]
		base = 8
	}
	if base == 10 {
		n, err := strconv.ParseInt(clean, base, 64)
		if err != nil {
			return 0, false
		}
		return n, true
	}
	u, err := strconv.ParseUint(clean, base, 64)
	if err != nil {
		return 0, false
	}
	return int64(u), true
}

// literalTI is the Set or Map type the literal x builds, for its
// de-duplication (R-07-LIT-12/-13) and its ascending order
// (R-07-COLL-4): the first of the literal's own type, the type of the
// slot the checker saw it bound to (literalCollType), the type of the
// inline block it is written into (litDestTI) and the type of its
// elements (a Set) or keys (a Map) that names the element or key. A
// literal written anywhere — a local, an argument, a result, a group
// field, a variant payload, an element of another literal — collapses
// and orders the same way (finding #1127).
func (l *lowerer) literalTI(x *parse.CallExpr) (*check.TypeInfo, bool) {
	own := l.cr.TypeOf[x]
	kind := check.TkSet
	if own != nil && own.Kind == check.TkCollection {
		kind = check.TkCollection
	} else if id, ok := x.Func.(*parse.IdentExpr); ok && (id.Name.Name == "Map" || id.Name.Name == "BoundedMap") {
		kind = check.TkCollection
	}
	named := func(t *check.TypeInfo) bool {
		if t == nil || t.Kind != kind {
			return false
		}
		if kind == check.TkSet {
			e := setElemType(t)
			return e != nil && e.Kind != check.TkBad
		}
		k := collKeyType(t)
		return k != nil && k.Kind != check.TkBad
	}
	var dest *check.TypeInfo
	if l.litDestCall == x {
		dest = l.litDestTI
	}
	for _, t := range []*check.TypeInfo{l.literalCollType(x), l.cr.LiteralColls[x], dest} {
		if named(t) {
			return t, true
		}
	}
	// No context names the parts: the literal's own elements (keys) do.
	for _, a := range x.Args {
		var e parse.Expr
		switch {
		case kind == check.TkSet && a.Name.Name == "" && a.KeyExpr == nil:
			e = a.Value
		case kind == check.TkCollection && a.KeyExpr != nil:
			e = a.KeyExpr
		}
		if e == nil {
			continue
		}
		et := l.exprTypeInfo(e)
		if et == nil || et.Kind == check.TkBad {
			continue
		}
		if kind == check.TkSet {
			return &check.TypeInfo{Kind: check.TkSet, Elem: et}, true
		}
		var vt *check.TypeInfo
		if own != nil {
			vt = collValueType(own)
		}
		if vt == nil {
			vt = l.exprTypeInfo(a.Value)
		}
		return &check.TypeInfo{Kind: check.TkCollection, Key: et, Value: vt}, true
	}
	return own, own != nil
}

func (l *lowerer) lowerConstructor(x *parse.CallExpr, name string, ti *check.TypeInfo) value {
	// TkClass-vs-TkSequence dispatch (brief 19 close, F1). When the
	// callee name matches a universe collection type, prefer the
	// universe TypeInfo so `List(Score) = List()` lowers via
	// brava_rt_seq_new even when `Collections.List` is loaded as a
	// real package and `name` resolves to a SymClass with TkClass.
	if bt, ok := check.BuiltinTypes()[name]; ok {
		switch bt.Kind {
		case check.TkSequence, check.TkSet, check.TkCollection:
			ti = bt
		}
	}
	// Collection types use dedicated runtime allocators.
	if ti != nil {
		switch ti.Kind {
		case check.TkSequence, check.TkSet:
			obj := l.b.FreshReg()
			if l.litDest != "" {
				obj, l.litDest = l.litDest, ""
			} else {
				l.emitLiteralSeqNew(obj, x, ti.Kind)
			}
			// #401: a Set literal of group / class elements collapses
			// content-equal elements (R-07-LIT computed duplicates).
			setEq := ""
			if ti.Kind == check.TkSet {
				if rti, ok := l.literalTI(x); ok && rti != nil && rti.Kind == check.TkSet {
					if eqFn, ok := l.collKeyEq(rti); ok {
						setEq = eqFn
						l.ensureExtern("@brava_rt_set_add_inplace_eq")
					}
				}
			}
			// Finding #423 (R-07-LIT-12): computed duplicates in a Set
			// literal of scalar or String elements collapse too — the
			// literal used to append blindly, so Set(x, x) had count 2.
			setAdd := ""
			if ti.Kind == check.TkSet && setEq == "" {
				var elem *check.TypeInfo
				if rti, ok := l.literalTI(x); ok && rti != nil && rti.Kind == check.TkSet {
					elem = rti.Elem
					if elem == nil && len(rti.Params) > 0 {
						elem = rti.Params[0]
					}
				}
				if elem != nil {
					switch elem.Kind {
					case check.TkSequence:
						if !seqByContent(elem) {
							break
						}
						setAdd = "str" // a List element (a String) by content
						l.ensureExtern("@brava_rt_set_add_inplace_seq")
					case check.TkIntegral, check.TkCountable, check.TkRange, check.TkByte,
						check.TkEnum, check.TkBoolean, check.TkChar, check.TkDecimal:
						setAdd = "scalar"
						l.ensureExtern("@brava_rt_set_add_inplace")
					}
				}
			}
			litElem := setElemType(l.literalCollType(x))
			for _, a := range x.Args {
				v := l.lowerExprV(a.Value)
				if check.IsWide(litElem) {
					v = l.wideValue(v, a.Value) // finding #514
				}
				// `List(0, NONE)` of `@T`: each element takes its option (a
				// present 0 is not NONE) and the slot its box (finding #1005).
				v = l.toSlotForm(v, litElem)
				if setEq != "" {
					l.emitRTCall("void @brava_rt_set_add_inplace_eq(ptr %s, i64 %s, ptr %s)", obj, slotEncode(l.b, v), setEq)
					continue
				}
				switch setAdd {
				case "str":
					l.emitRTCall("void @brava_rt_set_add_inplace_seq(ptr %s, ptr %s)", obj, coerce(l.b, v, "ptr"))
					continue
				case "scalar":
					l.emitRTCall("void @brava_rt_set_add_inplace(ptr %s, i64 %s)", obj, slotEncode(l.b, v))
					continue
				}
				l.emitRTCall("void @brava_rt_seq_append(ptr %s, i64 %s)", obj, slotEncode(l.b, v))
			}
			if ti.Kind == check.TkSet {
				// R-07-COLL-4: a Set literal iterates ascending (#408).
				if rti, ok := l.literalTI(x); ok && rti != nil && rti.Kind == check.TkSet {
					l.emitAscendingOrder(obj, rti)
				}
			}
			return value{reg: obj, ty: "ptr"}
		case check.TkCollection:
			// Resolve the contextual key type so a numeric-literal key in
			// the source (`Map(1 = "low")` for `Map(Priority, String)`)
			// lowers as an integer-shaped ptrtoint cell rather than a
			// String-wrapped "1" — finding #113. The `ti` passed in is
			// the generic universe Map (Key/Value both nil); the
			// checker's TypeOf on the constructor call expression
			// carries the fully-resolved shape inherited from the
			// surrounding assignment / parameter slot.
			keyIsString := false
			var keyTI *check.TypeInfo
			if rti, ok := l.literalTI(x); ok && rti != nil && rti.Kind == check.TkCollection {
				kTy := rti.Key
				if kTy == nil && len(rti.Params) >= 1 {
					kTy = rti.Params[0]
				}
				keyTI = kTy
				if seqByContent(kTy) { // a String key among them
					keyIsString = true
				}
			} else {
				// Fallback when TypeOf is not populated: assume
				// String-keyed Map, matching pre-#113 behaviour.
				keyIsString = true
			}
			obj := l.b.FreshReg()
			if l.litDest != "" {
				obj, l.litDest = l.litDest, ""
			} else {
				l.emitLiteralSeqNew(obj, x, ti.Kind)
			}
			litVal := collValueType(l.literalCollType(x))
			for _, a := range x.Args {
				v := l.lowerExprV(a.Value)
				if check.IsWide(litVal) {
					v = l.wideValue(v, a.Value) // finding #514
				}
				v = l.toSlotForm(v, litVal) // an optional value's option (finding #1005)
				var kv *value
				if a.KeyExpr != nil {
					k := l.lowerExprV(a.KeyExpr)
					kv = &k
				}
				l.mapLiteralEntry(x, a, obj, v, kv, keyIsString, keyTI)
			}
			// R-07-COLL-4: a Map literal iterates in ascending key order (#408).
			if rti, ok := l.literalTI(x); ok && rti != nil && rti.Kind == check.TkCollection {
				l.emitAscendingOrder(obj, rti)
			}
			return value{reg: obj, ty: "ptr"}
		}
	}
	// Fast path: known struct layout (an instance of a generic group its
	// own, inst_layout.go).
	if gl, ok := l.groupLayouts[name]; ok {
		if gl.generic {
			for _, t := range []*check.TypeInfo{l.callDestType(x), l.cr.TypeOf[x], ti} {
				if il, found := l.layoutForTypeInfo(t); found && !il.generic {
					gl = il
					break
				}
			}
		}
		var obj string
		if l.groupFrameCall == x {
			// A frame group local (finding #845): its storage is the
			// frame's, behind an immortal header (groupFrameSlot), so no
			// holder's drop frees it (finding #846).
			obj = l.groupFrameDest
			l.groupFrameCall, l.groupFrameDest = nil, ""
		} else {
			obj = l.allocObject(gl)
		}
		l.inlineFieldInit(gl, obj)
		// supplied[i] tracks whether the caller named or positionally
		// supplied field i. After the supplied-arg loop, any field
		// with supplied[i] == false and a declared default
		// (gl.fieldDefaults[i] != nil) gets the default stored at its
		// slot. Brief 51 / finding #42 gap A.
		supplied := make([]bool, len(gl.fieldNames))
		// Template form detection (brief 58 / finding #42 gap B). When
		// the first positional arg has no name AND its resolved type
		// is the same group type as the constructor target, treat it
		// as a template: copy every field from the template into the
		// new instance, mark all slots supplied (so the default-
		// application pass skips them), then continue with the
		// remaining args as named overrides. The check side
		// (ruleGroupTemplate / R-04-TEMPLATE-2) has already validated
		// that the template type matches the target group.
		argOffset := 0
		if len(x.Args) >= 1 && x.Args[0].Name.Name == "" {
			// Finding #411: exprTypeInfo (not a bare TypeOf read) so a
			// constructor-INFERRED template source (`t = Pt(...)` then
			// `Pt(t, y = 2)`) is recognised — the bare read returned
			// nil, the template was treated as a positional FIELD
			// value, and the first field received the group POINTER.
			if tt := l.exprTypeInfo(x.Args[0].Value); tt != nil &&
				(tt.Kind == check.TkGroup || tt.Kind == check.TkClass) &&
				l.baseTypeName(tt) == name { // an instance resolves to its generic base (#461)
				tmpl := l.lowerExprV(x.Args[0].Value)
				tmplPtr := coerce(l.b, tmpl, "ptr")
				// A `from` template lends its fields: the new value
				// takes a reference to each holder field it keeps
				// (finding #845; ownedHeld).
				// When the value does not carry its references, ownValue
				// takes them all where it is bound.
				retainKept := l.ctorFromTemplate(x)
				overridden := map[string]bool{}
				for _, a := range x.Args[1:] {
					overridden[a.Name.Name] = true
				}
				for i := range gl.fieldNames {
					tfp := l.fieldGEP(gl, tmplPtr, i)
					ifp := l.fieldGEP(gl, obj, i)
					fty := gl.fieldTypes[i]
					vreg := l.loadField(gl, tfp, i, nil)
					if !l.inlineFieldStoreValue(gl, obj, i, value{reg: vreg, ty: fty}) {
						l.storeField(gl, ifp, i, vreg)
						if fti := groupFieldType(ti, gl.fieldNames[i]); retainKept && !overridden[gl.fieldNames[i]] &&
							l.holdsEnds(fti, 0) {
							l.walkHeld("retain", value{reg: vreg, ty: fty}, fti)
						}
						if fti := l.instFieldType(tt, groupFieldType(tt, gl.fieldNames[i])); !overridden[gl.fieldNames[i]] && l.boxedField(gl, i, fti) {
							// A kept boxed field: the new value shares the
							// template's box and holds its own reference
							// (tt, the template's type, is the instance).
							l.b.Emit("call void %s(ptr %s)", l.boxPartFn("retain"), vreg)
						}
					}
					supplied[i] = true
				}
				argOffset = 1
			}
		}
		for i, a := range x.Args[argOffset:] {
			fieldName := a.Name.Name
			if fieldName == "" && i < len(gl.fieldNames) {
				fieldName = gl.fieldNames[i]
			}
			v := l.lowerExprV(a.Value)
			idx, found := gl.fieldIndex(fieldName)
			if !found {
				// Unknown field — fall back to field_set for this one.
				ptr, _ := l.stringGEP(fieldName)
				arg := coerce(l.b, v, "i64")
				l.emitRTCall("void @brava_rt_field_set(ptr %s, ptr %s, i64 %s)",
					obj, ptr, arg)
				continue
			}
			fp := l.fieldGEP(gl, obj, idx)
			fieldTy := gl.fieldTypes[idx]
			var arg string
			if check.IsSinkBudget(groupFieldType(ti, fieldName)) {
				// a sink budget (SinkOptions, SinkTimeout): the Time
				// Duration's count of microseconds
				arg = l.durationMicroseconds(v)
			} else {
				arg = coerce(l.b, v, fieldTy)
			}
			l.storeField(gl, fp, idx, arg)
			supplied[idx] = true
		}
		// SinkResult (R-15-SINK-4) is a runtime-declared group: an omitted
		// annotations member is an empty Map and an omitted exit_code is NONE.
		if name == "SinkResult" && len(gl.fieldNames) == 3 {
			for i, fname := range gl.fieldNames {
				if supplied[i] {
					continue
				}
				fp := l.fieldGEP(gl, obj, i)
				switch fname {
				case "annotations":
					m := l.b.FreshReg()
					var mt *check.TypeInfo
					if st := l.cr.TypeOf[x]; st != nil {
						for _, f := range st.Fields {
							if f.Name == "annotations" {
								mt = f.Type
							}
						}
					}
					l.emitSeqNew(m, mt)
					l.b.Emit("store ptr %s, ptr %s", m, fp)
				case "exit_code":
					l.storeField(gl, fp, i, "zeroinitializer") // NONE, at its cell storage
				}
				supplied[i] = true
			}
		}
		// SinkOptions (R-15-REG-2): priority 0, budget 5 s (in microseconds)
		// when left out.
		if name == "SinkOptions" && len(gl.fieldNames) == 2 {
			for i, fname := range gl.fieldNames {
				if supplied[i] {
					continue
				}
				fp := l.fieldGEP(gl, obj, i)
				def := "0"
				if fname == "budget" {
					def = defaultSinkBudgetMicroseconds
				}
				l.storeField(gl, fp, i, def)
				supplied[i] = true
			}
		}
		// Default application: every unsupplied field with a declared
		// default expression gets a synthesised store. The default
		// expression lowers in the current function context (defaults
		// must be self-contained — the spec disallows references to
		// other group fields). Fields with neither a supplied value
		// nor a default are left uninitialised; the type checker
		// (brief 50) rejects unsupplied-required calls upstream.
		if len(gl.fieldDefaults) == len(gl.fieldNames) {
			for i, def := range gl.fieldDefaults {
				if supplied[i] || def == nil {
					continue
				}
				// A `delta` member's default (`rate: Voltage = 1.0`) lowers
				// to its i128-scaled immediate, as a delta initialiser does;
				// the plain path emitted `zext double to i128`.
				var v value
				if fti := groupFieldType(ti, gl.fieldNames[i]); fti != nil && fti.Kind == check.TkDecimal {
					v = l.lowerExprMaybeDelta(def, fti)
				} else {
					v = l.lowerExprV(def)
				}
				fp := l.fieldGEP(gl, obj, i)
				fieldTy := gl.fieldTypes[i]
				arg := coerce(l.b, v, fieldTy)
				l.storeField(gl, fp, i, arg)
				supplied[i] = true
			}
		}
		// Brief 63 / finding #42 gap F — zero-init option slots.
		// Any field that is option-typed (LLVM shape `{i1, T}`), has
		// no supplied arg, and has no declared default reads from the
		// uninitialised brava_rt_alloc buffer otherwise; the absent-
		// flag at slot 0 then comes back as garbage and `.field?`
		// returns truthy for a never-set field. Spec §4.1.1 mandates
		// that an `@T` member defaulted-omitted reads as NONE.
		//
		// The type checker (brief 50) rejects an unsupplied required
		// non-option field upstream, so non-option slots here are
		// reachable only when fieldDefaults[i] != nil — which the
		// default-application loop above has already stored and
		// marked supplied. Required fields with neither arg nor
		// default never reach this point.
		for i := range gl.fieldNames {
			if supplied[i] || gl.inlineCap(i) != 0 {
				continue // an inline field starts empty (#839)
			}
			fieldTy := gl.fieldTypes[i]
			// Finding #405: a GROUP-reference `@T` member lowers as a
			// plain `ptr` slot (not the {i1, T} scalar box), so the
			// option-box zero-init below skipped it and an omitted
			// `next: @Node` read uninitialised heap — a garbage
			// non-null pointer that made `n.next?` truthy forever
			// (infinite walks / access violations on the canonical §8
			// linked structure). §4.1.1: an omitted @T member is NONE.
			if fieldTy == "ptr" {
				fp := l.fieldGEP(gl, obj, i)
				l.b.Emit("store ptr null, ptr %s", fp)
				continue
			}
			if !strings.HasPrefix(fieldTy, "{i1,") {
				continue
			}
			fp := l.fieldGEP(gl, obj, i)
			l.storeField(gl, fp, i, "zeroinitializer") // NONE, at its cell storage
		}
		return value{reg: obj, ty: "ptr"}
	}
	// Fallback: runtime obj_new + field_set.
	slots := 0
	if ti != nil {
		slots = len(ti.Fields)
	}
	if slots == 0 {
		slots = len(x.Args)
	}
	obj := l.b.FreshReg()
	l.emitRTCallAssign(obj, "ptr @brava_rt_obj_new(i64 %d)", slots)
	for i, a := range x.Args {
		v := l.lowerExprV(a.Value)
		fieldName := a.Name.Name
		if fieldName == "" && ti != nil && i < len(ti.Fields) {
			fieldName = ti.Fields[i].Name
		}
		if fieldName == "" {
			fieldName = "_" + itoa(i)
		}
		ptr, _ := l.stringGEP(fieldName)
		arg := coerce(l.b, v, "i64")
		l.emitRTCall("void @brava_rt_field_set(ptr %s, ptr %s, i64 %s)",
			obj, ptr, arg)
	}
	return value{reg: obj, ty: "ptr"}
}

// isPrimitiveKind reports whether a TypeKind corresponds to a built-in
// scalar or numeric type for which T(x) is a type conversion, not a
// constructor call.
func isPrimitiveKind(k check.TypeKind) bool {
	switch k {
	case check.TkIntegral, check.TkCountable, check.TkReal, check.TkByte,
		check.TkChar, check.TkBoolean, check.TkUnit,
		check.TkRange, check.TkEnum, check.TkDecimal:
		return true
	}
	return false
}

// lowerTypeConversion lowers a primitive type-conversion call like
// Count(x), Integral(x), Real(x). These evaluate the single argument
// and coerce it to the target LLVM type.
//
// Delta-typed conversion (Currency(0.10), Voltage(3.3000), ...) is
// special-cased here per the decimal/i128 M1 storage rep: a real-
// literal argument lowers directly to an i128 immediate scaled by
// 10^K (K = ti.DecScale), with half-to-even rounding on any
// precision past K.
//
// M4 (cross-precision conversions, finding #52) adds runtime-valued
// arms when the source is a different delta type (scale demote /
// promote), an IEEE-float type (float-to-delta), or an integer range
// type. The reverse — delta-to-float and delta-to-integer — is
// handled by the source-type branch of the same dispatch.
func (l *lowerer) lowerTypeConversion(x *parse.CallExpr, ti *check.TypeInfo) value {
	// R-02-GLYPH-6: `CodePoint(b)` of a glyph-enumeration value is the
	// member's glyph (or number, for a code enumeration), not its ordinal.
	if ti != nil && ti.Kind == check.TkChar && len(x.Args) == 1 {
		if at := l.exprTypeInfo(x.Args[0].Value); at != nil && at.Kind == check.TkEnum &&
			(at.EnumGlyphs != nil || at.EnumCodes != nil) {
			return l.lowerGlyphToCodePoint(x.Args[0].Value, at)
		}
	}
	if ti != nil && ti.Kind == check.TkDecimal {
		if v, ok := l.tryDeltaLiteralConvert(x.Args[0].Value, ti); ok {
			return v
		}
	}
	// Finding #506: a conversion to or from an unsigned 64-bit word type,
	// or of a wide (more than 64-bit worst case) integer expression to a
	// bounded integer type, checks the exact value at 128 bits — each
	// side read by its own signedness — then narrows.
	// A wide range (finding #514) on either side takes the same path.
	if lo, hi, ok := l.wideConversion(x, ti); ok {
		return l.wideConversionV(l.lowerWide(x.Args[0].Value), x.Args[0].Value, ti, lo, hi)
	}
	arg := l.lowerExprV(x.Args[0].Value)
	srcTI := l.cr.TypeOf[x.Args[0].Value]

	// M4 conversion arms — runtime-valued cross-precision conversions
	// involving a delta type on either side. Dispatch on (source, target)
	// flavour; each emits the appropriate scale / rounding sequence.
	if conv, ok := l.lowerDeltaConversion(arg, srcTI, ti); ok {
		return conv
	}
	if arg.ty == "i128" && ti != nil && ti.Kind != check.TkDecimal && (srcTI == nil || srcTI.Kind != check.TkDecimal) {
		// An exact 128-bit integer result (an operation on a wide range,
		// finding #514) converted to a narrower integer: checked exactly.
		lo, hi, ok := boundsI128(ti)
		if !ok {
			lo, hi = minI64, big.NewInt(1<<63-1)
		}
		l.emitI128BoundCheck(arg.reg, lo, hi, "RangeOverflow")
		r := l.b.FreshReg()
		l.b.Emit("%s = trunc i128 %s to i64", r, arg.reg)
		v := value{reg: r, ty: "i64"}
		if target := ir.LLVMType(ti); target != "i64" && isIntType(target) {
			v = value{reg: coerce(l.b, v, target), ty: target}
		}
		return v
	}

	target := ir.LLVMType(ti)
	// Finding #166 / #306 — an out-of-range explicit `T(x)` conversion
	// to a bounded integer destination (range subtype OR Byte) panics
	// ConversionOverflow. The check runs on the source value at word
	// width BEFORE the narrowing coerce: a Byte target stores i8, where
	// the out-of-range bits are already gone, so the post-coerce check
	// the old `TkRange && target == "i64"` guard performed could never
	// fire for narrow-storage destinations.
	if lo, hi, ok := boundsOf(ti); ok && isIntType(arg.ty) {
		val := arg.reg
		if arg.ty != "i64" {
			// Widen sign-aware on the SOURCE type's domain (a signed
			// range stored narrow sext's; Byte and unsigned ranges zext).
			ext := "zext"
			if srcLo, _, sok := boundsOf(srcTI); sok && srcLo < 0 {
				ext = "sext"
			}
			r := l.b.FreshReg()
			l.b.Emit("%s = %s %s %s to i64", r, ext, arg.ty, val)
			val = r
		}
		l.emitBoundCheck(val, lo, hi, "RangeOverflow")
	}
	if target == "double" && isIntType(arg.ty) && arg.ty != "i64" && arg.ty != "i128" {
		// An integer stored narrower than the word widens by its own
		// type's sign before it becomes a real: Byte(200) and a 0..255
		// range stored in i8 are unsigned (FX14; coerce's sitofp read
		// them signed, 128 -> -128.0).
		ext := "zext"
		if srcLo, _, sok := boundsOf(srcTI); sok && srcLo < 0 {
			ext = "sext"
		}
		if arg.ty == "i1" {
			ext = "zext"
		}
		r := l.b.FreshReg()
		l.b.Emit("%s = %s %s %s to i64", r, ext, arg.ty, arg.reg)
		arg = value{reg: r, ty: "i64"}
	}
	if arg.ty != target {
		arg = value{reg: coerce(l.b, arg, target), ty: target}
	}
	// Finding #313 — a `digits` destination checks the converted value
	// against its declared T'first..T'last (ConversionOverflow); a
	// narrower-range float destination otherwise silently retained the
	// out-of-range value.
	if ti != nil && ti.Kind == check.TkReal && target == "double" {
		l.emitFloatBoundCheckNamed(arg.reg, ti, "RangeOverflow")
	}
	return arg
}

// wideConversion reports a conversion `T(e)` that checks the exact value
// at 128 bits (finding #506): to or from an unsigned 64-bit word type, or
// of a wide integer expression or range to a bounded integer type
// (finding #514); lo..hi are T's exact bounds (an `Integral` target's,
// the signed 64-bit word's). Shared by both paths.
func (l *lowerer) wideConversion(x *parse.CallExpr, ti *check.TypeInfo) (*big.Int, *big.Int, bool) {
	argExpr := x.Args[0].Value
	// A Hardware.Uint64 target too: its range passes the signed word, so
	// `Hardware.Uint64(x)` is checked at 128 bits against 0 .. 2**64 - 1
	// (§2.10: an explicit conversion panics RangeOverflow outside the
	// target's range), whatever the operand's width.
	if !(check.IsWord(ti) || check.IsWide(ti) || isHwUint64(ti) || l.isWordExpr(argExpr) || l.isWideTyped(argExpr) || l.isWideInt(argExpr)) {
		return nil, nil, false
	}
	lo, hi, ok := boundsI128(ti)
	if !ok && ti != nil && (ti.Kind == check.TkIntegral || ti.Kind == check.TkCountable) {
		// Integral(x): the unbounded integer's storage is the signed
		// 64-bit word.
		lo, hi, ok = big.NewInt(-1<<63), big.NewInt(1<<63-1), true
	}
	return lo, hi, ok && l.isIntegerExpr(argExpr)
}

// wideConversionV is wideConversion's value core: w, the argument's exact
// value at 128 bits (lowerWide), checked against lo..hi unless its
// interval lies inside them, then narrowed to T's storage.
func (l *lowerer) wideConversionV(w string, argExpr parse.Expr, ti *check.TypeInfo, lo, hi *big.Int) value {
	if iv, known := check.IntIntervalOf(l.cr, argExpr); (!known || (l.debugMode && iv.Runtime) || iv.Lo.Cmp(lo) < 0 || iv.Hi.Cmp(hi) > 0) && !l.provenWithin(argExpr, lo, hi) {
		l.emitI128BoundCheck(w, lo, hi, "RangeOverflow")
	}
	if check.IsWide(ti) {
		return value{reg: w, ty: "i128"}
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = trunc i128 %s to i64", r, w)
	v := value{reg: r, ty: "i64"}
	if target := ir.LLVMType(ti); target != "i64" {
		v = value{reg: coerce(l.b, v, target), ty: target}
	}
	return v
}

// lowerDeltaConversion handles the M4 cross-precision conversion arms
// for finding #52: every (source, target) flavour combination that
// involves a delta type on at least one side and is not a same-type
// no-op. Returns (zero, false) when no delta is involved or when the
// kinds match (the generic coerce path handles identity).
func (l *lowerer) lowerDeltaConversion(arg value, srcTI, dstTI *check.TypeInfo) (value, bool) {
	if srcTI == nil || dstTI == nil {
		return value{}, false
	}
	srcDelta := srcTI.Kind == check.TkDecimal
	dstDelta := dstTI.Kind == check.TkDecimal
	if !srcDelta && !dstDelta {
		return value{}, false
	}

	switch {
	case srcDelta && dstDelta:
		// Same-K is identity (bounds still checked — finding #313: a
		// same-scale narrowing like Money(w) from a wider Wider must
		// panic ConversionOverflow when the value is outside Money's
		// declared range). Otherwise scale demote (half-to-even) or
		// scale promote (exact).
		if srcTI.DecScale == dstTI.DecScale {
			l.emitDeltaRangeCheckNamed(arg.reg, dstTI, "RangeOverflow")
			return arg, true
		}
		if dstTI.DecScale > srcTI.DecScale {
			factor := pow10Decimal(dstTI.DecScale - srcTI.DecScale)
			// The scaled storage is checked: a product past the 128-bit
			// word is out of every delta range, not a wrapped value
			// (R-02-DELTA-CONV-PROMOTE, finding #1671's class).
			r := l.emitWideArith(scan.STAR, arg.reg, factor)
			l.emitDeltaRangeCheckNamed(r, dstTI, "RangeOverflow")
			return value{reg: r, ty: "i128"}, true
		}
		// Demotion — divide with half-to-even rounding.
		factor := pow10Decimal(srcTI.DecScale - dstTI.DecScale)
		factorReg := l.b.FreshReg()
		l.b.Emit("%s = add i128 0, %s", factorReg, factor)
		v := l.emitDeltaHalfEven(arg.reg, factorReg)
		l.emitDeltaRangeCheckNamed(v.reg, dstTI, "RangeOverflow")
		return v, true

	case !srcDelta && dstDelta:
		// Source is IEEE-float, target is delta. Convert source to
		// double; multiply by 10^K (as double); fptosi to i128.
		if srcTI.Kind == check.TkReal {
			dbl := coerce(l.b, arg, "double")
			scale := pow10Decimal(dstTI.DecScale)
			scaleDbl := l.b.FreshReg()
			l.b.Emit("%s = uitofp i64 %s to double", scaleDbl, scale)
			mul := l.b.FreshReg()
			l.b.Emit("%s = fmul double %s, %s", mul, dbl, scaleDbl)
			r := l.b.FreshReg()
			l.b.Emit("%s = fptosi double %s to i128", r, mul)
			l.emitDeltaRangeCheckNamed(r, dstTI, "RangeOverflow")
			return value{reg: r, ty: "i128"}, true
		}
		// Source is integer-range / countable / Byte. Lift to i128,
		// multiply by 10^K. (TkByte added for finding #425 — a Byte
		// source previously fell through unscaled; Byte is unsigned, so
		// the widening is zext, not sext.)
		if srcTI.Kind == check.TkRange || srcTI.Kind == check.TkCountable ||
			srcTI.Kind == check.TkIntegral || srcTI.Kind == check.TkByte {
			extended := l.b.FreshReg()
			unsigned := srcTI.Kind == check.TkByte || check.IsWord(srcTI) || check.IsWideUnsigned(srcTI)
			if lo, _, ok := boundsOf(srcTI); ok && lo >= 0 {
				unsigned = true // a non-negative range stored narrow reads unsigned (FX14)
			}
			switch {
			case arg.ty == "i128":
				if unsigned {
					// Past the signed word it is above every delta range.
					l.emitI128BoundCheck(arg.reg, big.NewInt(0), new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 127), big.NewInt(1)), "RangeOverflow")
				}
				l.b.Emit("%s = add i128 0, %s", extended, arg.reg)
			case unsigned:
				l.b.Emit("%s = zext %s %s to i128", extended, arg.ty, arg.reg)
			default:
				l.b.Emit("%s = sext %s %s to i128", extended, arg.ty, arg.reg)
			}
			factor := pow10Decimal(dstTI.DecScale)
			var r string
			if arg.ty == "i128" {
				// A 128-bit source can overflow the scaled storage: the
				// product is checked, an overflow is out of every delta
				// range (FX14: it wrapped into range).
				r = l.emitWideArith(scan.STAR, extended, factor)
			} else {
				r = l.b.FreshReg()
				l.b.Emit("%s = mul i128 %s, %s", r, extended, factor)
			}
			l.emitDeltaRangeCheckNamed(r, dstTI, "RangeOverflow")
			return value{reg: r, ty: "i128"}, true
		}

	case srcDelta && !dstDelta:
		// Source is delta, target is IEEE-float: sitofp i128 → double,
		// divide by 10^K.
		if dstTI.Kind == check.TkReal {
			dbl := l.b.FreshReg()
			l.b.Emit("%s = sitofp i128 %s to double", dbl, arg.reg)
			scale := pow10Decimal(srcTI.DecScale)
			scaleDbl := l.b.FreshReg()
			l.b.Emit("%s = uitofp i64 %s to double", scaleDbl, scale)
			r := l.b.FreshReg()
			l.b.Emit("%s = fdiv double %s, %s", r, dbl, scaleDbl)
			l.emitFloatBoundCheckNamed(r, dstTI, "RangeOverflow")
			return value{reg: r, ty: "double"}, true
		}
		// Source is delta, target is a bounded integer (range subtype,
		// Byte, Count). Divide by 10^K with half-to-even, range-check at
		// word width, then narrow to the target's LLVM type. The check
		// runs on the i64 value BEFORE any sub-word truncation (the
		// finding #306 discipline), replacing the old post-trunc guard
		// that only fired for `target == "i64"`.
		if dstTI.Kind == check.TkRange || dstTI.Kind == check.TkCountable ||
			dstTI.Kind == check.TkIntegral || dstTI.Kind == check.TkByte {
			factor := pow10Decimal(srcTI.DecScale)
			factorReg := l.b.FreshReg()
			l.b.Emit("%s = add i128 0, %s", factorReg, factor)
			rounded := l.emitDeltaHalfEven(arg.reg, factorReg)
			target := ir.LLVMType(dstTI)
			// the rounded value is checked exactly, at 128 bits, before
			// it is narrowed (a 128-bit delta's integer part may pass the
			// 64-bit word: its truncation could land inside the target's
			// bounds); a target with no bounds of its own (Integral) is
			// carried in the signed 64-bit word
			lo, hi, ok := boundsI128(dstTI)
			if !ok {
				lo, hi = minI64, big.NewInt(1<<63-1)
			}
			l.emitI128BoundCheck(rounded.reg, lo, hi, "RangeOverflow")
			if target == "i128" {
				return rounded, true // a 128-bit target (its bits; an unsigned one checked non-negative)
			}
			wide := l.b.FreshReg()
			l.b.Emit("%s = trunc i128 %s to i64", wide, rounded.reg)
			if target == "i64" {
				return value{reg: wide, ty: "i64"}, true
			}
			narrow := l.b.FreshReg()
			l.b.Emit("%s = trunc i64 %s to %s", narrow, wide, target)
			return value{reg: narrow, ty: target}, true
		}
	}
	return value{}, false
}

// emitDeltaHalfEven divides an i128 value by an i128 divisor with
// half-to-even rounding. Used by M4 conversions that demote scale.
// Mirrors the rounding shape in emitDeltaMulDiv but operates on a
// single i128 numerator (no i256 widening — the scale-demote case
// can never overflow on the divisor it produces).
func (l *lowerer) emitDeltaHalfEven(numerator, divisor string) value {
	quot := l.b.FreshReg()
	l.b.Emit("%s = sdiv i128 %s, %s", quot, numerator, divisor)
	rem := l.b.FreshReg()
	l.b.Emit("%s = srem i128 %s, %s", rem, numerator, divisor)

	neg := l.b.FreshReg()
	l.b.Emit("%s = sub i128 0, %s", neg, rem)
	cmpRem := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i128 %s, 0", cmpRem, rem)
	absRem := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i128 %s, i128 %s", absRem, cmpRem, rem, neg)

	twiceRem := l.b.FreshReg()
	l.b.Emit("%s = shl i128 %s, 1", twiceRem, absRem)

	negD := l.b.FreshReg()
	l.b.Emit("%s = sub i128 0, %s", negD, divisor)
	cmpDiv := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i128 %s, 0", cmpDiv, divisor)
	absDiv := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i128 %s, i128 %s", absDiv, cmpDiv, divisor, negD)

	gt := l.b.FreshReg()
	l.b.Emit("%s = icmp sgt i128 %s, %s", gt, twiceRem, absDiv)
	eq := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i128 %s, %s", eq, twiceRem, absDiv)

	andLow := l.b.FreshReg()
	l.b.Emit("%s = and i128 %s, 1", andLow, quot)
	qOdd := l.b.FreshReg()
	l.b.Emit("%s = icmp ne i128 %s, 0", qOdd, andLow)

	tieRoundUp := l.b.FreshReg()
	l.b.Emit("%s = and i1 %s, %s", tieRoundUp, eq, qOdd)
	roundUp := l.b.FreshReg()
	l.b.Emit("%s = or i1 %s, %s", roundUp, gt, tieRoundUp)

	qZero := l.b.FreshReg()
	l.b.Emit("%s = icmp eq i128 %s, 0", qZero, quot)
	signBasis := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i128 %s, i128 %s", signBasis, qZero, rem, quot)
	geZero := l.b.FreshReg()
	l.b.Emit("%s = icmp sge i128 %s, 0", geZero, signBasis)
	dirSign := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i128 1, i128 -1", dirSign, geZero)

	adj := l.b.FreshReg()
	l.b.Emit("%s = select i1 %s, i128 %s, i128 0", adj, roundUp, dirSign)
	rounded := l.b.FreshReg()
	l.b.Emit("%s = add i128 %s, %s", rounded, quot, adj)
	return value{reg: rounded, ty: "i128"}
}

// tryDeltaLiteralConvert lowers a real-literal (or integer-literal)
// argument to a delta-typed conversion call as an i128 immediate
// scaled by 10^K. Returns (value, true) when the argument is a
// statically-foldable literal; otherwise (zero, false) so the caller
// falls back to the generic conversion path. M1 of finding #52
// (decimal/i128-representation).
func (l *lowerer) tryDeltaLiteralConvert(e parse.Expr, ti *check.TypeInfo) (value, bool) {
	// Strip a single unary `-` so `Currency(-1.0)` reaches the literal.
	neg := false
	if u, ok := e.(*parse.UnaryExpr); ok && u.Op == scan.MINUS {
		neg = true
		e = u.X
	}
	switch lit := e.(type) {
	case *parse.RealLiteral:
		scaled, ok := scaleRealLiteralToI128(lit.Text, ti.DecScale)
		if !ok {
			return value{}, false
		}
		if neg {
			scaled = "-" + scaled
		}
		return value{reg: scaled, ty: "i128"}, true
	case *parse.IntLiteral:
		scaled, ok := scaleIntLiteralToI128(lit.Text, ti.DecScale)
		if !ok {
			return value{}, false
		}
		if neg {
			scaled = "-" + scaled
		}
		return value{reg: scaled, ty: "i128"}, true
	}
	return value{}, false
}

// scaleRealLiteralToI128 converts a Brava real-literal text spelling
// to the decimal string of its scaled integer representation
// `literal × 10^K`. Half-to-even rounding is applied to any precision
// past K. Returns ("", false) on malformed input. Used by the M1
// delta literal lowering to emit an `i128 <imm>` immediate at compile
// time.
func scaleRealLiteralToI128(text string, k int) (string, bool) {
	// Strip underscores and a leading sign.
	clean := strings.ReplaceAll(text, "_", "")
	sign := big.NewInt(1)
	switch {
	case strings.HasPrefix(clean, "+"):
		clean = clean[1:]
	case strings.HasPrefix(clean, "-"):
		sign = big.NewInt(-1)
		clean = clean[1:]
	}

	// Split mantissa / exponent.
	mant := clean
	expVal := 0
	for i := 0; i < len(clean); i++ {
		if clean[i] == 'e' || clean[i] == 'E' {
			mant = clean[:i]
			rest := clean[i+1:]
			esign := 1
			if len(rest) > 0 && (rest[0] == '+' || rest[0] == '-') {
				if rest[0] == '-' {
					esign = -1
				}
				rest = rest[1:]
			}
			n := 0
			for j := 0; j < len(rest); j++ {
				c := rest[j]
				if c < '0' || c > '9' {
					return "", false
				}
				n = n*10 + int(c-'0')
			}
			expVal = esign * n
			break
		}
	}

	// Locate decimal point.
	point := -1
	for i := 0; i < len(mant); i++ {
		if mant[i] == '.' {
			point = i
			break
		}
	}
	var intDigits, fracDigits string
	if point < 0 {
		intDigits = mant
	} else {
		intDigits = mant[:point]
		fracDigits = mant[point+1:]
	}
	for _, c := range intDigits {
		if c < '0' || c > '9' {
			return "", false
		}
	}
	for _, c := range fracDigits {
		if c < '0' || c > '9' {
			return "", false
		}
	}

	// Build the integer = (intDigits . fracDigits) × 10^expVal,
	// then multiply by 10^K. The result is (intDigits || fracDigits)
	// shifted by (expVal - len(fracDigits) + K) decimal places.
	if intDigits == "" {
		intDigits = "0"
	}
	digits := intDigits + fracDigits
	shift := expVal - len(fracDigits) + k
	mantInt := new(big.Int)
	if _, ok := mantInt.SetString(digits, 10); !ok {
		return "", false
	}
	if shift >= 0 {
		mantInt.Mul(mantInt, new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(shift)), nil))
	} else {
		// Negative shift — need to divide with half-to-even rounding.
		divisor := new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(-shift)), nil)
		quotient, remainder := new(big.Int).QuoRem(mantInt, divisor, new(big.Int))
		// Half-to-even rounding: compare 2|rem| against divisor.
		twoRemAbs := new(big.Int).Abs(remainder)
		twoRemAbs.Lsh(twoRemAbs, 1)
		cmp := twoRemAbs.Cmp(divisor)
		if cmp > 0 {
			// Round away from zero.
			if remainder.Sign() >= 0 {
				quotient.Add(quotient, big.NewInt(1))
			} else {
				quotient.Sub(quotient, big.NewInt(1))
			}
		} else if cmp == 0 {
			// Exactly half — round to even.
			if quotient.Bit(0) == 1 {
				if remainder.Sign() >= 0 {
					quotient.Add(quotient, big.NewInt(1))
				} else {
					quotient.Sub(quotient, big.NewInt(1))
				}
			}
		}
		mantInt = quotient
	}
	mantInt.Mul(mantInt, sign)
	return mantInt.String(), true
}

// scaleIntLiteralToI128 converts a Brava integer-literal text spelling
// (decimal only at this entry-point — hex / binary / octal in delta
// context are unusual but pass through) to the decimal string of its
// scaled integer representation `literal × 10^K`. Returns ("", false)
// on malformed input.
func scaleIntLiteralToI128(text string, k int) (string, bool) {
	clean := strings.ReplaceAll(text, "_", "")
	sign := big.NewInt(1)
	switch {
	case strings.HasPrefix(clean, "+"):
		clean = clean[1:]
	case strings.HasPrefix(clean, "-"):
		sign = big.NewInt(-1)
		clean = clean[1:]
	}
	base := 10
	switch {
	case strings.HasPrefix(clean, "0x") || strings.HasPrefix(clean, "0X"):
		base = 16
		clean = clean[2:]
	case strings.HasPrefix(clean, "0b") || strings.HasPrefix(clean, "0B"):
		base = 2
		clean = clean[2:]
	case strings.HasPrefix(clean, "0o") || strings.HasPrefix(clean, "0O"):
		base = 8
		clean = clean[2:]
	}
	n := new(big.Int)
	if _, ok := n.SetString(clean, base); !ok {
		return "", false
	}
	if k > 0 {
		n.Mul(n, new(big.Int).Exp(big.NewInt(10), big.NewInt(int64(k)), nil))
	}
	n.Mul(n, sign)
	return n.String(), true
}

// groupFieldType returns the declared type of the named field of a group
// or class TypeInfo, or nil.
func groupFieldType(ti *check.TypeInfo, name string) *check.TypeInfo {
	if ti == nil {
		return nil
	}
	for _, f := range ti.Fields {
		if f.Name == name {
			return f.Type
		}
	}
	return nil
}

// putBoxedLiteralKey puts the boxed 128-bit key keyReg (a delta or wide
// range literal key) and the slot val into the Map literal x's obj: by
// content, as every lookup of such a key compares (the box's `==`,
// coll_put_unique_eq; finding #903), a repeated key panicking
// DuplicateKey (R-07-LIT-13).
func (l *lowerer) putBoxedLiteralKey(x *parse.CallExpr, obj, keyReg, val string) {
	if eqFn, ok := l.collKeyEq(l.literalCollType(x)); ok {
		l.ensureExtern("@brava_rt_coll_put_unique_eq")
		l.emitRTCall("void @brava_rt_coll_put_unique_eq(ptr %s, ptr %s, i64 %s, ptr %s)", obj, keyReg, val, eqFn)
		return
	}
	l.emitRTCall("void @brava_rt_coll_put(ptr %s, ptr %s, i64 %s)", obj, keyReg, val)
}

// mapLiteralEntry puts one entry of the Map literal x into obj: the value v
// under the key a names, either the expression keyV (a computed key,
// distinct by R-07-LIT-13) or the key's source text (a literal key,
// encoded as the key type stores it). Shared by both paths (the OIR
// emitter's Map construction passes its own operands).
func (l *lowerer) mapLiteralEntry(x *parse.CallExpr, a parse.Argument, obj string, v value, keyV *value, keyIsString bool, keyTI *check.TypeInfo) {
	if a.KeyExpr != nil {
		// Finding #192 / R-07-LIT-9: an explicit-constructor
		// (or other expression) key on the literal side —
		// Map(Priority(1) = "x") — is preserved by the parser
		// as a.KeyExpr. Lower it exactly as the subscript
		// lookup does (expr.go TkCollection): a String key as
		// its Brava String ptr, any other key as
		// i64 -> inttoptr, so stored and looked-up keys
		// compare equal. Previously expression keys fell to
		// the "_0" interned-global collision path and lookups
		// panicked IndexOutOfRange.
		kv := *keyV
		var keyPtr string
		if keyIsString {
			keyPtr = coerce(l.b, kv, "ptr")
		} else {
			mapTI, _ := l.literalTI(x)
			keyInt := slotKey(l.b, l.keyFor(kv, mapTI))
			kp := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %s to ptr", kp, keyInt)
			keyPtr = kp
		}
		// #401: a group / class key replaces a content-equal key.
		if rti, ok := l.literalTI(x); ok && rti != nil && rti.Kind == check.TkCollection {
			if eqFn, ok := l.collKeyEq(rti); ok {
				// Computed keys are distinct by content
				// (R-07-LIT-13, finding #543).
				l.ensureExtern("@brava_rt_coll_put_unique_eq")
				l.emitRTCall("void @brava_rt_coll_put_unique_eq(ptr %s, ptr %s, i64 %s, ptr %s)",
					obj, keyPtr, slotEncode(l.b, v), eqFn)
				return
			}
		}
		// Finding #423 (R-07-LIT-13): computed keys must be
		// distinct — a repeat panics DuplicateKey.
		if keyIsString {
			l.ensureExtern("@brava_rt_coll_put_unique_seq")
			l.emitRTCall("void @brava_rt_coll_put_unique_seq(ptr %s, ptr %s, i64 %s)",
				obj, keyPtr, slotEncode(l.b, v))
		} else {
			l.ensureExtern("@brava_rt_coll_put_unique")
			l.emitRTCall("void @brava_rt_coll_put_unique(ptr %s, ptr %s, i64 %s)",
				obj, keyPtr, slotEncode(l.b, v))
		}
		return
	}
	key := a.Name.Name
	// Finding #47 M6: when the parser captures a string
	// literal key (a.Name.Name non-empty, e.g.
	// `Map("a" = 1)`), wrap the bytes in a Brava String
	// so the stored key has the same layout as the
	// String pointer the get-site uses. When the parser
	// captures an expression key (a.Name.Name empty,
	// e.g. `Map(a.id = a)` from R-08-CYCLE-2), preserve
	// the pre-M6 behaviour of routing through a single
	// interned "_0" global — this keeps the legacy
	// fluke-pass (every entry collides on the "_0"
	// pointer and last-write-wins consolidates the map)
	// intact pending the broader Map-literal grammar
	// fix that lets the parser keep expression keys.
	if key == "" && !a.KeyText {
		rawPtr, _ := l.stringGEP("_0")
		l.emitRTCall("void @brava_rt_coll_put(ptr %s, ptr %s, i64 %s)", obj, rawPtr, slotEncode(l.b, v))
		return
	}
	if !keyIsString {
		// Finding #317: Boolean / enum literal keys are captured
		// as raw token text ("FALSE", "Monday"); encode them as
		// the same i64 the lookup side produces (i1 0/1 for
		// Boolean, the 0-based EnumNames ordinal for an enum)
		// instead of falling through to the String wrap that no
		// probe ever matched.
		if keyTI != nil && (keyTI.Kind == check.TkBoolean || keyTI.Kind == check.TkEnum) {
			n := int64(-1)
			switch keyTI.Kind {
			case check.TkBoolean:
				switch key {
				case "TRUE":
					n = 1
				case "FALSE":
					n = 0
				}
			case check.TkEnum:
				for i, nm := range keyTI.EnumNames {
					if nm == key {
						n = int64(i)
						break
					}
				}
			}
			if n >= 0 {
				keyReg := l.b.FreshReg()
				l.b.Emit("%s = inttoptr i64 %d to ptr", keyReg, n)
				l.emitRTCall("void @brava_rt_coll_put(ptr %s, ptr %s, i64 %s)",
					obj, keyReg, slotEncode(l.b, v))
				return
			}
		}
		// Finding #312: a delta-keyed Map literal's numeric key
		// scales to its i128 fixed-point representation at
		// compile time (the M1 literal-conversion arithmetic),
		// then narrows to the i64 key cell — matching the
		// delta-propagated probe path (`m[0.10]`,
		// `contains_key(m, 0.10)`). Without this, "0.10" failed
		// the integer parse below and fell through to the
		// String wrap, so no delta probe ever matched.
		if keyTI != nil && keyTI.Kind == check.TkDecimal {
			var scaled string
			var okScale bool
			if strings.Contains(key, ".") {
				scaled, okScale = scaleRealLiteralToI128(key, keyTI.DecScale)
			} else {
				scaled, okScale = scaleIntLiteralToI128(key, keyTI.DecScale)
			}
			if okScale {
				// The key is a 128-bit value: its slot holds
				// the box (isBoxedElem).
				keyReg := coerce(l.b, value{reg: scaled, ty: "i128"}, "ptr")
				l.putBoxedLiteralKey(x, obj, keyReg, slotEncode(l.b, v))
				return
			}
		}
		// A wide-range key (finding #514): boxed likewise.
		if check.IsWide(keyTI) {
			if n, ok := new(big.Int).SetString(strings.ReplaceAll(key, "_", ""), 0); ok {
				keyReg := coerce(l.b, value{reg: n.String(), ty: "i128"}, "ptr")
				l.putBoxedLiteralKey(x, obj, keyReg, slotEncode(l.b, v))
				return
			}
		}
		// Finding #113: numeric-literal key. The parser
		// stored the raw token text in a.Name.Name (see
		// parse_expr.go INT/REAL keyed-arg branch). Parse
		// as a signed i64 and pass via inttoptr — the
		// lookup site at expr.go (TkCollection non-String
		// arm) does the same conversion, so stored and
		// looked-up keys compare equal under
		// `brava_rt_coll_get`'s ptrtoint i64 equality
		// check.
		if n, ok := parseInt64Literal(key); ok {
			keyReg := l.b.FreshReg()
			l.b.Emit("%s = inttoptr i64 %d to ptr", keyReg, n)
			l.emitRTCall("void @brava_rt_coll_put(ptr %s, ptr %s, i64 %s)",
				obj, keyReg, slotEncode(l.b, v))
			return
		}
		// Could not parse — fall through to the String
		// wrap below so the IR stays valid; the key
		// content will not match a later integer lookup
		// but the program at least compiles.
	}
	wrapped := l.staticString(key).reg
	l.emitRTCall("void @brava_rt_coll_put(ptr %s, ptr %s, i64 %s)", obj, wrapped, slotEncode(l.b, v))
}
