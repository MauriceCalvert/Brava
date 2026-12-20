package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// sourceVariantName extracts the source-level variant name from an
// argument expression for finding-#60 call-site upcast. Handles the
// common shapes: a primitive constructor call `Cash(0.0)` whose
// callee resolves to a SymType, and a bare IdentExpr binding whose
// resolved symbol declares a named scalar type. Returns "" when no
// source-level name can be extracted.
func sourceVariantName(cr *check.CheckResult, e parse.Expr) string {
	switch x := e.(type) {
	case *parse.CallExpr:
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			if sym, ok := cr.Refs[id]; ok && sym != nil &&
				sym.Kind == check.SymType {
				return sym.Name
			}
		}
	case *parse.IdentExpr:
		if sym, ok := cr.Refs[x]; ok && sym != nil &&
			sym.Kind == check.SymVariable && sym.Type != nil &&
			sym.Type.Kind != check.TkUnion && sym.Type.Kind != check.TkBad {
			return check.DisplayName(cr, sym.Type)
		}
	}
	return ""
}

// maybeWrapInVariant performs the call-site union upcast described
// in finding #60: when a callee parameter expects a union (e.g.
// `Quantity = Cash | Distance`) but the argument expression resolves
// to a single member type (e.g. `Cash(0.0)`), allocate the variant's
// LLVM struct (`{i64 tag, payload}`), store the discriminant +
// payload, and return a `ptr`-typed value the callee can dispatch on
// via `brava_rt_variant_tag`.
//
// Returns (zero, false) when no wrap applies — already a union,
// arg type unresolved, variant layout missing, or the union's
// display name unavailable. In those cases the caller leaves the
// argument unchanged.
//
// Mirrors brief 70's case-arm narrowing (`narrowCaseArm` in
// `lower/stmt.go`): brief 70 unwraps a union ptr into its scalar
// payload on the receiving side; this wraps a scalar into a union
// ptr on the sending side.
func (l *lowerer) maybeWrapInVariant(arg value, argExpr parse.Expr,
	paramTI *check.TypeInfo) (value, bool) {
	if _, ok := l.cr.UnionInjections[argExpr]; ok {
		return value{}, false // already injected by lowerExprV
	}
	if paramTI == nil || paramTI.Kind != check.TkUnion || paramTI.IsMemberUnion() {
		return value{}, false
	}
	// Skip when the lowered arg is already the union's ptr shape —
	// the call site already passes a wrapped variant (e.g. a
	// re-pass of a parameter).
	expectedTy := ir.LLVMType(paramTI)
	if expectedTy == "" {
		expectedTy = "ptr"
	}
	if arg.ty == expectedTy {
		return value{}, false
	}
	// The checker may have upcast cr.TypeOf[argExpr] to the union
	// based on call-site context (R-05-NARROW family), so use the
	// argument expression's source-level type symbol rather than its
	// TypeOf. For a constructor call like `Cash(0.0)`, that's the
	// IdentExpr at x.Func resolving to a SymType. For a bare
	// identifier of a typed variable, it's the variable's declared
	// type. Fall back to TypeOf only when the source-level extract
	// yields nothing.
	argName := sourceVariantName(l.cr, argExpr)
	if argName == "" {
		argTI, ok := l.cr.TypeOf[argExpr]
		if !ok || argTI == nil || argTI.Kind == check.TkBad ||
			argTI.Kind == check.TkUnion {
			return value{}, false
		}
		argName = check.DisplayName(l.cr, argTI)
	}
	unionName := check.DisplayName(l.cr, paramTI)
	if unionName == "" || argName == "" {
		return value{}, false
	}
	vl, ok := l.variantLayouts[unionName+"."+argName]
	if !ok {
		vl, ok = l.variantLayouts[argName]
		if !ok || vl.unionName != unionName {
			return value{}, false
		}
	}
	obj := l.allocVariant(vl)
	tagPtr := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 0",
		tagPtr, vl.typeName, obj)
	l.b.Emit("store %s %d, ptr %s", vl.tagType(), vl.tag, tagPtr)
	// Payload slot lives at GEP index 1 (preregisterUnion emits at
	// most one synthetic `_payload` slot for alias variants like
	// `Cash` in `type Quantity is Cash | Distance`). For variants
	// with named fields the same slot index applies to the first
	// field; multi-field variants would need explicit positional
	// binding, which is outside finding #60's scope.
	if len(vl.fieldTypes) >= 1 {
		fp := l.variantGEP(vl, obj, 0)
		payloadTy := vl.fieldTypes[0]
		payload := coerce(l.b, arg, payloadTy)
		l.storePayload(vl, fp, 0, payload)
	}
	return value{reg: obj, ty: "ptr"}, true
}

// lowerVariantConstructor lowers `Variant(field = value, ...)` into a
// tagged allocation of the variant's LLVM struct. The discriminant
// (`vl.tag`) is written at offset 0; payload fields are stored at GEP
// indices 1..N. Brief 49 / finding #40 — replaces the silently-dropped
// constructor path that hit when union members resolved as SymConstants
// and never matched the SymType arm in lowerCall.
//
// Named args bind by field name, positional args by source order
// (mirroring lowerConstructor's group fast path). Unknown field names
// emit a diagnostic; the resolver should already have flagged them.
func (l *lowerer) lowerVariantConstructor(x *parse.CallExpr, name string) value {
	return l.lowerVariantConstructorOf(x, name, l.cr.TypeOf[x])
}

// lowerVariantConstructorOf is lowerVariantConstructor for a variant of
// the union ut. The union owns its layouts: a variant name may be shared
// by unions of two packages (finding #535); the string-keyed layouts are
// the fallback.
func (l *lowerer) lowerVariantConstructorOf(x *parse.CallExpr, name string, ut *check.TypeInfo) value {
	bare := name
	if i := strings.LastIndexByte(bare, '.'); i >= 0 {
		bare = bare[i+1:]
	}
	vl, ok := l.unionVariantLayout(ut, bare)
	if !ok && (bare == "Ok" || bare == "Err") {
		// Core's Result: its instance's layout (inst_layout.go)
		tag := 0
		if bare == "Err" {
			tag = 1
		}
		vl, ok = l.resultVariant(ut, tag)
	}
	if !ok {
		vl, ok = l.variantLayouts[name]
	}
	if !ok {
		// Should be unreachable — caller verified the layout exists.
		l.errorf("lowerVariantConstructor: no layout for variant %q", name)
		return vZero
	}
	obj := l.allocVariant(vl)
	// Tag slot at GEP index 0.
	tagPtr := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 0",
		tagPtr, vl.typeName, obj)
	l.b.Emit("store %s %d, ptr %s", vl.tagType(), vl.tag, tagPtr)
	// Payload fields.
	for i, a := range x.Args {
		fieldName := a.Name.Name
		if fieldName == "" && i < len(vl.fieldNames) {
			fieldName = vl.fieldNames[i]
		}
		idx, found := vl.fieldPos(fieldName)
		if !found {
			l.errorf("lowerVariantConstructor: variant %q has no field %q",
				name, fieldName)
			continue
		}
		v := l.lowerExprV(a.Value)
		fp := l.variantGEP(vl, obj, idx)
		fieldTy := vl.fieldTypes[idx]
		arg := coerce(l.b, v, fieldTy)
		l.storePayload(vl, fp, idx, arg)
	}
	return value{reg: obj, ty: "ptr"}
}

// lowerNullaryVariantRef lowers a bare reference to a nullary union
// variant (e.g. `Quit` or `Cmd.Quit` not in a call position) into a
// tag-only allocation. Brief 49 / finding #40 — replaces the
// SymConstant TkUnion path in lowerIdent that returned an i64 ordinal
// (broken once dispatch reads the tag from a ptr) and the
// `field_get(ptr null, "Quit")` fallback in lowerMember.
func (l *lowerer) lowerNullaryVariantRef(name string) value {
	vl, ok := l.variantLayouts[name]
	if !ok {
		l.errorf("lowerNullaryVariantRef: no layout for variant %q", name)
		return vZero
	}
	obj := l.allocVariant(vl)
	tagPtr := l.b.FreshReg()
	l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 0",
		tagPtr, vl.typeName, obj)
	l.b.Emit("store %s %d, ptr %s", vl.tagType(), vl.tag, tagPtr)
	return value{reg: obj, ty: "ptr"}
}

// injectAlong tags v once per step of the checker's injection path into
// a union of existing types (R-05-INJECT-1): innermost member first, so a
// `Circle` entering a `Drawable` through `Shape` becomes a Shape value
// tagged Circle, then a Drawable value tagged Shape (R-05-COMPOSE-3).
func (l *lowerer) injectAlong(e parse.Expr, v value, path []check.InjectStep) value {
	if l.injected == nil {
		l.injected = map[parse.Expr]bool{}
	}
	l.injected[e] = true // the new union value carries its one reference
	for i := len(path) - 1; i >= 0; i-- {
		st := path[i]
		vl, ok := l.variantLayouts[st.UnionName+"."+st.MemberName]
		if !ok {
			// A union reached across a package boundary is keyed by its
			// unqualified name; fall back to the declared member name.
			for _, cand := range l.variantLayouts {
				if cand.member && cand.unionName == st.UnionName && cand.tag == int64(st.Tag) {
					vl, ok = cand, true
					break
				}
			}
		}
		if !ok {
			panic(fmt.Sprintf("lower: no layout for union member %s.%s", st.UnionName, st.MemberName))
		}
		obj := l.allocVariant(vl)
		tagPtr := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" %%%s, ptr %s, i32 0, i32 0",
			tagPtr, vl.typeName, obj)
		l.b.Emit("store %s %d, ptr %s", vl.tagType(), vl.tag, tagPtr)
		fp := l.variantGEP(vl, obj, 0)
		payloadTy := vl.fieldTypes[0]
		payload := coerce(l.b, v, payloadTy)
		l.storePayload(vl, fp, 0, payload)
		v = value{reg: obj, ty: "ptr"}
	}
	return v
}

// allocVariant allocates a value of the variant vl from the Store. A
// counted union's holder count (finding #853) is the uniform header's
// count word (D-RC-1), one when the Store returns the storage; the holder
// walk (heldWalkFnF) adds and drops references through the Store's
// primitives and the last drop frees the block.
func (l *lowerer) allocVariant(vl variantLayout) string {
	if vl.generic {
		panic(fmt.Sprintf("lower: a %s built with the generic declaration's layout, not its instance's (value-representation step 5)", vl.typeName))
	}
	sizeReg := l.emitSizeof(vl.typeName)
	obj := l.b.FreshReg()
	l.emitAcquireAligned(obj, l.variantDescriptor(vl), sizeReg, vl.align)
	return obj
}

// staticNullaryVariant supplies a group field default without acquiring
// storage while the surrounding group is still under construction.
func (l *lowerer) staticNullaryVariant(ti *check.TypeInfo, name string) (value, bool) {
	if l.ordinalUnion(ti) {
		for ordinal, variant := range ti.Cases {
			if variant.Name == name {
				return value{reg: fmt.Sprintf("inttoptr (i64 %d to ptr)", ordinal), ty: "ptr"}, true
			}
		}
		return value{}, false
	}
	layout, found := l.unionVariantLayout(ti, name)
	if !found || len(layout.fieldNames) != 0 || !layout.counted || layout.member {
		return value{}, false
	}
	global := fmt.Sprintf("@.variant.default.%d", len(l.b.Mod.Globals))
	l.b.Mod.AddGlobal(fmt.Sprintf("%s = private constant { i64, i64, %%%s } { i64 ptrtoint (ptr %s to i64), i64 %d, %%%s { %s %d } }, align 8",
		global, layout.typeName, l.variantDescriptor(layout), storeImmortal, layout.typeName, layout.tagType(), layout.tag))
	return value{reg: "getelementptr " + pInbStatic + " (i8, ptr " + global + ", i64 16)", ty: "ptr"}, true
}
