package lower

// This file lowers member-access expressions: dotted field access
// (`obj.field`) and the null-guarded safe-navigation operator
// (`obj?.field`). Both share a fast-path through the resolved group
// layout when available and a runtime-dictionary fallback for
// unknown / generic shapes.

import (
	"fmt"
	"strconv"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
)

// lowerMember emits IR for `obj.field`.
//
// Fast path (known layout): emits getelementptr inbounds + load with the
// correct field type — no inttoptr/ptrtoint, no dictionary lookup.
//
// Fallback (unknown/generic type): emits brava_rt_field_get (returns i64)
// and coerces the result to the checker's resolved type, preserving the
// A3 fix for ptr-typed fields.
func (l *lowerer) lowerMember(x *parse.MemberExpr) value {
	// Brief 49 / finding #40 — qualified nullary variant reference.
	// `Cmd.Quit` (MemberExpr with Object=SymType-IdentExpr, Member
	// name in the union's variantLayouts) lowers to a tag-only
	// allocation. Without this arm, the fallback path emits
	// `field_get(ptr null, "Quit")` because `Cmd` lowers to vZero
	// (ptr null) and the runtime then segfaults dereferencing the
	// null receiver.
	if objId, ok := x.Object.(*parse.IdentExpr); ok {
		if sym, ok := l.cr.Refs[objId]; ok && sym != nil &&
			sym.Kind == check.SymType {
			// `CodePoint.Tab` (R-02-CODE-2) is the scalar even when a
			// user union also declares a variant `Tab` (R-05-BARE-1):
			// the bare-name variantLayouts fallback below must not
			// capture it.
			if sym.Members != nil {
				if ms := sym.Members.Symbols[x.Member.Name]; len(ms) > 0 && check.IsCodePointMember(ms[0]) {
					code, _ := check.CodePointMemberCode(x.Member.Name)
					return value{reg: strconv.FormatInt(code, 10), ty: "i64"}
				}
			}
			qkey := objId.Name.Name + "." + x.Member.Name
			if _, ok := l.variantLayouts[qkey]; ok {
				return l.lowerNullaryVariantRef(qkey)
			}
			if _, ok := l.variantLayouts[x.Member.Name]; ok {
				return l.lowerNullaryVariantRef(x.Member.Name)
			}
			// Finding #417: a qualified enumeration literal `Day.Monday`
			// (always legal, §2.5) is its 0-based ordinal as i8 — the
			// same value the bare `Monday` path in lowerIdent produces.
			// Without this arm it fell to field_get(ptr null, "Monday").
			if sym.Type != nil && sym.Type.Kind == check.TkEnum {
				for i, n := range sym.Type.EnumNames {
					if n == x.Member.Name {
						return value{reg: strconv.Itoa(i), ty: ir.LLVMType(sym.Type)}
					}
				}
			}
		}
		// Finding #47 M8d — Query DSL alias-form binding. When the
		// object is an unresolved bare identifier (the resolver runs
		// in dslPermissive mode inside a combinator argument, so
		// alias names like `s` in `xs s .where(s.score >= ...)` stay
		// un-Ref'd; the parser drops the alias declaration token at
		// parse/parse_expr.go:108 skipQueryAlias), treat the alias
		// as the current DSL element and resolve the member against
		// the element's group / class layout.
		if v, _, ok := l.dslMapEntryField(x); ok {
			return v
		}
		if _, hasRef := l.cr.Refs[objId]; !hasRef {
			if ctx, ok := l.currentDSL(); ok && ctx.elemTypeName != "" {
				if gl, ok := l.dslElemLayout(ctx); ok {
					if idx, found := gl.fieldIndex(x.Member.Name); found {
						objReg := coerce(l.b, ctx.elemValue, "ptr")
						fp := l.fieldGEP(gl, objReg, idx)
						fieldTy := gl.fieldTypes[idx]
						r := l.loadField(gl, fp, idx, nil)
						return value{reg: l.inlineFieldRead(gl, idx, r, nil), ty: fieldTy}
					}
				}
			}
		}
	}
	// StringOps' line endings (R-03-CONTROL-2), StringOps.CRLF and
	// StringOps.NEWLINE: static Strings, like every literal.
	if objId, ok := x.Object.(*parse.IdentExpr); ok {
		if sym, ok := l.cr.Refs[objId]; ok && sym != nil &&
			sym.Kind == check.SymPackage && objId.Name.Name == "StringOps" {
			if text, ok := stringOpsText[x.Member.Name]; ok {
				return l.staticString(text)
			}
		}
	}
	// `CodePoint.LineFeed` (R-02-CODE-2): a named member of CodePoint is
	// its scalar. It used to fall through to the run-time field_get on a
	// null object and crash.
	if objId, ok := x.Object.(*parse.IdentExpr); ok {
		if sym, ok := l.cr.Refs[objId]; ok && sym != nil && sym.Kind == check.SymType && sym.Members != nil {
			if ms := sym.Members.Symbols[x.Member.Name]; len(ms) > 0 && check.IsCodePointMember(ms[0]) {
				code, _ := check.CodePointMemberCode(x.Member.Name)
				return value{reg: strconv.FormatInt(code, 10), ty: "i64"}
			}
		}
	}
	// Finding #463: a package-qualified enumeration literal
	// (`Math.HalfEven`) is its 0-based ordinal as i8, as the bare and
	// type-qualified forms are. Without this arm the package object
	// reached lowerIdent and failed (`unresolved name "Math"`).
	// The fully qualified `Math.Rounding.HalfUp` (package, type, literal)
	// takes the same path.
	pkgObj, _ := x.Object.(*parse.IdentExpr)
	typeName := ""
	if inner, ok := x.Object.(*parse.MemberExpr); ok {
		pkgObj, _ = inner.Object.(*parse.IdentExpr)
		typeName = inner.Member.Name
	}
	if objId := pkgObj; objId != nil {
		if sym, ok := l.cr.Refs[objId]; ok && sym != nil && sym.Kind == check.SymPackage {
			ti := l.cr.TypeOf[x]
			if typeName != "" && sym.Members != nil {
				ti = nil
				if ts := sym.Members.Symbols[typeName]; len(ts) > 0 && ts[0] != nil && ts[0].Kind == check.SymType {
					ti = ts[0].Type
				}
			}
			if ti != nil && ti.Kind == check.TkEnum {
				for i, n := range ti.EnumNames {
					if n == x.Member.Name {
						return value{reg: strconv.Itoa(i), ty: ir.LLVMType(ti)}
					}
				}
			}
		}
	}
	// Finding #123 M1 — Platform compile-time constants. Every member
	// of the Platform package is a build-target fact folded to a literal
	// from the resolved target triple (§17.27). The stdlib declares each
	// member without an initialiser, so the finding #99 cross-package
	// const folder below cannot fold them (cd.Init is nil) and the
	// runtime field_get(null, ...) fallback would zero / segfault.
	if objId, ok := x.Object.(*parse.IdentExpr); ok {
		if sym, ok := l.cr.Refs[objId]; ok && sym != nil &&
			sym.Kind == check.SymPackage && objId.Name.Name == "Platform" {
			if v, ok := l.lowerPlatformMember(x.Member.Name); ok {
				return v
			}
		}
	}
	// Finding #99 — generic cross-package public constant access. When
	// the object is a loaded package and the member resolves to a
	// SymConstant in that package's Members scope, evaluate the
	// constant's init expression at compile time and emit the folded
	// value as a literal. Without this arm the lookup falls through to
	// the runtime field_get(null, ...) path, which segfaults because a
	// SymPackage is not an instance. The local-package equivalent at
	// lowerIdent (expr_atom.go) re-lowers the init expression via
	// l.cr.Refs, but cr.Refs is not populated for parse nodes inside a
	// loaded stdlib package — hence the structural folder below, which
	// resolves dependent identifiers against the package's Members
	// scope directly.
	if objId, ok := x.Object.(*parse.IdentExpr); ok {
		if sym, ok := l.cr.Refs[objId]; ok && sym != nil &&
			(sym.Kind == check.SymPackage || sym.Kind == check.SymGateway) && sym.Members != nil {
			// A gateway's constants (§16.2) are read the same way
			// (`ArincBus.INVALID_BUS`); one declared in this unit is
			// resolved here, so its initialiser lowers in place.
			if syms := sym.Members.Symbols[x.Member.Name]; len(syms) > 0 && syms[0] != nil && syms[0].Kind == check.SymConstant {
				if cd, ok := syms[0].Decl.(*parse.ConstDecl); ok && cd.Init != nil && l.cr.Symbols[cd] != nil {
					v := l.lowerExprV(cd.Init)
					if ti := syms[0].Type; ti != nil {
						if want := ir.LLVMType(ti); want != v.ty && want != "void" {
							v = value{reg: coerce(l.b, v, want), ty: want}
						}
					}
					return v
				}
			}
			if v, ok := l.lowerCrossPackageConst(sym.Members, x.Member.Name); ok {
				return v
			}
		}
	}
	// Finding #195 — narrowed union-variant payload field. Inside a
	// `case` when-arm the subject is narrowed to a variant; reading a
	// payload field `subject.f` must GEP into the variant struct (field
	// i at struct index i+1, after the tag) and load. Without this the
	// field_get dictionary path treats the payload as a hashtable and
	// aborts IndexOutOfRange (single-field variants additionally had
	// the subject rebound to the bare payload, so `subject.f` did
	// field_get on the payload value itself).
	if key := narrowPathKey(x.Object); key != "" {
		if nv, ok := l.narrowedVariants[key]; ok {
			for i, fn := range nv.vl.fieldNames {
				if fn == x.Member.Name {
					fp := l.variantGEP(nv.vl, nv.ptr, i)
					fieldTy := nv.vl.fieldTypes[i]
					r := l.loadPayload(nv.vl, fp, i, nil)
					if nv.vl.inlineCap(i) != 0 {
						// An inline payload field (finding #852).
						return value{reg: l.variantInlineRead(nv.vl, i, r, x), ty: fieldTy}
					}
					// A uniform-slot variant payload (notably Result's
					// single i64 slot, #229) is stored coerced to the slot
					// type; coerce the load back to the field's resolved
					// type so a ptr-shaped payload (String, reference) is
					// recovered and a scalar stays scalar. Mirrors the
					// group fast-path's ptr-slot coercion below.
					if ti, ok := l.cr.TypeOf[x]; ok && ti != nil &&
						ti.Kind != check.TkBad && ti.Kind != check.TkTypeParam {
						want := ir.LLVMType(ti)
						if want != "" && want != fieldTy {
							r2 := coerce(l.b, value{reg: r, ty: fieldTy}, want)
							return value{reg: r2, ty: want}
						}
					}
					return value{reg: r, ty: fieldTy}
				}
			}
		}
	}
	obj := l.lowerExprV(x.Object)
	objReg := coerce(l.b, obj, "ptr")
	// Fast path. A field read through an `@G` is legal only after its
	// `?` guard (R-08-CHECK-2), where the reference is the G pointer:
	// `o.customer.id` with `customer: @Customer` reads Customer's layout.
	if gl, ok := l.safeNavLayoutForObject(x.Object); ok {
		if idx, found := gl.fieldIndex(x.Member.Name); found {
			fp := l.fieldGEP(gl, objReg, idx)
			fieldTy := gl.fieldTypes[idx]
			r0 := l.loadField(gl, fp, idx, nil)
			r := l.inlineFieldRead(gl, idx, r0, x)
			// Brief 53: when the layout slot is the uniform-ptr
			// parametric receiver but the field's resolved type at
			// the use site is a concrete non-ptr shape (e.g. Score
			// (i64) for a `value: T` field on `Holder(Score)`),
			// coerce the loaded value to the resolved type so
			// downstream callers see the expected LLVM type.
			// Scope to ptr slots and resolved, concrete TypeOf
			// shapes so we don't retypify on a BadType-resolved
			// member-access node.
			if fieldTy == "ptr" {
				if ti, ok := l.cr.TypeOf[x]; ok && ti != nil &&
					ti.Kind != check.TkBad && ti.Kind != check.TkTypeParam {
					want := ir.LLVMType(ti)
					if want != "" && want != fieldTy {
						r2 := coerce(l.b, value{reg: r, ty: fieldTy}, want)
						return value{reg: r2, ty: want}
					}
				}
			}
			return value{reg: r, ty: fieldTy}
		}
	}
	// A scalar object has no fields; the checker rejects `k.image` with
	// E_TYPE (finding #858). Reaching the dictionary fallback with one
	// would hand an integer to field_get as a pointer (an access
	// violation at run time), so fail loudly here instead.
	if ot := l.cr.TypeOf[x.Object]; ot != nil {
		switch ot.Kind {
		case check.TkBoolean, check.TkIntegral, check.TkCountable, check.TkReal,
			check.TkChar, check.TkByte, check.TkRange, check.TkDecimal:
			panic(fmt.Sprintf("lowerMember: field %q read on a scalar value (finding #858)", x.Member.Name))
		}
	}
	// Fallback: runtime dictionary lookup.
	np, _ := l.stringGEP(x.Member.Name)
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "i64 @brava_rt_field_get(ptr %s, ptr %s)",
		objReg, np)
	resultTy := "i64"
	if ti, ok := l.cr.TypeOf[x]; ok && ti != nil {
		resultTy = ir.LLVMType(ti)
	}
	if resultTy != "i64" {
		cr := coerce(l.b, value{reg: r, ty: "i64"}, resultTy)
		return value{reg: cr, ty: resultTy}
	}
	return value{reg: r, ty: "i64"}
}

// lowerSafeNav emits IR for x?.member — a null-guarded field access.
// If the object is null the result is 0/null; otherwise field_get runs.
//
// Brief 61 (finding #44 gap H3): every `?.` operand is by construction
// an `@T` reference (the checker enforces this — see R-08-SAFENAV-2).
// `layoutForObject` rejects `TkRef` shapes, so without a local unwrap
// the fast path never fires and every hop dispatches into the runtime
// hashtable `field_get`. Our group / class objects don't carry that
// layout, which manifests as the chain-with-NONE panic (a fake Count
// derived from raw field bytes goes negative) and the chain-all-
// present segfault (the fake count walks far OOB through triple
// slots). The TkRef-unwrap below resolves the layout under the base
// group / class name when the receiver is `@Group` or `@Class`,
// preserving the substantive group-field GEP path through the chain.
func (l *lowerer) lowerSafeNav(x *parse.SafeNavExpr) value {
	obj := l.lowerExprV(x.Object)
	objReg := coerce(l.b, obj, "ptr")

	navL := l.b.FreshLabel("nav")
	noneL := l.b.FreshLabel("nav_none")
	doneL := l.b.FreshLabel("nav_done")

	present := l.b.FreshReg()
	l.b.Emit("%s = icmp ne ptr %s, null", present, objReg)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", present, navL, noneL)

	// Non-null path: perform the field access.
	l.b.StartBlock(navL)
	var raw string
	var rawTy string
	gl, glOk := l.safeNavLayoutForObject(x.Object)
	if glOk {
		if idx, found := gl.fieldIndex(x.Member.Name); found {
			fp := l.fieldGEP(gl, objReg, idx)
			rawTy = gl.fieldTypes[idx]
			r := l.loadField(gl, fp, idx, nil)
			raw = l.inlineFieldRead(gl, idx, r, nil)
		}
	}
	if raw == "" {
		// Fallback.
		np, _ := l.stringGEP(x.Member.Name)
		r := l.b.FreshReg()
		l.emitRTCallAssign(r, "i64 @brava_rt_field_get(ptr %s, ptr %s)", objReg, np)
		raw = r
		rawTy = "i64"
	}
	navEndL := l.b.Block.Label
	l.b.Emit("br label %%%s", doneL)

	// Null path.
	l.b.StartBlock(noneL)
	l.b.Emit("br label %%%s", doneL)

	// Merge.
	l.b.StartBlock(doneL)
	result := l.b.FreshReg()
	// The none path produces zero or null depending on rawTy.
	noneVal := "0"
	if rawTy == "ptr" {
		noneVal = "null"
	}
	l.b.Emit("%s = phi %s [%s, %%%s], [%s, %%%s]", result, rawTy, raw, navEndL, noneVal, noneL)
	// Coerce to checker's result type if needed.
	resultTy := rawTy
	if ti, ok := l.cr.TypeOf[x]; ok && ti != nil {
		resultTy = ir.LLVMType(ti)
	}
	if resultTy != rawTy {
		cr := coerce(l.b, value{reg: result, ty: rawTy}, resultTy)
		return value{reg: cr, ty: resultTy}
	}
	return value{reg: result, ty: resultTy}
}

// safeNavLayoutForObject resolves the group / class layout for a
// safe-nav receiver. It first delegates to layoutForObject for the
// bare-TkGroup / TkClass shape; on a miss, it walks the receiver's
// type to find a wrapped TkGroup / TkClass:
//
//   - Direct TkRef whose Elem is a group / class: the `@Order` case
//     where the safe-nav operates on a top-level reference.
//   - Nested SafeNavExpr receiver: `o?.customer?.name` — recurse
//     into the inner receiver, look up the inner member's Brava
//     type via the receiver's TypeInfo.Fields, unwrap any TkRef,
//     re-resolve by base name.
//
// Bare-dot member access uses it too: a `.field` read on `@T` is legal
// only under the `?` guard the checker requires (R-08-CHECK-2).
func (l *lowerer) safeNavLayoutForObject(e parse.Expr) (groupLayout, bool) {
	if gl, ok := l.layoutForObject(e); ok {
		return gl, true
	}
	if ti := l.safeNavReceiverType(e); ti != nil {
		if gl, ok := l.layoutForTypeInfo(ti); ok {
			return gl, true
		}
		if name := l.baseTypeName(ti); name != "" {
			if gl, ok := l.groupLayouts[name]; ok {
				return gl, true
			}
		}
	}
	return groupLayout{}, false
}

// safeNavReceiverType returns the underlying TkGroup / TkClass
// TypeInfo for the value produced by `e`, unwrapping a TkRef and
// recursing into a nested SafeNavExpr. Returns nil when no
// group / class can be determined.
func (l *lowerer) safeNavReceiverType(e parse.Expr) *check.TypeInfo {
	if ti, ok := l.cr.TypeOf[e]; ok && ti != nil &&
		ti.Kind == check.TkRef && ti.Elem != nil {
		elem := ti.Elem
		if elem.Kind == check.TkGroup || elem.Kind == check.TkClass {
			return elem
		}
	}
	// Nested safe-nav: the resolver does not record TypeOf for
	// SafeNavExpr, so derive the result type from the inner
	// receiver's TypeInfo.Fields entry for the inner member.
	if sn, ok := e.(*parse.SafeNavExpr); ok {
		innerTi := l.safeNavReceiverType(sn.Object)
		if innerTi == nil {
			return nil
		}
		for _, f := range innerTi.Fields {
			if f.Name == sn.Member.Name {
				ft := f.Type
				if ft != nil && ft.Kind == check.TkRef && ft.Elem != nil {
					ft = ft.Elem
				}
				if ft != nil && (ft.Kind == check.TkGroup || ft.Kind == check.TkClass) {
					return ft
				}
				return nil
			}
		}
	}
	return nil
}

// lowerCrossPackageConst folds a `Pkg.MEMBER` reference where MEMBER
// is a public constant in the loaded package's Members scope. Returns
// (value, true) when the init expression evaluates to a supported
// shape; (zero, false) otherwise so the caller can fall through to the
// runtime fallback. Finding #99 (integers); finding #272 (String /
// real / delta / enum / Boolean).
//
// cr.TypeOf / cr.Refs are not populated for parse nodes inside a loaded
// package, so each shape is folded structurally against the package's
// Members scope (mirroring evalCrossPkgConstInt) rather than via the
// node-keyed lowerExprV the local-package path uses. Dispatch is keyed
// on the constant's declared type so a delta / real init that happens to
// be an integer literal is not mis-folded to a bare i64. Without a fold
// the caller falls through to `field_get` on the SymPackage, which is not
// an instance — that path segfaults (finding #272 repro: a cross-package
// String / real / enum constant crashed at runtime), so every shape that
// can appear must fold here.
func (l *lowerer) lowerCrossPackageConst(pkgMembers *check.Scope, memberName string) (value, bool) {
	syms, ok := pkgMembers.Symbols[memberName]
	if !ok || len(syms) == 0 || syms[0] == nil {
		return value{}, false
	}
	mem := syms[0]
	if mem.Kind != check.SymConstant {
		return value{}, false
	}
	cd, ok := mem.Decl.(*parse.ConstDecl)
	if !ok || cd.Init == nil {
		return value{}, false
	}
	t := mem.Type
	switch {
	case check.IsCodePointList(check.AsList(t)):
		if s, ok := evalCrossPkgConstStr(pkgMembers, cd.Init, 0); ok {
			out := l.staticString(s).reg
			return value{reg: out, ty: "ptr"}, true
		}
	case t != nil && t.Kind == check.TkReal:
		if s, ok := evalCrossPkgConstRealText(pkgMembers, cd.Init, 0); ok {
			return realImmediate(s, check.IsSingle(t)), true
		}
	case t != nil && t.Kind == check.TkDecimal:
		if s, ok := evalCrossPkgConstRealText(pkgMembers, cd.Init, 0); ok {
			if scaled, ok := scaleRealLiteralToI128(s, t.DecScale); ok {
				return value{reg: scaled, ty: "i128"}, true
			}
		}
	case t != nil && t.Kind == check.TkEnum:
		// An enum constant's init is the variant name; its ordinal is the
		// position in the enum's declared names (lowered as i8, matching
		// the local SymConstant enum path in lowerIdent).
		if id, ok := cd.Init.(*parse.IdentExpr); ok {
			for i, n := range t.EnumNames {
				if n == id.Name.Name {
					return value{reg: strconv.Itoa(i), ty: ir.LLVMType(t)}, true
				}
			}
		}
	case t != nil && t.Kind == check.TkClass:
		// A class-valued constant (a Parse `Parser`, finding #425) is its
		// initialiser, evaluated under the declaring package's CheckResult.
		return l.lowerConstRead(cd), true
	case t != nil && t.Kind == check.TkBoolean:
		if b, ok := evalCrossPkgConstBool(pkgMembers, cd.Init); ok {
			if b {
				return vTrue, true
			}
			return vFalse, true
		}
	default:
		// Integer / integral / range subtypes and the legacy
		// unknown-type path keep the finding-#99 integer fold.
		if n, ok := evalCrossPkgConstInt(pkgMembers, cd.Init, 0); ok {
			return value{reg: strconv.FormatInt(n, 10), ty: "i64"}, true
		}
	}
	return value{}, false
}

// evalCrossPkgConstStr folds a String constant init to its literal bytes
// at compile time: a (non-format) string literal, a `&` concatenation of
// foldable strings, or a dependent String constant in the same package.
// Finding #272.
func evalCrossPkgConstStr(pkgMembers *check.Scope, e parse.Expr, depth int) (string, bool) {
	if depth > 64 {
		return "", false
	}
	switch x := e.(type) {
	case *parse.StringLiteral:
		if x.IsFmt && len(x.Parts) > 0 {
			return "", false // an f-string with interpolations is not a constant
		}
		return stripStringDelims(x.Text), true
	case *parse.ConcatExpr:
		lv, ok := evalCrossPkgConstStr(pkgMembers, x.Left, depth+1)
		if !ok {
			return "", false
		}
		rv, ok := evalCrossPkgConstStr(pkgMembers, x.Right, depth+1)
		if !ok {
			return "", false
		}
		return lv + rv, true
	case *parse.IdentExpr:
		cd, ok := crossPkgConstInit(pkgMembers, x.Name.Name)
		if !ok {
			return "", false
		}
		return evalCrossPkgConstStr(pkgMembers, cd.Init, depth+1)
	}
	return "", false
}

// evalCrossPkgConstRealText folds a real / delta constant init to its
// textual spelling (underscores stripped) at compile time: a real or
// integer literal, a unary minus, or a dependent constant in the same
// package. The caller emits it as a `double` (TkReal) or scales it to an
// i128 (TkDecimal). Finding #272.
func evalCrossPkgConstRealText(pkgMembers *check.Scope, e parse.Expr, depth int) (string, bool) {
	if depth > 64 {
		return "", false
	}
	switch x := e.(type) {
	case *parse.RealLiteral:
		return normaliseRealLiteral(x.Text), true
	case *parse.IntLiteral:
		// Finding #416(2): a bare integer spelling emitted as a
		// `double` operand is invalid IR ("integer constant must have
		// integer type") — give it a decimal point. The delta caller's
		// 10^K scaling accepts either spelling.
		return normaliseIntLiteral(x.Text) + ".0", true
	case *parse.UnaryExpr:
		if x.Op == scan.MINUS {
			v, ok := evalCrossPkgConstRealText(pkgMembers, x.X, depth+1)
			if !ok {
				return "", false
			}
			return "-" + v, true
		}
	case *parse.IdentExpr:
		cd, ok := crossPkgConstInit(pkgMembers, x.Name.Name)
		if !ok {
			return "", false
		}
		return evalCrossPkgConstRealText(pkgMembers, cd.Init, depth+1)
	}
	return "", false
}

// evalCrossPkgConstBool folds a Boolean constant init (a TRUE/FALSE
// literal or a dependent Boolean constant). Finding #272.
func evalCrossPkgConstBool(pkgMembers *check.Scope, e parse.Expr) (bool, bool) {
	switch x := e.(type) {
	case *parse.BoolLit:
		return x.Val, true
	case *parse.IdentExpr:
		switch x.Name.Name {
		case "TRUE", "true":
			return true, true
		case "FALSE", "false":
			return false, true
		}
		if cd, ok := crossPkgConstInit(pkgMembers, x.Name.Name); ok {
			return evalCrossPkgConstBool(pkgMembers, cd.Init)
		}
	}
	return false, false
}

// crossPkgConstInit resolves a dependent identifier to a sibling
// constant declaration in the same loaded package's Members scope.
func crossPkgConstInit(pkgMembers *check.Scope, name string) (*parse.ConstDecl, bool) {
	syms, ok := pkgMembers.Symbols[name]
	if !ok || len(syms) == 0 || syms[0] == nil {
		return nil, false
	}
	sub := syms[0]
	if sub.Kind != check.SymConstant {
		return nil, false
	}
	cd, ok := sub.Decl.(*parse.ConstDecl)
	if !ok || cd.Init == nil {
		return nil, false
	}
	return cd, true
}

// evalCrossPkgConstInt folds an integer constant init expression to
// an int64 at compile time. Recursion through dependent SymConstants
// in the same package is bounded by `depth` to defend against cycles
// the upstream R-12-CONST-3 / -4 recursion check missed (the cap is
// generous — real chains are shallow). Finding #99.
func evalCrossPkgConstInt(pkgMembers *check.Scope, e parse.Expr, depth int) (int64, bool) {
	return evalCrossPkgConstIntEnv(pkgMembers, e, depth, nil)
}

// evalCrossPkgConstIntEnv is the env-aware core: env carries the
// parameter bindings of an enclosing pure-function fold (finding
// #416(1)); nil outside one.
func evalCrossPkgConstIntEnv(pkgMembers *check.Scope, e parse.Expr, depth int, env map[string]int64) (int64, bool) {
	if depth > 64 {
		return 0, false
	}
	switch x := e.(type) {
	case *parse.IntLiteral:
		n, err := strconv.ParseInt(normaliseIntLiteral(x.Text), 10, 64)
		if err != nil {
			return 0, false
		}
		return n, true
	case *parse.UnaryExpr:
		v, ok := evalCrossPkgConstIntEnv(pkgMembers, x.X, depth+1, env)
		if !ok {
			return 0, false
		}
		if x.Op == scan.MINUS {
			return -v, true
		}
		return 0, false
	case *parse.BinaryExpr:
		lv, ok := evalCrossPkgConstIntEnv(pkgMembers, x.Left, depth+1, env)
		if !ok {
			return 0, false
		}
		rv, ok := evalCrossPkgConstIntEnv(pkgMembers, x.Right, depth+1, env)
		if !ok {
			return 0, false
		}
		switch x.Op {
		case scan.PLUS:
			return lv + rv, true
		case scan.MINUS:
			return lv - rv, true
		case scan.STAR:
			return lv * rv, true
		}
		return 0, false
	case *parse.AttrExpr:
		// `T'first` / `T'last` of a range type of the package
		// (`INVALID_BUS: BusHandle = BusHandle'last`, finding #700).
		if id, ok := x.X.(*parse.IdentExpr); ok && (x.Attr.Name == "first" || x.Attr.Name == "last") {
			if syms := pkgMembers.Symbols[id.Name.Name]; len(syms) > 0 && syms[0] != nil &&
				syms[0].Kind == check.SymType && syms[0].Type != nil && syms[0].Type.Kind == check.TkRange {
				if x.Attr.Name == "first" {
					return syms[0].Type.Low, true
				}
				return syms[0].Type.High, true
			}
		}
		return 0, false
	case *parse.CallExpr:
		// Finding #416(1): R-12-CONST-1's headline shape — a constant
		// initialised by a call to a sibling pure function. Fold the
		// single-return body with the folded arguments bound; anything
		// fancier falls through to the fold-failure path as before.
		return evalCrossPkgConstCall(pkgMembers, x, depth, env)
	case *parse.IdentExpr:
		if env != nil {
			if v, ok := env[x.Name.Name]; ok {
				return v, true
			}
		}
		syms, ok := pkgMembers.Symbols[x.Name.Name]
		if !ok || len(syms) == 0 || syms[0] == nil {
			return 0, false
		}
		sub := syms[0]
		if sub.Kind != check.SymConstant {
			return 0, false
		}
		cd, ok := sub.Decl.(*parse.ConstDecl)
		if !ok || cd.Init == nil {
			return 0, false
		}
		return evalCrossPkgConstIntEnv(pkgMembers, cd.Init, depth+1, env)
	}
	return 0, false
}

// evalCrossPkgConstCall folds `f(args...)` where f is a sibling
// public function whose body is a single `return <foldable int expr>`
// — the R-12-CONST-1 pure-initialiser shape (finding #416(1)).
// Defaults and multi-statement bodies decline; the fold-failure path
// then reports as before.
func evalCrossPkgConstCall(pkgMembers *check.Scope, call *parse.CallExpr, depth int, env map[string]int64) (int64, bool) {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return 0, false
	}
	syms, ok := pkgMembers.Symbols[id.Name.Name]
	if !ok || len(syms) == 0 || syms[0] == nil {
		return 0, false
	}
	fd, ok := syms[0].Decl.(*parse.FunctionDecl)
	if !ok || fd == nil || fd.Body == nil || len(fd.Body.Stmts) != 1 {
		return 0, false
	}
	ret, ok := fd.Body.Stmts[0].(*parse.ReturnStmt)
	if !ok || len(ret.Values) != 1 {
		return 0, false
	}
	if len(call.Args) != len(fd.Params) {
		return 0, false
	}
	frame := make(map[string]int64, len(call.Args))
	for i, a := range call.Args {
		v, ok := evalCrossPkgConstIntEnv(pkgMembers, a.Value, depth+1, env)
		if !ok {
			return 0, false
		}
		name := fd.Params[i].Name.Name
		if a.Name.Name != "" {
			name = a.Name.Name
		}
		frame[name] = v
	}
	return evalCrossPkgConstIntEnv(pkgMembers, ret.Values[0], depth+1, frame)
}
