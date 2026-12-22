package lower

import (
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// fieldIndex returns the zero-based index of the named field, or
// (0, false) when the name is not present.
func (gl groupLayout) fieldIndex(name string) (int, bool) {
	for i, n := range gl.fieldNames {
		if n == name {
			return i, true
		}
	}
	return 0, false
}

// fieldPos returns the declaration position of the named payload field
// (its index in fieldNames, fieldTypes; vl.slot gives its struct
// index), or (0, false) if absent.
func (vl variantLayout) fieldPos(name string) (int, bool) {
	for i, n := range vl.fieldNames {
		if n == name {
			return i, true
		}
	}
	return 0, false
}

// emitSizeof emits the standard GEP-from-null sizeof idiom for a named
// LLVM struct type. LLVM's constant folding resolves this to a literal
// integer at opt time; no dynamic computation occurs.
func (l *lowerer) emitSizeof(typeName string) string {
	sizePtr := l.b.FreshReg()
	l.b.Emit("%s = getelementptr %%%s, ptr null, i32 1", sizePtr, typeName)
	sizeReg := l.b.FreshReg()
	l.b.Emit("%s = ptrtoint ptr %s to i64", sizeReg, sizePtr)
	return sizeReg
}

// layoutForTypeInfo resolves a group/class TypeInfo to its registered
// struct layout. Returns (groupLayout{}, false) when ti is nil, is not a
// group/class, or has no registered layout. Shared by layoutForObject's
// arms and by the for-loop element-binding path (finding #240).
func (l *lowerer) layoutForTypeInfo(ti *check.TypeInfo) (groupLayout, bool) {
	gl, ok := l.layoutForTypeInfoBase(ti)
	if ok && gl.generic {
		// an instance of a generic group or class: its own cell
		// (value-representation step 5, inst_layout.go)
		if il, found := l.instanceLayout(gl, ti); found {
			return il, true
		}
	}
	return gl, ok
}

// layoutForTypeInfoBase is layoutForTypeInfo before an instance of a
// generic group or class is given its own layout: the declaration's.
func (l *lowerer) layoutForTypeInfoBase(ti *check.TypeInfo) (groupLayout, bool) {
	if ti == nil || (ti.Kind != check.TkGroup && ti.Kind != check.TkClass) {
		return groupLayout{}, false
	}
	if gl, ok := l.layoutByType[ti]; ok {
		return gl, true
	}
	if name := l.baseTypeName(ti); name != "" {
		if gl, ok := l.groupLayouts[name]; ok {
			return gl, true
		}
	}
	// An instance's overwritten type parameter has no declaration of
	// its own: it names its type argument (finding #849).
	if name, ok := l.instTypeNames[ti]; ok {
		if gl, ok := l.groupLayouts[name]; ok {
			return gl, true
		}
	}
	// A generic call's snapshot of its type argument (instantiateCall's
	// copy, instCopyNames): the layout of the type it copies.
	if name, ok := l.instCopyNames[ti]; ok {
		if gl, ok := l.groupLayouts[name]; ok {
			return gl, true
		}
	}
	// A copy of an instance (a BoundedPriorityQueue is its PriorityQueue
	// instance with a capacity, finding #554) whose name resolves to an
	// alias (`type Queue is BoundedPriorityQueue(Score, 3)`): its generic
	// base's layout.
	if ti.InstanceOf != nil && ti.InstanceOf != ti {
		if name := l.baseTypeName(ti.InstanceOf); name != "" {
			if gl, ok := l.groupLayouts[name]; ok {
				return gl, true
			}
		}
	}
	return groupLayout{}, false
}

// layoutForObject returns the groupLayout for the type of an expression,
// when that type resolves to a known group or class. Brief 53: also
// resolves layouts for instantiated parametric types (e.g.
// `Holder(Score)`), which share the parametric base's layout under
// the uniform-ptr parametric-slot model.
// Returns (groupLayout{}, false) on any miss.
//
// Brief 59 / finding #42 gap D: when the direct cr.TypeOf lookup
// misses on an IdentExpr (the checker does not type-tag
// NameBindStmt-defined SymVariables — sym.Type stays nil because
// the checker's NameBindStmt arm at check/check.go:131 just walks
// the LHS/RHS without binding RHS type to LHS symbol, and the
// CallExpr typer at check/check.go:289-300 returns BadType for
// constructor calls), fall back to inspecting the NameBindStmt RHS:
// if the RHS is a CallExpr whose Func IdentExpr resolves to a
// SymType registered in groupLayouts, return that layout directly.
// This produces a usable layout for `today.year` where `today` was
// introduced by `today = Date(...)` without a type annotation.
func (l *lowerer) layoutForObject(e parse.Expr) (groupLayout, bool) {
	if ti, ok := l.cr.TypeOf[e]; ok && ti != nil && ti.Kind != check.TkBad {
		if gl, ok := l.layoutForTypeInfo(ti); ok {
			return gl, true
		}
	}
	// Finding #240 — a `for elem in seq` loop variable used as a field-
	// access receiver (`p.field`). The element is bound as a narrowed ptr
	// at the loop head but the synthesized loop variable never enters
	// cr.TypeOf, so the direct lookup above misses; its layout was
	// recorded in loopVarLayouts at the binding site.
	if id, ok := e.(*parse.IdentExpr); ok {
		if gl, ok := l.loopVarLayouts[id.Name.Name]; ok {
			return gl, true
		}
	}
	// Finding #240 — an inline subscript receiver (`ps[i].field`). The
	// IndexExpr result is narrowed to the element ptr by the IndexExpr
	// lowering, but the node itself is not typed in cr.TypeOf; recover the
	// group layout from the indexed sequence's element type.
	if ix, ok := e.(*parse.IndexExpr); ok {
		if ti := l.exprTypeInfo(ix.Array); ti != nil {
			elemTy := ti.Elem
			if ti.Kind == check.TkCollection {
				// `m[k]` is the Map's value (finding #706).
				elemTy = mapValueType(ti)
			} else if elemTy == nil && len(ti.Params) >= 1 {
				elemTy = ti.Params[0]
			}
			if gl, ok := l.layoutForTypeInfo(elemTy); ok {
				return gl, true
			}
		}
	}
	// Finding #195 — chained access through a narrowed-variant aggregate
	// payload field: `subject.f.g` inside a when-arm, where `subject` is
	// narrowed to a variant and `f` is a group/class payload field. The
	// checker types `subject` as the whole union (no per-arm narrowing in
	// the type pass), so cr.TypeOf[subject.f] is BadType and the TkGroup
	// branch above misses; the field then dispatches into the runtime
	// hashtable field_get on a plain struct and segfaults. Resolve the
	// group/class layout from the variant layout's stored field TypeInfo
	// (the LLVM type is a bare `ptr`, so only the TypeInfo carries the
	// group name). lowerExprV(subject.f) already yields the payload ptr
	// via the narrowedVariants arm, so the fast path then GEPs correctly.
	if mem, ok := e.(*parse.MemberExpr); ok {
		if key := narrowPathKey(mem.Object); key != "" {
			if nv, ok := l.narrowedVariants[key]; ok {
				for i, fn := range nv.vl.fieldNames {
					if fn != mem.Member.Name {
						continue
					}
					if i >= len(nv.vl.fieldTypeInfos) {
						break
					}
					fti := nv.vl.fieldTypeInfos[i]
					if fti != nil &&
						(fti.Kind == check.TkGroup || fti.Kind == check.TkClass) {
						if name := l.baseTypeName(fti); name != "" {
							if gl, ok := l.groupLayouts[name]; ok {
								return gl, true
							}
						}
					}
					break
				}
			}
		}
	}
	// Fallback: NameBindStmt-bound identifier whose RHS is a
	// constructor call. The checker does not propagate a usable
	// TypeInfo for either the LHS symbol or the constructor call
	// itself; rely on the parse-level shape (constructor name ==
	// type name) and consult groupLayouts directly.
	if id, ok := e.(*parse.IdentExpr); ok {
		if sym, ok := l.cr.Refs[id]; ok && sym != nil &&
			sym.Kind == check.SymVariable {
			if nb, ok := sym.Decl.(*parse.NameBindStmt); ok && nb.RHS != nil {
				if call, ok := nb.RHS.(*parse.CallExpr); ok {
					if fnId, ok := call.Func.(*parse.IdentExpr); ok {
						if fnSym, ok := l.cr.Refs[fnId]; ok && fnSym != nil &&
							fnSym.Kind == check.SymType {
							if gl, ok := l.groupLayouts[fnSym.Name]; ok {
								return gl, true
							}
						}
					}
				}
			}
		}
	}
	// Finding #405: chained access through a group's REFERENCE field
	// (`n.next.v` for `next: @Node` — the canonical §8 linked-structure
	// pattern). The member node carries no usable TypeOf; recover the
	// field's declared type via exprTypeInfo, deref a TkRef to its
	// element, and look the layout up. Without this the chain fell to
	// the reflective field_get fallback and crashed (plain structs
	// carry no runtime field table).
	if me, ok := e.(*parse.MemberExpr); ok {
		if obj := l.exprTypeInfo(me.Object); obj != nil &&
			(obj.Kind == check.TkGroup || obj.Kind == check.TkClass) {
			// Resolve through the PARSE-LEVEL field declaration — the
			// TypeInfo route loses the referent of a recursive
			// `next: @Node` field (cycle-broken), but the GroupDecl's
			// `@Node` TypeExpr always names it (finding #405 — the
			// canonical §8 linked-structure chain `n.next.v`).
			if sym := l.cr.SymbolForType(obj); sym != nil {
				if gd, ok := sym.Decl.(*parse.GroupDecl); ok && gd != nil {
					for _, fd := range gd.Fields {
						if fd.Name.Name != me.Member.Name {
							continue
						}
						t := fd.Typ
						if rt, ok := t.(*parse.RefType); ok {
							t = rt.Elem
						}
						if nt, ok := t.(*parse.NamedType); ok && len(nt.Name) > 0 {
							if gl, ok := l.groupLayouts[nt.Name[len(nt.Name)-1].Name]; ok {
								return gl, true
							}
						}
						break
					}
				}
			}
			// A group of another package has no symbol in this unit's
			// CheckResult: read the field's type from the TypeInfo
			// (finding #706, `entities[j].position.x`).
			for _, f := range obj.Fields {
				if f.Name != me.Member.Name || f.Type == nil {
					continue
				}
				ft := f.Type
				if ft.Kind == check.TkRef && ft.Elem != nil {
					ft = ft.Elem
				}
				if gl, ok := l.layoutForTypeInfo(ft); ok {
					return gl, true
				}
				break
			}
		}
	} else if ti := l.exprTypeInfo(e); ti != nil {
		if ti.Kind == check.TkRef && ti.Elem != nil {
			ti = ti.Elem
		}
		if ti.Kind == check.TkGroup || ti.Kind == check.TkClass {
			if gl, ok := l.layoutForTypeInfo(ti); ok {
				return gl, true
			}
		}
	}
	return groupLayout{}, false
}

// externDeclaredName is the name of the symbol that declares ti in a package
// this unit consumes, or in the package a generic instance being emitted
// came from (l.cr is then that package's and the consuming unit names the
// type argument); "" when none does.
func (l *lowerer) externDeclaredName(ti *check.TypeInfo) string {
	for _, ext := range l.externs {
		if ext.CR == nil {
			continue
		}
		if sym := ext.CR.DeclaringSymbolForType(ti); sym != nil && sym.Name != "" {
			return sym.Name
		}
	}
	if l.homeCR != nil && l.homeCR != l.cr {
		if sym := l.homeCR.DeclaringSymbolForType(ti); sym != nil && sym.Name != "" {
			return sym.Name
		}
	}
	return ""
}

// baseTypeName returns the user-visible base name for ti. It first
// consults the direct Symbol→Type binding; on a miss (because ti is
// an instantiated parametric clone whose Symbol is bound to the base
// only), it walks cr.Instances to find a base whose instantiation
// map contains ti. The base's Symbol name is returned. Falls back to
// check.DisplayName when neither path resolves. Brief 53.
func (l *lowerer) baseTypeName(ti *check.TypeInfo) string {
	if ti == nil {
		return ""
	}
	if sym := l.cr.DeclaringSymbolForType(ti); sym != nil && sym.Name != "" {
		return sym.Name
	}
	// An imported group that this package binds only through a class
	// field, parameter or local: SymbolForType's fallback would answer
	// that binding's name ("origin"), so the declaring package's symbol
	// comes first.
	if name := l.externDeclaredName(ti); name != "" {
		return name
	}
	sym := l.cr.SymbolForType(ti)
	if sym != nil && sym.Name != "" && sym.Kind != check.SymVariable && sym.Kind != check.SymConstant && sym.Kind != check.SymParameter {
		return sym.Name
	}
	// An instance names its generic base, not a constant or variable
	// that happens to share its TypeInfo (Parse's `DIGITS: Parser(Match)`
	// shares the Parser(Match) instance, finding #527).
	if base := l.cr.GenericBase(ti); base != nil && base != ti {
		if name := l.baseTypeName(base); name != "" {
			return name
		}
	}
	if sym != nil && sym.Name != "" {
		return sym.Name
	}
	if l.cr != nil {
		for base, instMap := range l.cr.Instances {
			for _, inst := range instMap {
				if inst == ti {
					if sym := l.cr.SymbolForType(base); sym != nil && sym.Name != "" {
						return sym.Name
					}
					// An instance of an imported parameterised group
					// (`KeyValue(Element, String)` from Collections,
					// R-17-MAP-9): the base is bound in the declaring
					// package's CheckResult.
					for _, ext := range l.externs {
						if ext.CR == nil {
							continue
						}
						if sym := ext.CR.SymbolForType(base); sym != nil && sym.Name != "" {
							return sym.Name
						}
					}
				}
			}
		}
	}
	// Imported aggregate: the consumer cr has no symbol bound to ti, but
	// the declaring package's CheckResult does — and the TypeInfo pointer
	// is shared across the loader, so SymbolForType resolves it by
	// identity. This is what lets the field-read / case-dispatch fast path
	// recover "ServiceFlags" etc. for a cross-package value (finding #197
	// b/c); without it baseTypeName falls to DisplayName → "group" and the
	// groupLayouts lookup misses, dropping the read to the corrupting
	// runtime-hashtable path.
	for _, ext := range l.externs {
		if ext.CR == nil {
			continue
		}
		if sym := ext.CR.SymbolForType(ti); sym != nil && sym.Name != "" {
			return sym.Name
		}
	}
	return check.DisplayName(l.cr, ti)
}

// findReleaseFunc locates the user-declared `release(s: T)` function
// for a binding's type, used by WithStmt lowering (stage 5, brief
// 06a). Walks funcByDecl looking for a function named "release" whose
// first parameter is a NamedType matching typeName. Returns the entry
// and true on hit; zero value and false otherwise.
//
// Type matching is by simple identifier comparison — generic /
// parameterised release functions (e.g. `release(c: List(T))`) are
// not supported at this stage and fall through to the legacy
// brava_rt_with_release path. Successor briefs widen this.
func (l *lowerer) findReleaseFunc(typeName string) (funcEntry, bool) {
	if typeName == "" {
		return funcEntry{}, false
	}
	for d, e := range l.funcByDecl {
		if d.Name.Name != "release" || len(d.Params) == 0 {
			continue
		}
		nt, ok := d.Params[0].Typ.(*parse.NamedType)
		if !ok || len(nt.Name) == 0 {
			continue
		}
		if nt.Name[len(nt.Name)-1].Name == typeName {
			return e, true
		}
	}
	return funcEntry{}, false
}

// findReleaseFuncTI is the release function of the Releasable type ti:
// by its name, else by identity, the `release` whose first parameter's
// type is ti (a class of another package, whose display name is
// qualified while the release's parameter names it bare).
func (l *lowerer) findReleaseFuncTI(ti *check.TypeInfo) (funcEntry, bool) {
	if e, ok := l.findReleaseFunc(check.DisplayName(l.cr, ti)); ok {
		return e, true
	}
	if ti == nil {
		return funcEntry{}, false
	}
	base := l.cr.GenericBase(ti)
	for d, e := range l.funcByDecl {
		if d.Name.Name != "release" || len(d.Params) != 1 {
			continue
		}
		sym := l.symOf(d)
		if sym == nil || sym.Type == nil || len(sym.Type.Params) != 1 {
			continue
		}
		param := sym.Type.Params[0]
		if param == ti {
			return e, true
		}
		if base != nil && base == l.cr.GenericBase(param) {
			if name, _, ok := l.instantiateTypes(d, e.mangled, []*check.TypeInfo{ti}, nil); ok {
				e.mangled = name
				return e, true
			}
		}
	}
	return funcEntry{}, false
}

// paramTypeSuffix computes a suffix like "_i64" or "_i1" from the
// LLVM parameter types of a function declaration. Used to distinguish
// overloaded functions that share a name.
func paramTypeSuffix(cr *check.CheckResult, fd *parse.FunctionDecl) string {
	sym := cr.Symbols[fd]
	if sym == nil || sym.Type == nil {
		return ""
	}
	var parts []string
	for _, pt := range sym.Type.Params {
		parts = append(parts, suffixPart(ir.LLVMType(pt)))
	}
	if len(parts) == 0 {
		return ""
	}
	return "_" + strings.Join(parts, "_")
}

// suffixPart spells an LLVM type as an identifier fragment: a struct type
// (a range value's `{i64, i64}`, finding #1075) has no identifier
// spelling of its own.
func suffixPart(ty string) string {
	switch ty {
	case ir.RangeRep64:
		return "range"
	case ir.RangeRepWide:
		return "range128"
	}
	if !strings.ContainsAny(ty, "{}, ") {
		return ty
	}
	r := strings.NewReplacer("{i64, i64}", "range", "{i128, i128}", "range128", "{", "S", "}", "E", ", ", "_", " ", "")
	return r.Replace(ty)
}

// implementsReleasable reports a class declared `is Releasable`, of this
// unit or of a consumed package (whose ClassDecl is in that package's
// CheckResult, not l.cr): its object has one owner, which releases it.
func (l *lowerer) implementsReleasable(ti *check.TypeInfo) bool {
	if check.TypeImplementsReleasable(l.cr, ti) {
		return true
	}
	if ti == nil || ti.Kind != check.TkClass {
		return false
	}
	// Generic instances of ordinary classes inherit their declaration's
	// ownership. Channel ends keep their separate runtime count model.
	var base *check.TypeInfo
	if len(ti.Params) > 0 && l.chanEndSide(ti) < 0 {
		base = l.cr.GenericBase(ti)
	}
	if check.TypeImplementsReleasable(l.cr, base) {
		return true
	}
	if l.releasableExt == nil {
		l.releasableExt = map[releasableKey]bool{}
	}
	// (keyed by the class's name as well: a generic instance overwrites a
	// type-parameter node in place, so one pointer names several classes)
	key := releasableKey{ti, ti.ClassName}
	if v, ok := l.releasableExt[key]; ok {
		return v
	}
	v := false
	for _, ext := range l.externs {
		if ext.CR != nil && (check.TypeImplementsReleasable(ext.CR, ti) || check.TypeImplementsReleasable(ext.CR, base)) {
			v = true
			break
		}
	}
	l.releasableExt[key] = v
	return v
}

// releasableKey keys implementsReleasable's cache.
type releasableKey struct {
	ti   *check.TypeInfo
	name string
}
