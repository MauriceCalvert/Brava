// derived.go — brief 46, finding #41.
//
// Compiler-generated equality and ordering for groups that derive
// Equatable / Comparable. The spec (§4.5, §6.4) says the compiler
// emits matching implementations from the group's member list; pre-
// brief 46 the lowerer had no such emission and `==` on two group
// values reduced to a pointer-identity compare. This file:
//
//   - walks every TkGroup declaration in the package, identifies any
//     derived contracts on its Derives clause, and registers a
//     synthesised `<Pkg>_<TypeName>_eq` / `<TypeName>_lt` function
//     entry in derivedFuncs (preregisterDerived);
//   - emits the function bodies as field-wise compare sequences
//     (emitDerivedFuncs);
//   - is consulted by lowerBinary's EQEQ / SLASHEQ / LT / GT / LTEQ
//     / GTEQ arms (dispatchGroupEq, dispatchGroupLt, ...) to route
//     to the synthesised function when both operands are TkGroup
//     with a derived contract.
//
// Finding #61: classes do reach the binary-op dispatch site, but
// the binary-op site has no overload-resolution machinery —
// `cr.Overload` is keyed by `*parse.CallExpr`, not `*parse.BinaryExpr`.
// So a class with a user-supplied `function "=="` lowered to the
// default ptr-compare until dispatchUserBinop was added as a second-
// chance lookup against `funcByDecl`. The original "out of scope"
// note above was an under-checked assumption (no chapter-6 fixture
// invoked a class `==` at runtime, so the gap stayed silent).

package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
)

// derivedKind classifies which compiler-generated function a
// derivedEntry represents.
type derivedKind uint8

const (
	derivedEq derivedKind = iota
	derivedLt
)

// derivedEntry records one synthesised function plus the metadata the
// body emission needs. fields is the ordered list of group fields the
// compare walks: for `_eq` every field in declaration order; for
// `_lt` the field list named on `Comparable(f1, f2, ...)` (or
// declaration order when bare).
type derivedEntry struct {
	kind     derivedKind
	mangled  string
	typeName string
	groupTI  *check.TypeInfo
	layout   groupLayout
	fields   []check.Field
}

// derivedKey identifies one synthesised function by type name + kind.
type derivedKey struct {
	typeName string
	kind     derivedKind
}

// preregisterDerived walks pkg for TkGroup declarations whose Derives
// clause lists Equatable or Comparable. Run after preregisterDecl so
// the group struct layouts in l.groupLayouts are already populated.
func (l *lowerer) preregisterDerived(pkg *parse.Package) {
	l.walkPackage(pkg, (*lowerer).collectDerived)
}

// collectDerived inspects one declaration node.
func (l *lowerer) collectDerived(n parse.Node, pkg string) {
	switch d := n.(type) {
	case *parse.PackageDecl:
		inner := d.Name[len(d.Name)-1].Name
		for _, m := range d.Decls {
			l.collectDerived(m, inner)
		}
	case *parse.GroupDecl:
		l.collectDerivedGroup(d, pkg)
	}
}

// collectDerivedGroup registers `_eq` (for Equatable) and `_lt` (for
// Comparable) entries for one group. Parameterised groups (Params
// non-empty) are skipped — monomorphisation is a separate concern.
func (l *lowerer) collectDerivedGroup(d *parse.GroupDecl, pkg string) {
	if len(d.Params) > 0 || d.Derives == nil {
		return
	}
	sym := l.cr.Symbols[d]
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkGroup {
		return
	}
	ti := sym.Type
	layout, ok := l.groupLayouts[d.Name.Name]
	if !ok {
		// Finding #417: a ZERO-FIELD group has no struct layout, but
		// its derived `==` is well-defined (vacuously TRUE — the
		// emitter's zero-field arm never touches the layout). Without
		// this carve-out the registration bailed and `a == b` fell to
		// the pointer icmp, comparing two fresh instances unequal.
		if len(ti.Fields) != 0 {
			return
		}
	}
	for _, item := range d.Derives.Contracts {
		switch derivedContractName(item.Contract) {
		case "Equatable":
			l.registerDerivedEntry(derivedEntry{
				kind:     derivedEq,
				mangled:  ir.Mangle(l.manglePkg(pkg), d.Name.Name+"_eq"),
				typeName: d.Name.Name,
				groupTI:  ti,
				layout:   layout,
				fields:   ti.Fields,
			})
		case "Comparable":
			l.registerDerivedEntry(derivedEntry{
				kind:     derivedLt,
				mangled:  ir.Mangle(l.manglePkg(pkg), d.Name.Name+"_lt"),
				typeName: d.Name.Name,
				groupTI:  ti,
				layout:   layout,
				fields:   comparableFieldList(item.Fields, ti.Fields),
			})
		}
	}
}

// derivedContractName returns the leaf identifier of a derives-item's
// contract type expression. `Equatable` and `Comparable(...)` both
// resolve to a NamedType; the parameter list is carried separately on
// DerivesItem.Fields.
func derivedContractName(t parse.TypeExpr) string {
	nt, ok := t.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return ""
	}
	return nt.Name[len(nt.Name)-1].Name
}

// comparableFieldList resolves the field-name list named on a
// `Comparable(f1, f2, ...)` clause to the matching Field records.
// Bare `is Comparable` defaults to all fields in declaration order.
func comparableFieldList(clauseFields []parse.Ident, all []check.Field) []check.Field {
	if len(clauseFields) == 0 {
		return all
	}
	out := make([]check.Field, 0, len(clauseFields))
	for _, cf := range clauseFields {
		for _, f := range all {
			if f.Name == cf.Name {
				out = append(out, f)
				break
			}
		}
	}
	return out
}

// registerDerivedEntry stores the entry in the lowerer's derived
// table. First write wins on duplicate keys.
func (l *lowerer) registerDerivedEntry(entry derivedEntry) {
	if l.derivedFuncs == nil {
		l.derivedFuncs = make(map[derivedKey]derivedEntry)
	}
	key := derivedKey{typeName: entry.typeName, kind: entry.kind}
	if _, exists := l.derivedFuncs[key]; exists {
		return
	}
	l.derivedFuncs[key] = entry
}

// emitDerivedFuncs emits the LLVM function body for every registered
// derived entry. Walks keys in a stable order so the IR text is
// byte-stable across repeated bravac invocations.
func (l *lowerer) emitDerivedFuncs() {
	if len(l.derivedFuncs) == 0 {
		return
	}
	keys := make([]derivedKey, 0, len(l.derivedFuncs))
	for k := range l.derivedFuncs {
		keys = append(keys, k)
	}
	sortDerivedKeys(keys)
	for _, k := range keys {
		e := l.derivedFuncs[k]
		switch e.kind {
		case derivedEq:
			l.emitDerivedEqBody(e)
		case derivedLt:
			l.emitDerivedLtBody(e)
		}
	}
}

// emitDerivedEqBody emits:
//
//	define i1 @<mangled>(ptr %a, ptr %b) {
//	entry:
//	  ... compare field 0: br eq → next1, ne → ret_false
//	next1:
//	  ... compare field 1: br eq → next2, ne → ret_false
//	  ...
//	nextN:  ; reached only when every field equal
//	  ret i1 true
//	ret_false:
//	  ret i1 false
//	}
func (l *lowerer) emitDerivedEqBody(entry derivedEntry) {
	sig := "i1 " + entry.mangled + "(ptr %a, ptr %b)"
	l.b.NewFunction(sig, entry.mangled)
	l.b.StartBlock("entry")
	retFalse := l.b.FreshLabel("eq_false")
	if len(entry.fields) == 0 {
		// Zero-field group: degenerate but well-defined.
		l.b.Emit("ret i1 true")
		l.b.StartBlock(retFalse)
		l.b.Emit("ret i1 false")
		return
	}
	// Pre-compute the per-field check-block labels.
	nextLabels := make([]string, len(entry.fields))
	for i := range nextLabels {
		nextLabels[i] = l.b.FreshLabel("eq_check_next")
	}
	for i, f := range entry.fields {
		if i > 0 {
			l.b.StartBlock(nextLabels[i-1])
		}
		var onEq string
		if i == len(entry.fields)-1 {
			onEq = nextLabels[i] // ret-true tail
		} else {
			onEq = nextLabels[i]
		}
		l.emitFieldEqCompare(entry, f, i, retFalse, onEq)
	}
	// Tail block: all fields equal → ret true.
	l.b.StartBlock(nextLabels[len(entry.fields)-1])
	l.b.Emit("ret i1 true")
	l.b.StartBlock(retFalse)
	l.b.Emit("ret i1 false")
}

// emitFieldEqCompare emits the GEP + load + compare + conditional
// branch for one field. On equal we branch to onEq; on unequal to
// onNeq.
func (l *lowerer) emitFieldEqCompare(entry derivedEntry, f check.Field, idx int, onNeq, onEq string) {
	slot := idx
	if name := f.Name; name != "" {
		if s, ok := entry.layout.fieldIndex(name); ok {
			slot = s
		}
	}
	fieldTy := entry.layout.fieldTypes[slot]
	// field by field at the working width, never bytewise (padding is
	// not data; value_representation_design.md 10)
	pa := l.fieldGEP(entry.layout, "%a", slot)
	pb := l.fieldGEP(entry.layout, "%b", slot)
	va := l.loadField(entry.layout, pa, slot, nil)
	vb := l.loadField(entry.layout, pb, slot, nil)
	if r, ok := l.deepEqCall(check.AsList(f.Type), va, vb); ok {
		// A List, Set or Map field holding nested collections compares each
		// element by its own equality (finding #1580).
		l.b.Emit("br i1 %s, label %%%s, label %%%s", r, onEq, onNeq)
		return
	}
	if seqFieldEq(f.Type) {
		// A List field compares element-wise, an inline bounded block
		// (#839) and a heap seq alike.
		eq := l.emitPayloadEq(f.Type, fieldTy, va, vb, entry.typeName+"."+f.Name)
		l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, onEq, onNeq)
		return
	}
	if ft := check.AsList(f.Type); ft != nil && ft.Kind == check.TkSequence {
		// A List of groups, classes or boxed values (the older arms above
		// compare scalar and List elements): each element by its own
		// equality, not by pointer (finding #1580).
		if fn, ok := l.slotEqFn(ft); ok {
			eq := l.b.FreshReg()
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", eq, fn, va, vb)
			l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, onEq, onNeq)
			return
		}
	}
	if ft := check.AsList(f.Type); ft != nil && (ft.Kind == check.TkSet || ft.Kind == check.TkCollection) {
		// A Set or Map field compares structurally (R-17-SET-5, R-17-MAP-6;
		// R-04-CONTRACT-10: each member for equality), a bounded one held
		// inline in the group's block (#839 stage 4) and a heap one alike:
		// the slot's address is no value to compare (finding #1471). The
		// same compare as `a.f == b.f` (collCompareV).
		r, ok := l.collCompareV(scan.EQEQ, nil, ft, value{reg: va, ty: "ptr"}, value{reg: vb, ty: "ptr"})
		if !ok {
			panic(fmt.Sprintf("lower: derived equality: no structural equality for the %s field of %s (finding #1471)", f.Name, entry.typeName))
		}
		l.b.Emit("br i1 %s, label %%%s, label %%%s", r.reg, onEq, onNeq)
		return
	}
	eq := l.b.FreshReg()
	switch fieldKind(f.Type) {
	case fkList:
		l.ensureExtern("@brava_rt_seq_eq")
		l.b.Emit("%s = call i1 @brava_rt_seq_eq(ptr %s, ptr %s)", eq, va, vb)
	case fkGroup:
		nested := l.fieldNestedEqName(f.Type)
		if nested != "" {
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", eq, nested, va, vb)
		} else {
			l.b.Emit("%s = icmp eq ptr %s, %s", eq, va, vb)
		}
	case fkRef:
		if pl, ok := optPayload(fieldTy); ok {
			// An optional held inline as {i1, payload} (a scalar or a range):
			// equal when both are absent, or both present with equal payloads
			// (finding #1670).
			eq = l.emitInlineOptEq(fieldTy, pl, va, vb)
			break
		}
		l.b.Emit("%s = icmp eq ptr %s, %s", eq, va, vb)
	default:
		if ir.IsRangeRep(fieldTy) {
			eq = l.emitRangeEq(fieldTy, va, vb) // finding #1075
			break
		}
		l.b.Emit("%s = icmp eq %s %s, %s", eq, fieldTy, va, vb)
	}
	l.b.Emit("br i1 %s, label %%%s, label %%%s", eq, onEq, onNeq)
}

// emitInlineOptEq compares two optionals of the inline representation
// {i1, payload} by presence, then (when both are present) by payload: a
// range by its two bounds, any other payload as an integer. An absent
// optional's payload is never compared.
func (l *lowerer) emitInlineOptEq(ty, payload, a, b string) string {
	pa, pb := l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = extractvalue %s %s, 0", pa, ty, a)
	l.b.Emit("%s = extractvalue %s %s, 0", pb, ty, b)
	va, vb := l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = extractvalue %s %s, 1", va, ty, a)
	l.b.Emit("%s = extractvalue %s %s, 1", vb, ty, b)
	var pay string
	switch {
	case ir.IsRangeRep(payload):
		pay = l.emitRangeEq(payload, va, vb)
	case strings.HasPrefix(payload, "i"):
		pay = l.b.FreshReg()
		l.b.Emit("%s = icmp eq %s %s, %s", pay, payload, va, vb)
	default:
		panic(fmt.Sprintf("lower: derived equality: no equality for an optional payload of representation %s (finding #1670)", payload))
	}
	same, absent, either, r := l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg(), l.b.FreshReg()
	l.b.Emit("%s = icmp eq i1 %s, %s", same, pa, pb)
	l.b.Emit("%s = xor i1 %s, true", absent, pa)
	l.b.Emit("%s = or i1 %s, %s", either, absent, pay)
	l.b.Emit("%s = and i1 %s, %s", r, same, either)
	return r
}

// emitDerivedLtBody emits a strict lex-compare:
//
//	entry / nextI:
//	  load a.fi, b.fi
//	  lt = a.fi < b.fi
//	  br lt → ret_true, → chkI_gt
//	chkI_gt:
//	  gt = b.fi < a.fi
//	  br gt → ret_false, → nextI+1
//	...
//	nextN:  ; reached when every field equal
//	  ret i1 false
func (l *lowerer) emitDerivedLtBody(entry derivedEntry) {
	sig := "i1 " + entry.mangled + "(ptr %a, ptr %b)"
	l.b.NewFunction(sig, entry.mangled)
	l.b.StartBlock("entry")
	retTrue := l.b.FreshLabel("lt_true")
	retFalse := l.b.FreshLabel("lt_false")
	if len(entry.fields) == 0 {
		l.b.Emit("ret i1 false")
		l.b.StartBlock(retTrue)
		l.b.Emit("ret i1 true")
		l.b.StartBlock(retFalse)
		l.b.Emit("ret i1 false")
		return
	}
	nextLabels := make([]string, len(entry.fields))
	for i := range nextLabels {
		nextLabels[i] = l.b.FreshLabel("lt_check_next")
	}
	for i, f := range entry.fields {
		if i > 0 {
			l.b.StartBlock(nextLabels[i-1])
		}
		nextField := nextLabels[i]
		l.emitFieldLtCompare(entry, f, i, retTrue, retFalse, nextField)
	}
	// Tail: every field equal → not strictly less.
	l.b.StartBlock(nextLabels[len(entry.fields)-1])
	l.b.Emit("ret i1 false")
	l.b.StartBlock(retTrue)
	l.b.Emit("ret i1 true")
	l.b.StartBlock(retFalse)
	l.b.Emit("ret i1 false")
}

// emitFieldLtCompare emits the two-compare sequence: a.f < b.f → true;
// b.f < a.f → false; else fall through to nextField.
func (l *lowerer) emitFieldLtCompare(entry derivedEntry, f check.Field, idx int, trueLabel, falseLabel, nextField string) {
	slot := idx
	if name := f.Name; name != "" {
		if s, ok := entry.layout.fieldIndex(name); ok {
			slot = s
		}
	}
	fieldTy := entry.layout.fieldTypes[slot]
	// field by field at the working width, never bytewise (padding is
	// not data; value_representation_design.md 10)
	pa := l.fieldGEP(entry.layout, "%a", slot)
	pb := l.fieldGEP(entry.layout, "%b", slot)
	va := l.loadField(entry.layout, pa, slot, nil)
	vb := l.loadField(entry.layout, pb, slot, nil)
	lt := l.b.FreshReg()
	gt := l.b.FreshReg()
	if ft := check.AsList(f.Type); needsDeepLt(ft) {
		if fn, ok := l.slotLtFn(ft); ok {
			// A List field of nested Lists or groups orders element-wise by
			// each element's own order (finding #1580, R-17-LIST-9).
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", lt, fn, va, vb)
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", gt, fn, vb, va)
			chk := l.b.FreshLabel("lt_check_gt")
			l.b.Emit("br i1 %s, label %%%s, label %%%s", lt, trueLabel, chk)
			l.b.StartBlock(chk)
			l.b.Emit("br i1 %s, label %%%s, label %%%s", gt, falseLabel, nextField)
			return
		}
	}
	switch fieldKind(f.Type) {
	case fkList:
		l.ensureExtern("@brava_rt_seq_lt")
		l.b.Emit("%s = call i1 @brava_rt_seq_lt(ptr %s, ptr %s)", lt, va, vb)
		l.b.Emit("%s = call i1 @brava_rt_seq_lt(ptr %s, ptr %s)", gt, vb, va)
	case fkGroup:
		nested := l.fieldNestedLtName(f.Type)
		if nested != "" {
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", lt, nested, va, vb)
			l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", gt, nested, vb, va)
		} else {
			l.b.Emit("%s = icmp ult ptr %s, %s", lt, va, vb)
			l.b.Emit("%s = icmp ult ptr %s, %s", gt, vb, va)
		}
	default:
		op := scalarLtOp(f.Type)
		l.b.Emit("%s = %s %s %s, %s", lt, op, fieldTy, va, vb)
		l.b.Emit("%s = %s %s %s, %s", gt, op, fieldTy, vb, va)
	}
	chk := l.b.FreshLabel("lt_check_gt")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", lt, trueLabel, chk)
	l.b.StartBlock(chk)
	l.b.Emit("br i1 %s, label %%%s, label %%%s", gt, falseLabel, nextField)
}

// dispatchGroupEq routes a TkGroup binary `==` site through the
// synthesised _eq function. Returns the i1 result + true when
// dispatch fires; (zero, false) when no derivation is registered.
// Finding #61: when no derived `_eq` exists (the operand is a
// class, or a group that does not derive Equatable), fall through
// to a user-supplied `==` lookup.
func (l *lowerer) dispatchGroupEq(lhs, rhs value, ti *check.TypeInfo) (value, bool) {
	// A user-supplied operator wins over the derivation, as for `>`,
	// `<=`, `>=` (finding #615).
	if v, ok := l.dispatchUserBinop(lhs, rhs, ti, "=="); ok {
		return v, true
	}
	entry, ok := l.derivedEqEntry(l.homeTypeName(ti))
	if !ok {
		entry, ok = l.externDerivedEntry(ti, derivedEq)
	}
	if ok {
		la := coerce(l.b, lhs, "ptr")
		rb := coerce(l.b, rhs, "ptr")
		r := l.b.FreshReg()
		l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, entry.mangled, la, rb)
		return value{reg: r, ty: "i1"}, true
	}
	return value{}, false
}

// dispatchGroupNe: prefer a user-supplied `<>` directly; otherwise
// invert dispatchGroupEq with xor.
func (l *lowerer) dispatchGroupNe(lhs, rhs value, ti *check.TypeInfo) (value, bool) {
	if v, ok := l.dispatchUserBinop(lhs, rhs, ti, "<>"); ok {
		return v, true
	}
	eq, ok := l.dispatchGroupEq(lhs, rhs, ti)
	if !ok {
		return value{}, false
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = xor i1 %s, true", r, eq.reg)
	return value{reg: r, ty: "i1"}, true
}

// dispatchGroupLt routes `a < b` through `_lt`. Finding #61:
// falls through to a user-supplied `<` when no derived entry
// exists.
func (l *lowerer) dispatchGroupLt(lhs, rhs value, ti *check.TypeInfo) (value, bool) {
	// A user-supplied operator wins over the derivation, as for `>`,
	// `<=`, `>=` (finding #615).
	if v, ok := l.dispatchUserBinop(lhs, rhs, ti, "<"); ok {
		return v, true
	}
	entry, ok := l.derivedLtEntry(l.homeTypeName(ti))
	if !ok {
		entry, ok = l.externDerivedEntry(ti, derivedLt)
	}
	if ok {
		la := coerce(l.b, lhs, "ptr")
		rb := coerce(l.b, rhs, "ptr")
		r := l.b.FreshReg()
		l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, entry.mangled, la, rb)
		return value{reg: r, ty: "i1"}, true
	}
	return value{}, false
}

// dispatchGroupGt: prefer a user-supplied `>` directly; otherwise
// swap operands and use `_lt` (works for derived `_lt` and for
// user-supplied `<`).
func (l *lowerer) dispatchGroupGt(lhs, rhs value, ti *check.TypeInfo) (value, bool) {
	if v, ok := l.dispatchUserBinop(lhs, rhs, ti, ">"); ok {
		return v, true
	}
	return l.dispatchGroupLt(rhs, lhs, ti)
}

// dispatchGroupLe: prefer a user-supplied `<=` directly; otherwise
// not (b < a).
func (l *lowerer) dispatchGroupLe(lhs, rhs value, ti *check.TypeInfo) (value, bool) {
	if v, ok := l.dispatchUserBinop(lhs, rhs, ti, "<="); ok {
		return v, true
	}
	gt, ok := l.dispatchGroupLt(rhs, lhs, ti)
	if !ok {
		return value{}, false
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = xor i1 %s, true", r, gt.reg)
	return value{reg: r, ty: "i1"}, true
}

// dispatchGroupGe: prefer a user-supplied `>=` directly; otherwise
// not (a < b).
func (l *lowerer) dispatchGroupGe(lhs, rhs value, ti *check.TypeInfo) (value, bool) {
	if v, ok := l.dispatchUserBinop(lhs, rhs, ti, ">="); ok {
		return v, true
	}
	lt, ok := l.dispatchGroupLt(lhs, rhs, ti)
	if !ok {
		return value{}, false
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = xor i1 %s, true", r, lt.reg)
	return value{reg: r, ty: "i1"}, true
}

// dispatchUserBinop looks up a user-defined binary operator
// function named `opName` whose first parameter type matches `ti`
// (compared via check.DisplayName) and whose return type is
// Boolean (i1). Emits a call and returns the i1 result on success.
//
// Finding #61: classes (and groups that do not derive Equatable /
// Comparable) supply their own operator bodies as ordinary
// FunctionDecls. The binary-op site has no overload-resolution
// machinery (cr.Overload is keyed by *parse.CallExpr only), so
// the lowerer walks funcByDecl directly. The walk is O(N) per
// dispatch site but N is small (user + linked stdlib decls) and
// the call only fires when the derived path missed.
func (l *lowerer) dispatchUserBinop(lhs, rhs value, ti *check.TypeInfo, opName string) (value, bool) {
	if ti == nil {
		return value{}, false
	}
	// Finding #414: baseTypeName (not DisplayName) so an IMPORTED
	// class resolves to its nominal name, mirroring groupEq/LtMangled
	// (#262) — DisplayName returns the generic kind word for a type
	// whose Symbol lives in the extern's own CheckResult.
	target := l.baseTypeName(ti)
	if name, ok := l.instTypeNames[ti]; ok {
		target = name // an instance's overwritten type parameter (#580)
	}
	for fd, entry := range l.funcByDecl {
		if fd == nil || fd.Name.Name != opName {
			continue
		}
		symCR := l.cr
		sym := symCR.Symbols[fd]
		if sym == nil && l.homeCR != nil {
			// This module's own operator, reached from a consumed
			// package's generic instance (finding #580).
			symCR = l.homeCR
			sym = symCR.Symbols[fd]
		}
		if sym == nil || sym.Type == nil || len(sym.Type.Params) == 0 {
			continue
		}
		if check.DisplayName(symCR, sym.Type.Params[0]) != target {
			continue
		}
		// Comparison operators must return Boolean (i1). Skip any
		// stray operator overload that does not — defensive guard
		// in case a user declares e.g. a non-Boolean `==`.
		if entry.retType != "i1" {
			continue
		}
		la := coerce(l.b, lhs, "ptr")
		rb := coerce(l.b, rhs, "ptr")
		r := l.b.FreshReg()
		l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, entry.mangled, la, rb)
		return value{reg: r, ty: "i1"}, true
	}
	// Finding #414: direct ==/<>/< on CONSUMED stdlib class values
	// (e.g. Duration) — the operator body lives in the extern package;
	// resolve it there. Previously these fell through to the pointer
	// icmp and compared identity silently.
	if m, ok := l.externClassOpMangled(ti, opName); ok {
		la := coerce(l.b, lhs, "ptr")
		rb := coerce(l.b, rhs, "ptr")
		r := l.b.FreshReg()
		l.b.Emit("%s = call i1 %s(ptr %s, ptr %s)", r, m, la, rb)
		return value{reg: r, ty: "i1"}, true
	}
	return value{}, false
}

// groupLtMangled resolves the `<` operator of a group / class key type to
// the mangled LLVM name of the function that implements it: the derived
// `_lt` (a `Comparable` contract) when present, else a user-supplied `"<"`
// FunctionDecl whose first parameter type matches and whose result is
// Boolean. Returns ("", false) when neither exists. The sort engine passes
// the result to the runtime comparator kernels as a function pointer so a
// list of groups orders by the type's own `<` (finding #239). Mirrors the
// resolution order in dispatchGroupLt + dispatchUserBinop, but yields the
// name instead of emitting a call.
func (l *lowerer) groupLtMangled(ti *check.TypeInfo) (string, bool) {
	if ti == nil {
		return "", false
	}
	if check.IsWideUnsigned(ti) {
		return l.box128Fn("ult"), true // read unsigned (finding #722)
	}
	if isBoxedElem(ti) {
		return l.box128Fn("lt"), true // boxed 128-bit slots (finding #514)
	}
	if isOptElem(ti) {
		// `@T` is not Comparable (§6.4 table): the checker rejects an
		// ordering of optional elements (typeIsComparable, typeIsKey).
		panic("lower: an ordering of optional `@T` elements reached the lowerer; @T is not Comparable (finding #1005)")
	}
	// baseTypeName (not DisplayName) recovers the nominal name of an
	// IMPORTED class/group whose Symbol is not in l.cr — DisplayName would
	// return the generic kind word ("class"), which never matches a
	// registered entry (finding #262 sort facet).
	target := l.baseTypeName(ti)
	for fd, entry := range l.funcByDecl {
		if fd == nil || fd.Name.Name != "<" {
			continue
		}
		symCR := l.cr
		sym := symCR.Symbols[fd]
		if sym == nil && l.homeCR != nil {
			// This module's own operator, reached from a consumed
			// package's generic instance (finding #580).
			symCR = l.homeCR
			sym = symCR.Symbols[fd]
		}
		if sym == nil || sym.Type == nil || len(sym.Type.Params) == 0 {
			continue
		}
		if check.DisplayName(symCR, sym.Type.Params[0]) != target {
			continue
		}
		if entry.retType != "i1" {
			continue
		}
		return entry.mangled, true
	}
	// Finding #262 (sort facet) — a CONSUMED stdlib class's `<` operator.
	// dispatchUserBinop / the funcByDecl walk above resolve the receiver
	// type via l.cr.Symbols[fd], which is nil for an extern fd (it belongs
	// to the extern package's own CheckResult). Resolve such an operator
	// through the extern's CR instead, returning the exact symbol the
	// stdlib emitted (e.g. Duration's `<` in package Concurrent links as
	// @brava_Concurrent_op_lt_ptr_ptr_ret_i1 — overload-suffixed because
	// Timestamp also defines `<`). The operator BODY is compiled in the
	// stdlib's own object; the consumer only needs the declare + the
	// function pointer the comparator kernel calls.
	// A user-supplied operator wins over the derivation (finding #615),
	// as dispatchGroupLt / dispatchGroupEq resolve it.
	if entry, ok := l.derivedLtEntry(target); ok {
		return entry.mangled, true
	}
	if m, ok := l.externClassOpMangled(ti, "<"); ok {
		return m, true
	}
	return "", false
}

// groupEqMangled resolves the `==` of a group / class element type to
// the mangled LLVM name of the function implementing it: the derived
// `_eq` (an `Equatable` derivation) when present, else a user-supplied
// `"=="` FunctionDecl, else a consumed stdlib class operator. Mirrors
// groupLtMangled (#239) for the equality facet. Used by the inline
// Set / List membership probe (finding #312), which passes stored and
// probe object pointers to the resolved function per element.
func (l *lowerer) groupEqMangled(ti *check.TypeInfo) (string, bool) {
	if ti == nil {
		return "", false
	}
	if check.IsRangeValue(ti) {
		return l.rangeBoxEqFn(ir.LLVMType(ti)), true // boxed range values (finding #1075)
	}
	if isBoxedElem(ti) {
		return l.box128Fn("eq"), true // boxed 128-bit slots (finding #514)
	}
	if isOptElem(ti) {
		return l.optBoxEqFn(ir.LLVMType(ti)), true // boxed options (finding #1005)
	}
	target := l.baseTypeName(ti)
	if name, ok := l.instTypeNames[ti]; ok {
		target = name
	} else if name, ok := l.instCopyNames[ti]; ok {
		// A type argument of a generic instance of a consumed package:
		// the package's CheckResult does not name the program's type
		// (finding #706, `distinct` over a group).
		target = name
	}
	for fd, entry := range l.funcByDecl {
		if fd == nil || fd.Name.Name != "==" {
			continue
		}
		symCR := l.cr
		sym := symCR.Symbols[fd]
		if sym == nil && l.homeCR != nil {
			// This module's own operator, reached from a consumed
			// package's generic instance (finding #580).
			symCR = l.homeCR
			sym = symCR.Symbols[fd]
		}
		if sym == nil || sym.Type == nil || len(sym.Type.Params) == 0 {
			continue
		}
		if check.DisplayName(symCR, sym.Type.Params[0]) != target {
			continue
		}
		if entry.retType != "i1" {
			continue
		}
		return entry.mangled, true
	}
	// A user-supplied operator wins over the derivation (finding #615),
	// as dispatchGroupLt / dispatchGroupEq resolve it.
	if entry, ok := l.derivedEqEntry(target); ok {
		return entry.mangled, true
	}
	// a group a consumed package derives Equatable for (its `_eq`, as `a ==
	// b` on two imported group values calls it, #521)
	if entry, ok := l.externDerivedEntry(ti, derivedEq); ok {
		return entry.mangled, true
	}
	if m, ok := l.externClassOpMangled(ti, "=="); ok {
		return m, true
	}
	return "", false
}

// externClassOpMangled resolves a consumed stdlib class's binary operator
// (`opName`) to its package-mangled LLVM symbol, matching the receiver
// type via the EXTERN package's own CheckResult (l.cr does not carry
// imported operator symbols). Returns ("", false) when no extern class
// supplies a matching Boolean-returning operator. Emits the `declare` for
// the resolved symbol so the call site links (finding #262 sort facet).
func (l *lowerer) externClassOpMangled(ti *check.TypeInfo, opName string) (string, bool) {
	if ti == nil {
		return "", false
	}
	target := l.baseTypeName(ti)
	for _, ext := range l.externs {
		if ext.Pkg == nil || ext.CR == nil || ext.Pkg.Name == "" || ext.IsProvider {
			continue
		}
		for _, e := range ext.Pkg.Public {
			cd, ok := e.Decl.(*parse.ClassDecl)
			if !ok || isBuiltinDispatchedClass(cd.Name.Name) {
				continue
			}
			for _, m := range cd.Public {
				fd, ok := m.(*parse.FunctionDecl)
				if !ok || fd.Name.Name != opName || fd.Body == nil {
					continue
				}
				sym := ext.CR.Symbols[fd]
				if sym == nil || sym.Type == nil || len(sym.Type.Params) == 0 {
					continue
				}
				// Match the receiver (first parameter) type by display name
				// in the extern's own CheckResult.
				if check.DisplayName(ext.CR, sym.Type.Params[0]) != target {
					continue
				}
				// The exact symbol the stdlib emitted — including any
				// overload-suffix disambiguation (Concurrent has both
				// Duration `<` and Timestamp `<`, so op_lt is suffixed).
				mangled := l.externMangledFor(ext, fd)
				if mangled == "" {
					continue
				}
				if !l.declaredExterns[mangled] {
					var paramTypes []string
					for _, pt := range sym.Type.Params {
						paramTypes = append(paramTypes, ir.LLVMType(pt))
					}
					sig := "i1 " + mangled + "(" + strings.Join(paramTypes, ", ") + ")"
					l.addExtern(sig)
					l.declaredExterns[mangled] = true
				}
				return mangled, true
			}
		}
	}
	return "", false
}

// derivedEqEntry returns the entry registered for `<typeName>_eq`.
func (l *lowerer) derivedEqEntry(typeName string) (derivedEntry, bool) {
	if l.derivedFuncs == nil {
		return derivedEntry{}, false
	}
	e, ok := l.derivedFuncs[derivedKey{typeName: typeName, kind: derivedEq}]
	return e, ok
}

// externDerivedEntry links the derived `_eq` / `_lt` of a group consumed
// from a package (Clock's Date and Time, finding #521): the defining
// package emits `<Pkg>_<Group>_eq` / `_lt` for every group deriving
// Equatable / Comparable, so the consumer declares and calls it. Before
// this, `a == b` on two imported group values compared the pointers.
func (l *lowerer) externDerivedEntry(ti *check.TypeInfo, kind derivedKind) (derivedEntry, bool) {
	if ti == nil || ti.Kind != check.TkGroup {
		return derivedEntry{}, false
	}
	want := "Equatable"
	suffix := "_eq"
	if kind == derivedLt {
		want, suffix = "Comparable", "_lt"
	}
	for _, ext := range l.externs {
		if ext.Pkg == nil || ext.CR == nil || ext.Pkg.Name == "" {
			continue
		}
		for _, e := range ext.Pkg.Public {
			gd, ok := e.Decl.(*parse.GroupDecl)
			if !ok || len(gd.Params) > 0 || gd.Derives == nil {
				continue
			}
			sym := ext.CR.Symbols[gd]
			if sym == nil || sym.Type != ti {
				continue
			}
			derives := false
			for _, item := range gd.Derives.Contracts {
				if derivedContractName(item.Contract) == want {
					derives = true
				}
			}
			if !derives {
				return derivedEntry{}, false
			}
			mangled := ir.Mangle(ext.Pkg.Name, gd.Name.Name+suffix)
			if !l.declaredExterns[mangled] {
				l.addExtern("i1 " + mangled + "(ptr, ptr)")
				l.declaredExterns[mangled] = true
			}
			return derivedEntry{kind: kind, mangled: mangled, typeName: gd.Name.Name, groupTI: ti}, true
		}
	}
	return derivedEntry{}, false
}

// derivedLtEntry returns the entry registered for `<typeName>_lt`.
func (l *lowerer) derivedLtEntry(typeName string) (derivedEntry, bool) {
	if l.derivedFuncs == nil {
		return derivedEntry{}, false
	}
	e, ok := l.derivedFuncs[derivedKey{typeName: typeName, kind: derivedLt}]
	return e, ok
}

// fieldNestedEqName returns the mangled name of a nested-group field's
// synthesised _eq function (if any). Empty when none is registered.
func (l *lowerer) fieldNestedEqName(ti *check.TypeInfo) string {
	if ti == nil || l.derivedFuncs == nil {
		return ""
	}
	if e, ok := l.derivedFuncs[derivedKey{typeName: l.homeTypeName(ti), kind: derivedEq}]; ok {
		return e.mangled
	}
	return ""
}

// fieldNestedLtName mirrors fieldNestedEqName for Comparable.
func (l *lowerer) fieldNestedLtName(ti *check.TypeInfo) string {
	if ti == nil || l.derivedFuncs == nil {
		return ""
	}
	if e, ok := l.derivedFuncs[derivedKey{typeName: l.homeTypeName(ti), kind: derivedLt}]; ok {
		return e.mangled
	}
	return ""
}

// sortDerivedKeys orders the keys deterministically: by typeName,
// then by kind (eq before lt).
func sortDerivedKeys(keys []derivedKey) {
	for i := 1; i < len(keys); i++ {
		for j := i; j > 0; j-- {
			a, b := keys[j-1], keys[j]
			if a.typeName < b.typeName || (a.typeName == b.typeName && a.kind <= b.kind) {
				break
			}
			keys[j-1], keys[j] = b, a
		}
	}
}

// fieldKindTag classifies a field's TypeInfo for emission dispatch.
type fieldKindTag uint8

const (
	fkScalar fieldKindTag = iota
	fkList                // a List of words compared by content (seqByContent), a String among them
	fkGroup
	fkRef
	fkUnknown
)

// fieldKind dispatches on TypeInfo.Kind.
func fieldKind(ti *check.TypeInfo) fieldKindTag {
	if ti == nil {
		return fkUnknown
	}
	if seqByContent(ti) {
		return fkList
	}
	switch ti.Kind {
	case check.TkGroup, check.TkClass:
		return fkGroup
	case check.TkRef:
		return fkRef
	case check.TkIntegral, check.TkCountable, check.TkRange, check.TkEnum,
		check.TkByte, check.TkChar, check.TkBoolean, check.TkDecimal, check.TkUnit:
		return fkScalar
	}
	return fkUnknown
}

// seqFieldEq reports whether a List field of type ti has an
// element-wise equality (scalar or List elements, a String's among them).
func seqFieldEq(ti *check.TypeInfo) bool {
	ti = check.AsList(ti)
	if ti == nil || ti.Kind != check.TkSequence {
		return false
	}
	et := setElemType(ti)
	if et == nil || isBoxedElem(et) {
		return false
	}
	return seqByContent(et) || (fieldKind(et) == fkScalar && et.Kind != check.TkDecimal)
}

// scalarLtOp returns the LLVM compare mnemonic for `<` on a scalar.
// Integral / Decimal / Range are signed; digits (`double`) is a float
// compare; Count / Byte / Char / Enum stay unsigned.
func scalarLtOp(ti *check.TypeInfo) string {
	if ti == nil {
		return "icmp ult"
	}
	switch ti.Kind {
	case check.TkIntegral, check.TkDecimal:
		return "icmp slt"
	case check.TkRange:
		// Finding #412: range subtypes are signed word-width values —
		// the old unsigned default made W(-5) < W(3) compare FALSE.
		return "icmp slt"
	case check.TkReal:
		// Finding #412: a digits member is a `double` — the old
		// default emitted invalid IR (`icmp ult double`), masked until
		// finding #413 made opt failures fatal.
		return "fcmp olt"
	default:
		return "icmp ult"
	}
}

// dispatchClassArith lowers an arithmetic operator (`+`, `-`, `*`) whose
// left operand is a class or group with a user operator function
// (R-01-OP_OVERLOAD-1, finding #512): the call goes to the operator
// body whose two parameter types match the operands — Clock's Duration
// `+` (Duration, Duration) and Instant `+` (Instant, Duration) share the
// name and the LLVM shape, so both parameters are matched. A right
// operand that is not a group or class matches a parameter that is not
// one either (Duration `*` (Duration, Integral)). The local operator is
// tried first, then a consumed package's class operator. Before this the
// operands fell through to integer arithmetic on the object handles.
func (l *lowerer) dispatchClassArith(lhs, rhs value, leftTI, rightTI *check.TypeInfo, opName string) (value, bool) {
	if leftTI == nil {
		return value{}, false
	}
	leftName := l.baseTypeName(leftTI)
	rightAggregate := rightTI != nil && (rightTI.Kind == check.TkGroup || rightTI.Kind == check.TkClass)
	rightName := ""
	if rightAggregate {
		rightName = l.baseTypeName(rightTI)
	}
	matches := func(cr *check.CheckResult, fd *parse.FunctionDecl) (*check.TypeInfo, bool) {
		if fd == nil || fd.Name.Name != opName || len(fd.Params) != 2 {
			return nil, false
		}
		sym := cr.Symbols[fd]
		if sym == nil || sym.Type == nil || len(sym.Type.Params) != 2 || len(sym.Type.Returns) != 1 {
			return nil, false
		}
		if check.DisplayName(cr, sym.Type.Params[0]) != leftName {
			return nil, false
		}
		p1 := sym.Type.Params[1]
		p1Aggregate := p1 != nil && (p1.Kind == check.TkGroup || p1.Kind == check.TkClass)
		if p1Aggregate != rightAggregate {
			return nil, false
		}
		if rightAggregate && check.DisplayName(cr, p1) != rightName {
			return nil, false
		}
		return sym.Type, true
	}
	emit := func(mangled string, ft *check.TypeInfo) value {
		retTy := ir.LLVMType(ft.Returns[0])
		a := coerce(l.b, lhs, ir.LLVMType(ft.Params[0]))
		b := coerce(l.b, rhs, ir.LLVMType(ft.Params[1]))
		r := l.b.FreshReg()
		l.b.Emit("%s = call %s %s(%s %s, %s %s)", r, retTy, mangled,
			ir.LLVMType(ft.Params[0]), a, ir.LLVMType(ft.Params[1]), b)
		return value{reg: r, ty: retTy}
	}
	for fd, entry := range l.funcByDecl {
		if ft, ok := matches(l.cr, fd); ok && entry.mangled != "" {
			return emit(entry.mangled, ft), true
		}
	}
	for _, ext := range l.externs {
		if ext.Pkg == nil || ext.CR == nil || ext.Pkg.Name == "" || ext.IsProvider {
			continue
		}
		for _, e := range ext.Pkg.Public {
			var members []parse.Node
			switch d := e.Decl.(type) {
			case *parse.ClassDecl:
				if isBuiltinDispatchedClass(d.Name.Name) {
					continue
				}
				members = d.Public
			case *parse.FunctionDecl:
				members = []parse.Node{d}
			default:
				continue
			}
			for _, m := range members {
				fd, ok := m.(*parse.FunctionDecl)
				if !ok || fd.Body == nil {
					continue
				}
				ft, ok := matches(ext.CR, fd)
				if !ok {
					continue
				}
				mangled := l.externMangledFor(ext, fd)
				if mangled == "" {
					continue
				}
				if !l.declaredExterns[mangled] {
					l.addExtern(ir.LLVMType(ft.Returns[0]) + " " + mangled + "(" +
						ir.LLVMType(ft.Params[0]) + ", " + ir.LLVMType(ft.Params[1]) + ")")
					l.declaredExterns[mangled] = true
				}
				return emit(mangled, ft), true
			}
		}
	}
	return value{}, false
}

// homeTypeName names ti for the derived-function tables: by this module's
// CheckResult, also while a consumed package's generic instance is lowered
// against that package's (homeCR, finding #580), so an element type the
// module declares finds its derived `_eq` / `_lt`.
func (l *lowerer) homeTypeName(ti *check.TypeInfo) string {
	if name, ok := l.instTypeNames[ti]; ok {
		return name // an instance's overwritten type parameter
	}
	name := check.DisplayName(l.cr, ti)
	if l.homeCR != nil {
		if home := check.DisplayName(l.homeCR, ti); home != "" {
			if _, ok := l.derivedFuncs[derivedKey{typeName: home, kind: derivedLt}]; ok {
				return home
			}
			if _, ok := l.derivedFuncs[derivedKey{typeName: home, kind: derivedEq}]; ok {
				return home
			}
		}
	}
	return name
}
