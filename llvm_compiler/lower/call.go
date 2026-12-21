package lower

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// lowerCall emits a real `call` instruction to the function named by
// `x.Func`, passing every argument with its actual LLVM type.
// Unknown function names fall through to a no-op that returns zero.
//
// Identifier-callable targets are resolved through knownFuncs first;
// then the runtime impure names are handled (run, send, etc.).
// Method-call targets (`obj.method(...)`) prepend the object as the
// implicit first argument and look up the method via a
// `<TypeName>_<methodName>` key so different classes can share a
// method name without colliding.
func (l *lowerer) lowerCall(x *parse.CallExpr) value {
	l.markIntermediates(x) // a conversion's argument, abs's (#2292)
	mark, tmark := len(l.iterTemps), len(l.typedTemps)
	l.callDepth++
	unhoist := l.hoistArgsInSourceOrder(x)
	v := l.lowerCallBody(x)
	unhoist()
	l.callDepth--
	if len(l.typedTemps) > tmark {
		if !blockEndsWithTerminator(l.b) {
			for _, t := range l.typedTemps[tmark:] {
				l.walkHeld("release", t.v, t.ti)
			}
		}
		l.typedTemps = l.typedTemps[:tmark]
	}
	if len(l.iterTemps) > mark {
		if !blockEndsWithTerminator(l.b) {
			for _, t := range l.iterTemps[mark:] {
				l.dropSeq(value{reg: t, ty: "ptr"})
			}
		}
		l.iterTemps = l.iterTemps[:mark]
	}
	return v
}

func (l *lowerer) lowerCallBody(x *parse.CallExpr) value {
	if v, ok := l.lowerCoreCallOnNonSeq(x); ok { // finding #1175
		return v
	}
	if v, ok := l.lowerOptElemAccess(x); ok { // finding #1195, FX8
		return v
	}
	if bare := l.collectionsQualifiedAsBare(x); bare != nil {
		return l.lowerCall(bare)
	}
	if free := l.methodQueryAsFree(x); free != nil {
		return l.lowerCall(free)
	}
	if free := l.coreMethodAsFree(x); free != nil { // FX7 sweep
		return l.lowerCall(free)
	}
	if v, ok := l.lowerToSet(x); ok { // FX7 sweep
		return v
	}
	if method := l.freeAggregateAsMethod(x); method != nil {
		return l.lowerCall(method)
	}
	// A plain call of another unit's Brava function: the call itself,
	// before any hardwired arm (the predicate the OIR emitter routes by).
	if _, _, ok := l.plainForeignCall(x); ok {
		v, _ := l.lowerCallOverload(x)
		return v
	}
	if _, _, ok := l.externalCall(x); ok {
		v, _ := l.lowerCallOverload(x)
		return v
	}
	if _, _, ok := l.intrinsicCall(x); ok {
		v, _ := l.lowerCallOverload(x) // its intrinsic branch
		return v
	}
	// Finding #426: `f'result(n)` in an ensure checked at a multi-value
	// return.
	if ax, ok := x.Func.(*parse.AttrExpr); ok && ax.Attr.Name == "result" && l.curResults != nil && len(x.Args) == 1 {
		if lit, ok := x.Args[0].Value.(*parse.IntLiteral); ok {
			if n, err := strconv.Atoi(normaliseIntLiteral(lit.Text)); err == nil && n >= 1 && n <= len(l.curResults) {
				return l.curResults[n-1]
			}
		}
	}
	if v, ok := l.lowerTryCall(x); ok {
		return v
	}
	if v, ok := l.lowerParseGlyphCall(x); ok { // member_of(Digit), #490
		return v
	}
	if v, ok := l.lowerParseTypedCall(x); ok { // map, find, parse over Parser(T), #527
		return v
	}
	if v, ok := l.lowerGlyphTextCall(x); ok { // Discrete.to_text / from_text, #673
		return v
	}
	if v, ok := l.lowerCodeCall(x); ok { // T'code(n), #431
		return v
	}
	if v, ok := l.lowerPositionOp(x); ok { // R-02-POS-4
		return v
	}
	if v, ok := l.lowerIteratorCall(x); ok { // §6.4.1 iterators
		return v
	}
	if v, ok := l.lowerMathIntegerCall(x); ok {
		return v
	}
	if v, ok := l.lowerMathAbsMinMax(x); ok { // §17.4 over a scalar (FX14)
		return v
	}
	if v, ok := l.lowerMathSingleCall(x); ok { // binary32 maths, #617
		return v
	}
	if v, ok := l.lowerHardwareRawCall(x); ok { // §17.21 Raw, finding #572
		return v
	}
	if v, ok := l.lowerHardwareOpCall(x); ok {
		return v
	}
	if v, ok := l.lowerSayCall(x); ok {
		return v
	}
	if v, ok := l.lowerIoCall(x); ok {
		return v
	}
	if v, ok := l.lowerCancelTokenCall(x); ok { // CancelToken, finding #700
		return v
	}
	if v, ok := l.lowerConcurrencyCall(x); ok { // §13 / §16.4, finding #438
		return v
	}
	if v, ok := l.lowerToStringCall(x); ok {
		return v
	}
	if v, ok := l.lowerFormatFixedCall(x); ok {
		return v
	}
	if v, ok := l.lowerMathRoundCall(x); ok {
		return v
	}
	if v, ok := l.lowerClockFromSecondsCall(x); ok {
		return v
	}
	if v, ok := l.lowerImageCall(x); ok {
		return v
	}
	if v, ok := l.lowerOrdinalCall(x); ok {
		return v
	}
	if v, ok := l.lowerValCall(x); ok {
		return v
	}
	// Finding #161 — Discrete.try_val (safe @T accessor). Must precede
	// the generic dispatch, which folds the unknown call to 0 so the
	// @T presence flag always reads absent.
	if v, ok := l.lowerTryValCall(x); ok {
		return v
	}
	if v, ok := l.lowerCyclicCall(x); ok { // R-02-CYCLIC-1, R-17-DISC-5
		return v
	}
	if v, ok := l.lowerSuccPredCall(x); ok {
		return v
	}
	if op := check.KernelPrimitiveCall(l.cr, x); op != "" { // §17.48
		if v, ok := l.lowerKernelPrimitive(x, op); ok {
			return v
		}
	}
	if v, ok := l.lowerLayoutCall(x); ok { // §17.32, finding #570
		return v
	}
	if v, ok := l.lowerJsonCall(x); ok { // §17.25, finding #2320
		return v
	}
	if v, ok := l.lowerParseCall(x); ok {
		return v
	}
	if v, ok := l.lowerBoundedConversion(x); ok {
		return v
	}
	if v, ok := l.lowerStringFromCodePoint(x); ok {
		return v
	}
	if v, ok := l.lowerQueryDSLCall(x); ok {
		return v
	}
	if v, ok := l.lowerOrderByCallForm(x); ok {
		return v
	}
	// Finding #315 — must precede lowerCollectionCount: a type-witness
	// `count(Day)` is the §17.6 cardinality, not a collection count.
	if v, ok := l.lowerDiscreteCountCall(x); ok {
		return v
	}
	if v, ok := l.lowerCollectionCount(x); ok {
		return v
	}
	if v, ok := l.lowerCollIsEmpty(x); ok {
		return v
	}
	if v, ok := l.lowerCollFill(x); ok {
		return v
	}
	if v, ok := l.lowerCallFnField(x); ok { // h.hook(3), #509
		return v
	}
	if v, ok := l.lowerCallVariantCtorQualified(x); ok {
		return v
	}
	if v, ok := l.lowerCallQualifiedTypeConversion(x); ok {
		return v
	}
	if v, ok := l.lowerCallQualifiedGroupCtor(x); ok {
		return v
	}
	if v, ok := l.lowerCallIdentCallee(x); ok {
		return v
	}
	if v, ok := l.lowerCallPrivileged(x); ok {
		return v
	}
	if v, ok := l.lowerCallBareIntrinsic(x); ok {
		return v
	}
	if v, ok := l.lowerCallGateway(x); ok {
		return v
	}
	if v, ok := l.lowerBoxedMembership(x); ok { // finding #514
		return v
	}
	if v, ok := l.lowerCallOverload(x); ok {
		return v
	}
	if v, ok := l.lowerCallFnValue(x); ok {
		return v
	}
	return l.lowerCallOrdinary(x)
}

// lowerCallFnValue handles an indirect call through a function value:
// `action()` where `action` is a parameter or local binding of
// `function(...)` type. Direct calls to named functions resolve via
// the knownFuncs path in lowerCallOrdinary; this arm covers the case
// where the callee is a *value* binding (SymParameter / SymVariable
// whose Type is TkFunc).
//
// Finding #150: without this arm such a call fell through to
// lowerCallOrdinary, whose final branch emits errorf("unknown
// function") and returns vZero — emitting no instruction. Because
// lowering diagnostics (l.errors) were not then surfaced by the driver
// (they are a hard E_LOWER since #289), the call silently vanished: the function value was never invoked,
// so a panic raised in its body never fired and an enclosing
// `try ... when panic` never saw it. This blocked behavioural
// verification of Testing.assert_panics (§17.15). The fix is to emit
// the indirect `call` so the callee actually runs; panic propagation
// then flows through the existing runtime machinery exactly as it
// does for a statically-named call.
func (l *lowerer) lowerCallFnValue(x *parse.CallExpr) (value, bool) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	sym, ok := l.cr.Refs[id]
	if !ok || sym == nil {
		return value{}, false
	}
	// Only value bindings — not named functions, types, packages, etc.
	if sym.Kind != check.SymParameter && sym.Kind != check.SymVariable {
		return value{}, false
	}
	ft := sym.Type
	if ft == nil || ft.Kind != check.TkFunc {
		return value{}, false
	}
	return l.callThroughFnValue(x, ft), true
}

// lowerCallFnField handles a call through a function-typed field of a
// group or class value: `h.hook(3)` where `hook: function(Small) return
// Small` (R-11-FNARG-2, R-11-FNTYPE-3). The checker types it through
// the field (funcFieldType, check/panic.go); here the field is loaded as
// a closure value and called indirectly, exactly as `f = h.hook; f(3)`.
// Before this arm the member call was read as a method call by name and
// failed with `lowerCall: unknown function "hook"` (finding #509).
func (l *lowerer) lowerCallFnField(x *parse.CallExpr) (value, bool) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return value{}, false
	}
	if id, ok := mem.Object.(*parse.IdentExpr); ok {
		if sym := l.cr.Refs[id]; sym != nil && sym.Kind != check.SymParameter && sym.Kind != check.SymVariable {
			return value{}, false // Pkg.f(...), Type.f(...)
		}
	}
	ot := l.cr.TypeOf[mem.Object]
	if ot == nil || (ot.Kind != check.TkGroup && ot.Kind != check.TkClass) {
		return value{}, false
	}
	for _, f := range ot.Fields {
		if f.Name == mem.Member.Name && f.Type != nil && f.Type.Kind == check.TkFunc {
			return l.callThroughFnValue(x, f.Type), true
		}
	}
	return value{}, false
}

// callThroughFnValue emits the indirect call of x, whose callee
// expression evaluates to a function value of type ft.
func (l *lowerer) callThroughFnValue(x *parse.CallExpr, ft *check.TypeInfo) value {
	// The callee register holds the closure record (LLVMType(TkFunc) is
	// "ptr", closure.go). Loading goes through lowerExprV so a
	// mutable-slot local is read from its alloca.
	callee := l.lowerExprV(x.Func)
	fnReg := coerce(l.b, callee, "ptr")
	// Lower arguments, coercing each to the function value's declared
	// parameter type where known.
	var args []value
	for i, a := range x.Args {
		var av value
		if i < len(ft.Params) && ft.Params[i] != nil && ft.Params[i].Kind == check.TkIntegral {
			// An `Integral` slot is the 128-bit word: the argument
			// reaches it exactly, each source by its own reading
			// (finding #721).
			av = value{reg: l.lowerWide(a.Value), ty: "i128"}
		} else {
			av = l.lowerExprV(a.Value)
		}
		if i < len(ft.Params) && ft.Params[i] != nil {
			if expected := fnABIType(ft.Params[i]); expected == "i64" && av.ty == "i128" {
				// A wide argument fits the 64-bit parameter or panics
				// RangeOverflow, never truncates (finding #660).
				l.emitWordBindCheck(ft.Params[i], av, a.Value, "RangeOverflow")
			}
			if expected := fnABIType(ft.Params[i]); expected != "" && expected != av.ty {
				av = value{reg: coerce(l.b, av, expected), ty: expected}
			}
		}
		args = append(args, av)
	}
	retTy, _ := funcTypeLLVM(ft)
	return l.callClosure(fnReg, retTy, args)
}

// lowerCallVariantCtorQualified handles a qualified variant
// constructor call: `Cmd.Move(x=1, y=2)` or
// `ResultA.Ok(value=Index(1))`. The Func is a MemberExpr with
// Object resolving to a SymType (TkUnion) and the Member name
// appearing in variantLayouts. Prefer the qualified key
// (`<UnionName>.<VariantName>`) which disambiguates same-named
// variants across two unions; fall back to the bare key for safety.
// Brief 49 / finding #40.
func (l *lowerer) lowerCallVariantCtorQualified(x *parse.CallExpr) (value, bool) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return value{}, false
	}
	// A package-qualified variant `Xml.Node.CdataNode(text = t)`: the
	// union the qualifier names owns the layout (finding #535).
	if inner, ok := mem.Object.(*parse.MemberExpr); ok {
		pkgID, isID := inner.Object.(*parse.IdentExpr)
		if !isID {
			return value{}, false
		}
		pkg := l.cr.Refs[pkgID]
		if pkg == nil || pkg.Kind != check.SymPackage || pkg.Members == nil {
			return value{}, false
		}
		us := pkg.Members.Lookup(inner.Member.Name)
		if us == nil || us.Kind != check.SymType || us.Type == nil {
			return value{}, false
		}
		if _, found := l.unionVariantLayout(us.Type, mem.Member.Name); found {
			return l.lowerVariantConstructorOf(x, mem.Member.Name, us.Type), true
		}
		return value{}, false
	}
	objId, ok := mem.Object.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	sym, ok := l.cr.Refs[objId]
	if !ok || sym == nil || sym.Kind != check.SymType {
		return value{}, false
	}
	qkey := objId.Name.Name + "." + mem.Member.Name
	if _, ok := l.variantLayouts[qkey]; ok {
		return l.lowerVariantConstructor(x, qkey), true
	}
	if _, ok := l.variantLayouts[mem.Member.Name]; ok {
		return l.lowerVariantConstructor(x, mem.Member.Name), true
	}
	return value{}, false
}

// lowerCallQualifiedTypeConversion handles a package-qualified
// primitive type conversion: `Hardware.Uint8(255)`, `Hardware.Int32(x)`.
// The Func is a MemberExpr whose Object resolves to a SymPackage and
// whose Member names a primitive SymType in that package's Members
// scope. Without this arm the qualified form is not recognised as a
// conversion (lowerCallIdentCallee only matches a bare IdentExpr
// callee), so the call falls through to a default that yields 0 — the
// "Hardware fixed-width integer values lower to 0" defect (finding
// #200). Mirrors the bare-IdentExpr primitive-conversion path at
// lowerCallIdentCallee.
func (l *lowerer) lowerCallQualifiedTypeConversion(x *parse.CallExpr) (value, bool) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return value{}, false
	}
	objId, ok := mem.Object.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	sym, ok := l.cr.Refs[objId]
	if !ok || sym == nil || sym.Members == nil {
		return value{}, false
	}
	memSyms := sym.Members.Symbols[mem.Member.Name]
	if len(memSyms) == 0 || memSyms[0] == nil {
		return value{}, false
	}
	ms := memSyms[0]
	if ms.Kind == check.SymType && ms.Type != nil &&
		isPrimitiveKind(ms.Type.Kind) && len(x.Args) == 1 {
		return l.lowerTypeConversion(x, ms.Type), true
	}
	return value{}, false
}

// lowerCallQualifiedGroupCtor handles a package-qualified group
// constructor: `Panic.IndexOutOfRange(index = "0", length = "0")`.
// The Func is a MemberExpr whose Object resolves to a SymPackage and
// whose Member names a `TkGroup` SymType with a registered groupLayout —
// the §15.6 panic catalogue value forms (#289 A1). Without this arm the
// qualified constructor mangles to an unknown function name
// (`Panic_IndexOutOfRange`) and folds. Routes to lowerConstructor,
// which builds the flat record from the layout and the named args.
func (l *lowerer) lowerCallQualifiedGroupCtor(x *parse.CallExpr) (value, bool) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return value{}, false
	}
	objId, ok := mem.Object.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	sym, ok := l.cr.Refs[objId]
	if !ok || sym == nil || sym.Members == nil {
		return value{}, false
	}
	memSyms := sym.Members.Symbols[mem.Member.Name]
	if len(memSyms) == 0 || memSyms[0] == nil {
		return value{}, false
	}
	ms := memSyms[0]
	if ms.Kind != check.SymType || ms.Type == nil || ms.Type.Kind != check.TkGroup {
		return value{}, false
	}
	if _, ok := l.groupLayouts[mem.Member.Name]; !ok {
		return value{}, false
	}
	return l.lowerConstructor(x, mem.Member.Name, ms.Type), true
}

// lowerCallIdentCallee handles call sites whose Func is a bare
// IdentExpr resolving to a type symbol (constructor or primitive
// type-conversion), a variant SymConstant (bare-variant ctor), or
// a SymPackage that maps to a universe collection type. Includes
// two fallbacks for cases where cr.Refs didn't link the IdentExpr
// (unresolved single-arg type-conversion shapes). Returns (zero,
// false) when none of the patterns matches and the caller should
// fall through to the next dispatcher arm.
func (l *lowerer) lowerCallIdentCallee(x *parse.CallExpr) (value, bool) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	sym, hasSym := l.cr.Refs[id]
	if hasSym && sym != nil && sym.Kind == check.SymType {
		if sym.Type != nil && isPrimitiveKind(sym.Type.Kind) && len(x.Args) == 1 {
			return l.lowerTypeConversion(x, sym.Type), true
		}
		return l.lowerConstructor(x, sym.Name, sym.Type), true
	}
	// A call whose callee is a generic *type parameter* — e.g. `N(0)` /
	// `N(n)` in Query.sum/average where `N: Numeric` is a type parameter
	// — is a generic numeric conversion. The type-erasure backend maps a
	// SymTypeParam to `ptr` with no concrete numeric type at lowering, so
	// no real value can be synthesised; correct support needs per-N
	// monomorphisation, which does not exist. Operator decision
	// (finding #289 A2): defer the generic aggregation surface as
	// unimplemented rather than monomorphise or scalar-erase. Emit an
	// honest unimplemented panic instead of the silent zero-fold the
	// unknown-function arm produced. Crucially this appends nothing to
	// l.errors, so the body lowers clean (no W_LOWER/E_LOWER) for the
	// import-only consumers that never call sum/average; the one caller
	// (R-17-QUERY-5) hits the panic at run time.
	if hasSym && sym != nil && sym.Kind == check.SymTypeParam && len(x.Args) == 1 {
		// inside a monomorphised instance (generic_inst.go) the type
		// parameter names its concrete argument: `N(count(s))` is the
		// ordinary conversion to it (finding #289)
		if ct := l.instSubst[sym.Name]; ct != nil && isPrimitiveKind(ct.Kind) {
			return l.lowerTypeConversion(x, ct), true
		}
	}
	if hasSym && sym != nil && sym.Kind == check.SymTypeParam {
		l.emitPanicStub("AssertError: generic numeric conversion through type parameter '" +
			id.Name.Name + "' is not implemented (generic Numeric aggregation requires monomorphisation; finding #289)")
		l.b.StartBlock(l.b.FreshLabel("after_panic"))
		// Return an i64 zero (not a ptr null): the unreachable code that
		// follows (`total += field(element)`) types its accumulator slot
		// from this init value, and an i64 slot keeps that dead
		// arithmetic valid IR. A ptr-typed zero would emit `add ptr,ptr`
		// which opt rejects. The value itself is never observed — the
		// panic above terminates the block.
		return vZero, true
	}
	// Brief 49 / finding #40 — union variant constructor via the
	// bare-variant binding. The resolver flattens every union
	// member as a SymConstant pointing at the parent TypeDecl
	// (resolve.go:234-242). Variant SymConstants for user-defined
	// unions are bound without a Type (the per-variant TypeInfo
	// lives on the union's TypeDecl); the variantLayouts map
	// populated by preregisterUnion is the authoritative shape
	// guard. SinkOutcome variants (Continue / Stop /
	// StopSuppressPropagation) are universe-bound and have no
	// parsed UnionTypeBody, so the lookup misses and the legacy
	// i64-ordinal fall-through in lowerIdent stays intact for the
	// panic register path.
	if hasSym && sym != nil && sym.Kind == check.SymConstant {
		if _, ok := l.variantLayouts[id.Name.Name]; ok {
			return l.lowerVariantConstructor(x, id.Name.Name), true
		}
	}
	// Brief 19 close — when `Collections.List` loads as a sibling
	// package, `List` resolves to a SymPackage rather than the
	// universe TkSequence type. Recognise the universe collection
	// names and dispatch via the constructor path regardless.
	if hasSym && sym != nil && sym.Kind == check.SymPackage {
		if bt, ok := check.BuiltinTypes()[id.Name.Name]; ok {
			switch bt.Kind {
			case check.TkSequence, check.TkSet, check.TkCollection:
				return l.lowerConstructor(x, id.Name.Name, bt), true
			}
		}
	}
	// #289 A3: an imported group's default that constructs a universe
	// collection (`receives_from: List(String) = List()` in
	// SystemManifest) is lowered at a *consumer* construction site
	// where the default expr's callee ident has no Ref — the imported
	// CheckResult carries resolved TypeInfo, not the group body's Refs —
	// so the SymType arm above misses and `List()` folds to the
	// unknown-function placeholder. Recognise the universe collection
	// names (List / Set / Map) by name when the ident is unresolved and
	// dispatch via the constructor path. A user function shadowing the
	// name resolves to a SymFunction (hasSym true), so this only fires
	// for the genuine universe constructor.
	if !hasSym || sym == nil {
		if bt, found := check.BuiltinTypes()[id.Name.Name]; found {
			switch bt.Kind {
			case check.TkSequence, check.TkSet, check.TkCollection:
				return l.lowerConstructor(x, id.Name.Name, bt), true
			}
		}
	}
	// Fallback: if the name matches a known type symbol but
	// cr.Refs didn't link this specific IdentExpr (e.g. due to
	// scope visibility at resolution time), look it up by name.
	if (!hasSym || sym == nil) && len(x.Args) == 1 {
		if ti, found := check.BuiltinTypes()[id.Name.Name]; found {
			return l.lowerTypeConversion(x, ti), true
		}
	}
	// Also check user-defined types registered in knownFuncs
	// (these were not resolved by the checker but are valid
	// type conversion calls).
	if (!hasSym || sym == nil) && len(x.Args) == 1 {
		for _, d := range l.funcByDecl {
			if d.overloadDecl != nil {
				if s := l.cr.Symbols[d.overloadDecl]; s != nil && s.Kind == check.SymType && s.Type != nil && isPrimitiveKind(s.Type.Kind) {
					if s.Name == id.Name.Name {
						return l.lowerTypeConversion(x, s.Type), true
					}
				}
			}
		}
	}
	return value{}, false
}

// lowerCallPrivileged dispatches a small closed family of
// intrinsics (method_address, Panic.register*) that need access to
// argument AST nodes — TypeOf of the receiver, the literal text of
// a string-literal second argument — so it must run before generic
// argument lowering. See intrinsic_privileged.go.
func (l *lowerer) lowerCallPrivileged(x *parse.CallExpr) (value, bool) {
	entry, ok := l.resolveCalleeEntry(x)
	if !ok || !isPrivilegedIntrinsic(entry.intrinsicName) {
		return value{}, false
	}
	return l.lowerPrivilegedIntrinsic(entry.intrinsicName, x), true
}

// lowerCallBareIntrinsic dispatches a bare-IdentExpr callee whose
// knownFuncs entry has a non-empty intrinsicName. The lowered args
// pass through lowerIntrinsicCall.
func (l *lowerer) lowerCallBareIntrinsic(x *parse.CallExpr) (value, bool) {
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	e, ok2 := l.knownFuncs[id.Name.Name]
	if !ok2 || e.intrinsicName == "" {
		return value{}, false
	}
	var iargs []value
	for _, a := range x.Args {
		iargs = append(iargs, l.lowerExprV(a.Value))
	}
	if name, meta, ok := e.gatewayIntrinsicBinding(); ok {
		return l.lowerGatewayIntrinsic(name, meta, e.retType, iargs), true
	}
	retTy := e.retType
	if retTy == "" {
		// Brief 47: stdlib intrinsic entries register with
		// empty retType because their decl is generic over
		// T: Discrete. Resolve from the call-site TypeOf;
		// fall back to the first argument's lowered type.
		if ti, ok := l.cr.TypeOf[x]; ok && ti != nil {
			retTy = ir.LLVMType(ti)
		}
		if retTy == "" || retTy == "ptr" {
			if len(iargs) > 0 {
				retTy = iargs[0].ty
			}
		}
	}
	// Finding #46: thread the operand TypeInfo so the Bits arms can
	// recover T'bits for the bit_not mask / shift bound (the call's own
	// result type is the unresolved generic T).
	return l.lowerIntrinsicCallTI(e.intrinsicName, retTy, l.bitsOperandTI(x), iargs), true
}

// lowerCallGateway dispatches a gateway member call:
// Gateway.func_name(args). Resolves the member function by name in
// knownFuncs and emits a direct call.
func (l *lowerer) lowerCallGateway(x *parse.CallExpr) (value, bool) {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok {
		return value{}, false
	}
	objId, ok2 := mem.Object.(*parse.IdentExpr)
	if !ok2 {
		return value{}, false
	}
	sym, ok3 := l.cr.Refs[objId]
	if !ok3 || sym == nil || sym.Kind != check.SymGateway {
		return value{}, false
	}
	e, ok4 := l.knownFuncs[mem.Member.Name]
	if !ok4 {
		return value{}, false
	}
	var args []value
	for _, a := range x.Args {
		args = append(args, l.lowerExprV(a.Value))
	}
	if name, meta, ok := e.gatewayIntrinsicBinding(); ok {
		return l.lowerGatewayIntrinsic(name, meta, e.retType, args), true
	}
	var parts []string
	for _, a := range args {
		parts = append(parts, fmt.Sprintf("%s %s", a.ty, a.reg))
	}
	if e.retType == "void" {
		l.b.Emit("call void %s(%s)", e.mangled, strings.Join(parts, ", "))
		return value{reg: "void", ty: "void"}, true
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call %s %s(%s)", r, e.retType, e.mangled, strings.Join(parts, ", "))
	return value{reg: r, ty: e.retType}, true
}

// lowerCallOverload uses cr.Overload to dispatch a call resolved by
// the type checker to a specific function symbol. Handles two
// sub-paths: an intrinsic-resolved overload (lowerIntrinsicCall) and
// a direct call with full argument coercion (parametric receivers,
// union upcasts, parametric-return-type coercion). Returns
// (zero, false) when no overload was resolved.
func (l *lowerer) lowerCallOverload(x *parse.CallExpr) (value, bool) {
	picked, ok := l.cr.Overload[x]
	if !ok || picked == nil {
		return value{}, false
	}
	fd, ok := picked.Decl.(*parse.FunctionDecl)
	if !ok {
		return value{}, false
	}
	// The checker can resolve a bare call on an imported class value to a
	// same-named function of another package (`length(m)` on a Parse
	// Match picking StringOps' `length`, finding #425); the class's own
	// function wins, through lowerCallOrdinary.
	if id, isIdent := x.Func.(*parse.IdentExpr); isIdent && len(x.Args) > 0 {
		if key := l.externClassFuncForArg(id.Name.Name, x.Args[0].Value, len(x.Args)); key != "" {
			if own, ok := l.knownFuncs[key]; ok && l.classFuncWins(own.overloadDecl, fd) {
				return value{}, false
			}
		}
	}
	if universeStub(fd) {
		// The checker picked a Collections typing surface (`count` on
		// a List); the universe collection dispatch lowers it, never a
		// same-named user function of the package (#759).
		return value{}, false
	}
	e, ok := l.funcByDecl[fd]
	if !ok {
		e, ok = l.knownFuncs[fd.Name.Name]
	}
	if !ok {
		return value{}, false
	}
	l.declareForeignFn(fd, e)
	if fd.Gateway != "" && fd.IntrinsicName != "" {
		// A gateway `is intrinsic` binding (§16.9, finding #709).
		var iargs []value
		for _, a := range x.Args {
			iargs = append(iargs, l.lowerExprV(a.Value))
		}
		return l.lowerGatewayIntrinsic(fd.IntrinsicName, fd.IntrinsicArgs, ir.LLVMType(returnType(l.cr, fd)), iargs), true
	}
	if e.intrinsicName != "" {
		// Stdlib intrinsic resolved via cr.Overload (brief 47,
		// finding #46). registerExternDecl left retType empty
		// because the decl is generic over T: Discrete; the
		// concrete instantiation type lives on the call-site
		// TypeOf.
		var iargs []value
		for _, a := range x.Args {
			iargs = append(iargs, l.lowerExprV(a.Value))
		}
		l.intrinsicArgs = e.intrinsicArgs // (a runtime-only intrinsic's symbol, R-16-INTR-16)
		defer func() { l.intrinsicArgs = nil }()
		return l.lowerIntrinsicCallTI(e.intrinsicName, l.intrinsicRetType(x, iargs), l.bitsOperandTI(x), iargs), true
	}
	mangled := e.mangled
	retTy := e.retType
	// Finding #241 item B — `mutable` parameters are the in/out loan:
	// pass the address of the caller local's slot for each `mutable`
	// position of a USER callee, so a rebind in the callee writes back.
	// byRef positions are excluded from the value-type coercion below.
	// (Runtime-served stdlib ops keep the by-value handle convention;
	// takesMutableSlots is false for them.)
	userMut := l.takesMutableSlots(fd)
	byRef := map[int]bool{}
	var args []value
	var pickedTys []*check.TypeInfo
	if picked.Type != nil && picked.Type.Kind == check.TkFunc {
		pickedTys = picked.Type.Params
	}
	for i, a := range x.Args {
		if userMut && i < len(fd.Params) && fd.Params[i].Mutable {
			if slot, ok := l.argSlotAddr(a.Value); ok {
				byRef[i] = true
				args = append(args, slot)
				continue
			}
		}
		if i < len(pickedTys) && a.Name.Name == "" {
			// A range, String or Iterable object passed as an
			// `Iterable(T)` (finding #1010).
			if v, ok := l.bindIterable(a.Value, pickedTys[i]); ok {
				l.iterTemps = append(l.iterTemps, v.reg)
				args = append(args, v)
				continue
			}
		}
		args = append(args, l.lowerExprV(a.Value))
	}
	// Fill in missing default arguments.
	for i := len(x.Args); i < len(fd.Params); i++ {
		if fd.Params[i].Default != nil {
			args = append(args, l.lowerExprV(fd.Params[i].Default))
		}
	}
	// Finding #400: a call to a generic function whose type arguments are
	// all concrete calls the monomorphised instance; its parameters and
	// result take the substituted (concrete) types.
	var instSubst map[string]*check.TypeInfo
	{
		var argExprs []parse.Expr
		for _, a := range x.Args {
			argExprs = append(argExprs, a.Value)
		}
		if name, subst, ok := l.instantiateCall(fd, mangled, argExprs, x); ok {
			mangled = name
			instSubst = subst
			if sym := l.symOf(fd); sym != nil && sym.Type != nil && len(sym.Type.Returns) > 0 {
				retTy = instanceRetType(fd, sym.Type.Returns, subst)
				l.noteResultSubst(x, sym.Type.Returns, subst)
			}
		}
	}
	if instSubst == nil {
		l.eraseClosureArgs(x, fd, args)
	}
	// Brief 53: coerce each argument to the callee's
	// declared parameter type, scoped to the
	// parametric-receiver case (callee param is ptr
	// because it's TkTypeParam, but the actual arg
	// is i64 / i8 / double from a concrete
	// instantiation). The cr.Overload path
	// previously emitted call sites without coercion,
	// which broke parametric receivers (a Score (i64)
	// passed to a `v: T` param typed as ptr triggered
	// an ABI mismatch on x86_64 calling convention).
	// Brief 55 extends the coercion to TkRef
	// parameters: the implicit T → @T promotion at a
	// call site needs to wrap the scalar in
	// `{i1, T}` so the callee sees a well-formed
	// optional. Previously this mismatch silently
	// passed `i64 v` to a `{i1, i64} %p` parameter,
	// leaving the present-flag undefined.
	sym := l.cr.Symbols[fd]
	if sym == nil && instSubst != nil {
		sym = l.symOf(fd) // a consumed generic's local instance (#544)
	}
	if sym == nil {
		if xs := l.symOf(fd); xs != nil && xs.Type != nil {
			l.adaptIntegralArgs(x, args, byRef, xs.Type.Params)
		}
	}
	if sym != nil && sym.Type != nil {
		for i := range args {
			if byRef[i] {
				// In/out loan position: arg is the caller's slot
				// pointer; skip value-type coercion (would ptrtoint it).
				continue
			}
			if i < len(sym.Type.Params) && sym.Type.Params[i] != nil {
				// Finding #506: a binding to or from an unsigned 64-bit
				// word parameter is checked by each side's reading.
				if instSubst == nil && i < len(x.Args) {
					l.emitWordBindCheck(sym.Type.Params[i], args[i], x.Args[i].Value, "RangeOverflow")
				}
				if i < len(x.Args) && check.IsIntegralCourier(sym.Type.Params[i]) && args[i].ty != "i128" && isIntType(args[i].ty) {
					args[i] = l.wideValue(args[i], x.Args[i].Value) // finding #563
				} else if i < len(x.Args) && args[i].ty == "i128" && sym.Type.Params[i].Kind == check.TkIntegral && !check.IsWide(sym.Type.Params[i]) {
					args[i] = l.toBindStorage(args[i], x.Args[i].Value, sym.Type.Params[i]) // a 64-bit Integral parameter
				}
				pk := sym.Type.Params[i].Kind
				expected := ir.LLVMType(sym.Type.Params[i])
				if instSubst != nil {
					expected = ir.LLVMType(substTypeParams(sym.Type.Params[i], instSubst))
				}
				// Unwrap a narrowed inline-optional box passed to its
				// scalar payload parameter. A narrowed `@T` (`if r? … f(r)`)
				// lowers to the `{i1, T}` box, but a by-value `T` parameter
				// needs the payload. Other use sites (binary ops, returns)
				// already coerce the box; the call-arg path did not, so a
				// narrowed `@digits` arg passed the box and the callee read a
				// truncated / garbage double (#286). Scoped to the exact
				// box→payload shape so union / ptr params are untouched.
				if strings.HasPrefix(args[i].ty, "{i1, ") {
					payload := args[i].ty[len("{i1, ") : len(args[i].ty)-1]
					if expected == payload && expected != "" {
						args[i] = value{
							reg: coerce(l.b, args[i], expected),
							ty:  expected,
						}
					}
				}
				if pk == check.TkTypeParam || pk == check.TkRef {
					if expected != args[i].ty && expected != "" {
						args[i] = value{
							reg: coerce(l.b, args[i], expected),
							ty:  expected,
						}
					}
				}
				// Finding #60: when the callee parameter
				// expects a union and the argument is a
				// member type (scalar / group / class /
				// range subtype), wrap the value in the
				// variant struct so the callee can read
				// the discriminant and payload uniformly.
				// Mirrors brief 70's case-arm narrowing
				// on the receiving side.
				if pk == check.TkUnion && i < len(x.Args) {
					if w, ok := l.maybeWrapInVariant(
						args[i], x.Args[i].Value,
						sym.Type.Params[i]); ok {
						args[i] = w
					}
				}
			}
		}
	}
	var parts []string
	for _, a := range args {
		parts = append(parts, fmt.Sprintf("%s %s", a.ty, a.reg))
	}
	mangled, parts, _ = l.sretRewrite(x, fd, mangled, parts) // finding #839
	if retTy == "void" {
		l.b.Emit("call void %s(%s)", mangled, strings.Join(parts, ", "))
		return value{reg: "void", ty: "void"}, true
	}
	r := l.b.FreshReg()
	l.b.Emit("%s = call %s %s(%s)", r, retTy, mangled, strings.Join(parts, ", "))
	// Brief 53: when the callee's declared return type
	// is parametric (TkTypeParam → ptr) but the call
	// site expects a concrete instantiated type
	// (cr.TypeOf[x] = Score / i64), coerce the
	// returned value so downstream consumers see the
	// right LLVM type. Without this, `v: Score =
	// value_of(h)` would assign a ptr-shaped value to
	// an i64 slot. Scoped to TkTypeParam-returning
	// callees to avoid retypifying genuine ptr
	// returns whose cr.TypeOf is BadType.
	if retTy == "ptr" {
		calleeIsParam := false
		sym2 := l.cr.Symbols[fd]
		if sym2 == nil {
			sym2 = l.symOf(fd) // an imported (Core) callee (FX7 sweep)
		}
		if sym2 != nil && sym2.Type != nil && !fd.Yields {
			// (A yield function returns its stream, whatever it yields.)
			for _, rt := range sym2.Type.Returns {
				if rt != nil && rt.Kind == check.TkTypeParam {
					calleeIsParam = true
					break
				}
			}
		}
		if calleeIsParam {
			if ti, ok := l.cr.TypeOf[x]; ok && ti != nil &&
				ti.Kind != check.TkBad && ti.Kind != check.TkTypeParam {
				want := ir.LLVMType(ti)
				if want != "" && want != retTy && retTy != "void" {
					if instSubst == nil && (isInlineOpt(want) || l.optReceiverElem(x)) && l.cr.Symbols[fd] == nil {
						// An imported erased instance with an optional
						// element: its argument and result slots do not
						// carry the option (FX7 sweep: `first_or(s, d)` of a
						// stream of @Count printed a box address). A
						// compile-time refusal until it does (#1195).
						l.errorf("call to %q: an optional element through the erased Core instance has no lowering yet (finding #1195)", fd.Name.Name)
						return vZero, true
					}
					if instSubst == nil && !isInlineOpt(want) {
						// An erased instance returns the element's slot:
						// decode it (a 128-bit value's or an option's box,
						// a real's bits, a sub-word value; FX7 sweep).
						raw := l.b.FreshReg()
						l.b.Emit("%s = ptrtoint ptr %s to i64", raw, r)
						return slotDecode(l.b, raw, want), true
					}
					cv := coerce(l.b, value{reg: r, ty: retTy}, want)
					return value{reg: cv, ty: want}, true
				}
			}
		}
	}
	return value{reg: r, ty: retTy}, true
}

// lowerCallOrdinary is the catch-all path for calls that did not
// match any of the specialised dispatchers above. It resolves the
// callee name (IdentExpr -> name, MemberExpr -> qualified package
// call or method-with-receiver), lowers arguments, attempts
// type-aware Set/Map combiner / contains / get dispatch, and
// finally dispatches via knownFuncs / runtimeCalls /
// notImplementedBuiltins.
func (l *lowerer) lowerCallOrdinary(x *parse.CallExpr) value {
	// Gather arguments.
	var args []value
	// For method calls, the receiver is evaluated and passed as the
	// first argument.
	var calleeName string
	switch fn := x.Func.(type) {
	case *parse.IdentExpr:
		calleeName = fn.Name.Name
		// An imported class's function called bare on a value of that
		// class (`length(m)` on a Parse Match, finding #425) whose call the
		// checker left unresolved: prefer the class's own function over a
		// same-named bare registration (StringOps' `length`).
		if len(x.Args) > 0 {
			if key := l.externClassFuncForArg(fn.Name.Name, x.Args[0].Value, len(x.Args)); key != "" {
				calleeName = key
			}
		}
	case *parse.MemberExpr:
		// Brief 45: package-qualified call (e.g. Math.sqrt(x)). When the
		// Object resolves to a SymPackage, the call is a top-level
		// function in that package, not a method, so the package name
		// is NOT lowered as a value and no implicit receiver is
		// prepended. Linkage against the stdlib is provided by the
		// extern registrations LowerWithExterns laid into knownFuncs
		// under the key "<Pkg>_<name>".
		if objId, ok := fn.Object.(*parse.IdentExpr); ok {
			if sym, ok := l.cr.Refs[objId]; ok && sym != nil && sym.Kind == check.SymPackage {
				pkgName := sym.Name
				if pkgName == "" {
					pkgName = objId.Name.Name
				}
				calleeName = pkgName + "_" + fn.Member.Name
				// A public class function of the package
				// (`Concurrent.seconds`, R-07-STRUCT-8 / R-12-COLL-1) is
				// registered under its bare name, like the bare call.
				if _, ok := l.knownFuncs[calleeName]; !ok {
					// A class function picked by its first argument's
					// class (`Collections.is_empty(xs)` on a List, not a
					// Map: finding #672), else any public class function.
					if len(x.Args) > 0 {
						if key := l.externClassFuncForArg(fn.Member.Name, x.Args[0].Value, len(x.Args)); key != "" {
							calleeName = key
						}
					}
					if _, ok := l.knownFuncs[calleeName]; !ok {
						if key := l.externClassFuncKey(pkgName, fn.Member.Name); key != "" {
							calleeName = key
						}
					}
				}
				break
			}
			// Finding #262 — class-qualified STATIC call (e.g.
			// `Duration.seconds(n)`). A class's public function flattens
			// into scope (resolve.go), so it is a free function whose first
			// parameter is the class value, callable bare (`seconds(n)`) or
			// qualified by the type name. Brava has no implicit receiver, so
			// the qualified form must NOT lower the type name as a value nor
			// prepend a receiver — doing so passed a garbage register as a
			// phantom arg0 and shifted every real argument, so the callee
			// read its first parameter from the wrong slot (the
			// Concurrent.Duration `seconds(30)` → `to_seconds == 0` and the
			// faults this finding tracked). Resolve to the class-qualified
			// knownFuncs key if present, else the flat member name — the
			// same name the bare call uses.
			// Gateway-qualified call (`Bitwise.low_bits(x)`, §16.2): a
			// gateway function is registered under its bare name.
			if sym, ok := l.cr.Refs[objId]; ok && sym != nil && sym.Kind == check.SymGateway {
				calleeName = fn.Member.Name
				break
			}
			if sym, ok := l.cr.Refs[objId]; ok && sym != nil && sym.Kind == check.SymType {
				qualified := objId.Name.Name + "_" + fn.Member.Name
				if _, ok := l.knownFuncs[qualified]; ok {
					calleeName = qualified
				} else {
					calleeName = fn.Member.Name
				}
				break
			}
		}
		recv := l.lowerExprV(fn.Object)
		// Method receiver is always a ptr (object reference).
		recvReg := coerce(l.b, recv, "ptr")
		args = append(args, value{reg: recvReg, ty: "ptr"})
		// Try to find a class-qualified overload using the object's
		// type. If the type is unknown we fall through to the flat
		// method name and accept the collision risk.
		if ti, ok := l.cr.TypeOf[fn.Object]; ok && ti != nil {
			if name := check.DisplayName(l.cr, ti); name != "" {
				qualified := name + "_" + fn.Member.Name
				if _, ok := l.knownFuncs[qualified]; ok {
					calleeName = qualified
				} else if base := l.externClassByFields(ti); base != "" {
					if key := fmt.Sprintf("%s_%s#%d", base, fn.Member.Name, len(x.Args)+1); l.knownFuncs[key].mangled != "" {
						calleeName = key
						break
					}
					// An imported or parameterised class (`Parser(Match)`,
					// finding #425): its methods register under the
					// declaring package's class name.
					if i := strings.IndexByte(base, '('); i > 0 {
						base = base[:i]
					}
					qualified = base + "_" + fn.Member.Name
					if _, ok := l.knownFuncs[qualified]; ok {
						calleeName = qualified
					}
				}
			}
		}
		// A yield function's stream lowers to the List it accumulates, so
		// a List operation on it (`gen().distinct()`) calls List's
		// function (finding #672).
		if calleeName == "" && isYieldCall(l.cr, fn.Object) {
			if _, ok := l.knownFuncs["List_"+fn.Member.Name]; ok {
				calleeName = "List_" + fn.Member.Name
			}
		}
		if calleeName == "" {
			if _, ok := l.knownFuncs[fn.Member.Name]; !ok {
				calleeName = l.uniqueExternClassMethod(fn.Member.Name, len(x.Args)+1)
			}
		}
		if calleeName == "" {
			calleeName = fn.Member.Name
		}
	}
	// Finding #241 item B — `mutable` parameters are the in/out loan:
	// the callee receives a pointer to the caller's variable slot, so a
	// rebind inside the callee is written straight back. For each
	// source argument whose resolved user-callee parameter is `mutable`,
	// pass the address of the caller local's slot (the `mutable` local /
	// `mutable` parameter that the §0.3.1 R-00-MUTABLE-15 symmetry check
	// guarantees is there) rather than the loaded value. Such positions
	// are recorded in byRef so the later type-coercion passes skip them
	// (their LLVM type is `ptr`, not the parameter's value type).
	// Finding #499: a method-style call `v.f(...)` of a user function
	// calls the overload the checker picked for v's type. knownFuncs
	// holds one entry per name (the first overload), so register the
	// pick under a per-declaration key.
	if ov := l.cr.MethodOverload[x]; ov != nil && len(args) == 1 {
		if fd, ok := ov.Decl.(*parse.FunctionDecl); ok {
			if e, ok := l.funcByDecl[fd]; ok {
				key := fmt.Sprintf("%s#method@%p", fd.Name.Name, fd)
				l.knownFuncs[key] = e
				calleeName = key
			}
		}
	}
	// R-11-NAMED-1 (finding #498): a method-style call `v.f(y = 1, x = 2)`
	// binds its named arguments by name. The checker reorders the
	// arguments of the calls it resolves; this one it does not, so put
	// them in parameter order here, after the receiver (parameter 1).
	if len(args) == 1 {
		if e, ok := l.knownFuncs[calleeName]; ok && e.overloadDecl != nil {
			check.NormaliseArgs(x, e.overloadDecl, 1)
		}
	}
	calleeMut := l.calleeMutableParams(x)
	calleeTys := l.calleeParamTypes(x)
	byRef := map[int]bool{}
	argBase := len(args) // implicit receiver offset for method calls
	for i, a := range x.Args {
		if i < len(calleeMut) && calleeMut[i] {
			if slot, ok := l.argSlotAddr(a.Value); ok {
				byRef[argBase+i] = true
				args = append(args, slot)
				continue
			}
		}
		if i < len(calleeTys) {
			// A range, String or Iterable object passed as an
			// `Iterable(T)` (finding #1010).
			if v, ok := l.bindIterable(a.Value, calleeTys[i]); ok {
				l.iterTemps = append(l.iterTemps, v.reg)
				args = append(args, v)
				continue
			}
		}
		args = append(args, l.lowerExprV(a.Value))
	}
	l.widenElemArgs(x, args, argBase)

	// Finding #101 — Set / Map merge|intersect|difference type-aware
	// dispatch. The stdlib declares these as body-less generics in
	// collections_set.brava and collections_map.brava; the runtime
	// ships set_merge / set_intersect / set_difference for seq-backed
	// Sets and coll_merge[/_str] for coll-backed Maps. Dispatch keys
	// off the first argument's resolved TypeInfo so the right runtime
	// extern is wired up. Without this arm `merge` lowered to the
	// notImplementedBuiltins panic and `intersect` / `difference`
	// silently dropped to vZero (their stdlib decls are body-less and
	// not in runtimeCalls).
	if v, ok := l.lowerMapMergeResolve(x, calleeName, args); ok {
		return v
	}
	if v, ok := l.lowerSetMapCombiner(x, calleeName, args); ok {
		return v
	}
	// Finding #104 / #148 — collection-membership dispatch. Routes
	// `contains(map, key)` to brava_rt_coll_contains[/_str] and
	// `contains(set, e)` to brava_rt_set_contains; List and other
	// shapes fall through to the existing notImplementedBuiltins
	// panic (separate findings).
	if v, ok := l.probing(func() (value, bool) { return l.lowerCollContains(x, calleeName, args) }); ok {
		return v
	}
	// Finding #156 — Map.keys() / Map.values() view accessors. Without
	// this they fold to a null pointer and the first downstream op
	// segfaults.
	if v, ok := l.lowerCollViews(x, calleeName, args); ok {
		return v
	}
	// Finding #160 — List.prepend (persistent + mutable). Without this
	// it folds to a null pointer and the first downstream op segfaults.
	if v, ok := l.lowerListPrepend(x, calleeName, args); ok {
		return v
	}
	// Finding #238 — List.insert (persistent + mutable). Supersedes the
	// retInfo-gated insert arm of lowerPersistentCollDispatch (which had
	// no mutable path); discriminates by mutability like prepend/append.
	if v, ok := l.lowerListInsert(x, calleeName, args); ok {
		return v
	}
	// Brief 85 — List.sort: in-place stable sort via the intrinsic kernel
	// brava_rt_seq_sort. Without this it folds to vZero.
	if v, ok := l.lowerListSort(x, calleeName, args); ok {
		return v
	}
	// Finding #104 sibling — Map.get function-call form. The
	// subscript form already routes correctly via expr.go's
	// TkCollection arm; the function-call form previously fell into
	// runtimeCalls["get"] = coll_get with no string-key dispatch.
	// Finding #103 (superseded by #104): r_d0a1c4's inline calleeName
	// rewrite for the same dispatch is dropped — #104's helper-pattern
	// form is the canonical implementation.
	if v, ok := l.probing(func() (value, bool) { return l.lowerMapGet(x, calleeName, args) }); ok {
		return v
	}
	// Finding #258 — List `get(s, i)` returns @Element with the 1-based
	// index converted once at this boundary; NONE outside [1, count]. It
	// claims the List shape only after lowerMapGet has claimed the Map
	// shape (a Map get is key-based, a List get is positional). Without
	// this arm a List get fell through to runtimeCalls["get"] = coll_get
	// (the Map accessor) and panicked / off-by-one'd.
	if v, ok := l.lowerListGet(x, calleeName, args); ok {
		return v
	}
	// Finding #258 — List `index_of(s, e)` returns a 1-based @Count (NONE
	// when absent), via the seq_index_of[/_str] runtime search. Without
	// this arm index_of had no lowering and folded to a present box of 0.
	if v, ok := l.probing(func() (value, bool) { return l.lowerListIndexOf(x, calleeName, args) }); ok {
		return v
	}
	// Finding #466 — first_position / last_position (R-17-LIST-12).
	if v, ok := l.lowerListEndPosition(x, calleeName, args); ok {
		return v
	}
	// Finding #116 — Set.add persistent dispatch. Routes `add(s, e)`
	// to brava_rt_set_add when args[0] is TkSet; other shapes (List
	// `add`, mutable-only paths) fall through to the standard
	// dispatch / notImplementedBuiltins chain.
	if v, ok := l.lowerSetAdd(x, calleeName, args); ok {
		return v
	}
	// Finding #117 — Set.remove / Map.remove key-based dispatch. The
	// runtimeCalls["remove"] entry below maps to brava_rt_seq_remove
	// which is index-based; intercept here for TkSet / TkCollection
	// args[0] so List.remove(list, i) keeps the index-based path.
	// Finding #713: remove / take on a Releasable map release / move
	// the value they take out (R-15-WITH-27, R-17-MAP-10).
	if v, ok := l.lowerMapRemoveReleasing(x, calleeName, args); ok {
		return v
	}
	if v, ok := l.lowerMapTake(x, calleeName, args); ok {
		return v
	}
	if v, ok := l.probing(func() (value, bool) { return l.lowerCollRemove(x, calleeName, args) }); ok {
		return v
	}
	// Finding #258 — List `remove(s, i)` is positional with a 1-based
	// index; convert once here and route to seq_remove (in-place, dead
	// source) or seq_remove_persistent (a fresh List). Set/Map remove is
	// key-based and handled by lowerCollRemove above; without this arm a
	// List remove fell through to runtimeCalls["remove"] = seq_remove,
	// which is in-place AND returns the removed value (i64), so a
	// persistent `t = remove(s, i)` bound t to the removed element
	// reinterpreted as a List pointer.
	if v, ok := l.lowerListRemove(x, calleeName, args); ok {
		return v
	}
	// (lowerMapCount dispatch deleted 2026-06-10: lowerCollectionCount
	// at the top of lowerCall claims every collection-family count()
	// via the same argCollectionFamily classifier, so this later
	// intercept could never fire — verified by coverage; finding #118's
	// divide-by-2 lives in lowerCollectionCount.)
	// Finding #141 — persistent-form append on a List. The stdlib
	// declares two append overloads: the persistent
	// `append(s, e) return List(Element)` and the mutable
	// `append(mutable s, e)` void form. runtimeCalls["append"] maps
	// to @brava_rt_seq_append which is the void mutable helper;
	// without this dispatch the persistent-form call site lowers as
	// a void call and the result variable receives an invalid
	// pointer that segfaults on next access. We route to
	// @brava_rt_seq_append_persistent when the call expression's
	// resolved type is non-Bad non-Unit (i.e. the result is being
	// used as a value).
	if v, ok := l.lowerSeqAppendPersistent(x, calleeName, args); ok {
		return v
	}
	// Finding #143 — Map.put persistent overload. The runtimeCalls["put"]
	// entry below maps to brava_rt_coll_put (void, mutable); persistent
	// callers `result = put(m, k, v)` need a returning helper so the
	// assignment captures a real Map pointer rather than the void
	// register. Detect by call-site return type being TkCollection.
	if v, ok := l.lowerCollPutPersistent(x, calleeName, args); ok {
		return v
	}
	// BRIEF 241-4 — clear is value-returning: in-place reset (same handle)
	// when the dead-value pass allows, else a fresh empty seq. Without
	// this dedicated dispatch `clear` routes to the void runtimeCalls
	// entry and a rebind `s = clear(s)` would capture a void register.
	if v, ok := l.lowerMapClearReleasing(x, calleeName, args); ok {
		return v
	}
	if v, ok := l.lowerCollClear(x, calleeName, args); ok {
		return v
	}

	var mangled, retTy string
	// A call the checker resolved to a Collections typing surface
	// (`count` on a List inside package Collections) takes the universe
	// dispatch below, not a same-named function of the package (#759).
	stubPick := false
	if ov := l.cr.Overload[x]; ov != nil {
		if fd, ok := ov.Decl.(*parse.FunctionDecl); ok && universeStub(fd) {
			stubPick = true
		}
	}
	if e, ok := l.knownFuncs[calleeName]; ok && !stubPick {
		if name, meta, ok := e.gatewayIntrinsicBinding(); ok {
			return l.lowerGatewayIntrinsic(name, meta, e.retType, args)
		}
	}
	if e, ok := l.knownFuncs[calleeName]; ok && !stubPick && e.intrinsicName != "" {
		// Stdlib intrinsic reached via the qualified or bare key (e.g.
		// Bits_bit_or for `Bits.bit_or(...)`). Route to the single-
		// instruction emitter; args were lowered above so reuse them
		// after picking the call-site retType (the funcEntry retType
		// is left empty by registerExternDecl for generic Discrete
		// returns).
		retIntr := ""
		if ti, ok := l.cr.TypeOf[x]; ok && ti != nil {
			retIntr = ir.LLVMType(ti)
		}
		if retIntr == "" || retIntr == "ptr" {
			if len(args) > 0 {
				retIntr = args[0].ty
			}
		}
		return l.lowerIntrinsicCallTI(e.intrinsicName, retIntr, l.bitsOperandTI(x), args)
	}
	var ordSubst map[string]*check.TypeInfo
	if e, ok := l.knownFuncs[calleeName]; ok && !stubPick {
		mangled = e.mangled
		retTy = e.retType
		// Finding #400: a generic callee with concrete type arguments
		// calls its monomorphised instance (also reached here from inside
		// a generic body, where the checker records no overload).
		if fd := e.overloadDecl; fd != nil && len(args) == len(x.Args) {
			var argExprs []parse.Expr
			for _, a := range x.Args {
				argExprs = append(argExprs, a.Value)
			}
			if name, subst, ok := l.instantiateCall(fd, mangled, argExprs, x); ok {
				mangled = name
				ordSubst = subst
				if sym := l.symOf(fd); sym != nil && sym.Type != nil && len(sym.Type.Returns) > 0 {
					retTy = instanceRetType(fd, sym.Type.Returns, subst)
					l.noteResultSubst(x, sym.Type.Returns, subst)
				}
			}
		}
	} else if m, rt, ok := l.lowerPersistentCollDispatch(x, calleeName, l.cr.TypeOf[x]); ok {
		// Finding #142 — persistent List/Map ops return a fresh
		// backing structure. The default runtimeCalls dispatch routes
		// these names to the mutable void helpers, which leaves the
		// caller with no valid return value and a downstream segfault
		// on access. Route through the *_persistent helper when the
		// call-site TypeOf shows a non-void collection return.
		mangled = m
		retTy = rt
	} else if rt, ok := runtimeCalls[calleeName]; ok {
		mangled = rt.name
		retTy = rt.ret
	} else if v, ok := l.lowerScalarAbsMinMax(x, calleeName, args); ok {
		return v
	} else if notImplementedBuiltins[calleeName] {
		// No form of the builtin takes these arguments: a compile-time
		// error, never a program that panics because the compiler has
		// no lowering (finding #1161).
		l.errorf("call to %q: no form of the builtin takes these arguments (%s)",
			calleeName, l.argShapes(x))
		return vZero
	} else if e, ok := l.foreignInstanceCallee(x); ok {
		mangled = e.mangled
		retTy = e.retType
	} else if fd := l.foreignIntrinsicCallee(x); fd != nil {
		// a private intrinsic-bound function of the consumed package
		// whose code is lowered here (Parse's as_typed in an instance)
		return l.lowerIntrinsicCallTI(fd.IntrinsicName, l.intrinsicRetType(x, args), l.bitsOperandTI(x), args)
	} else {
		l.errorf("lowerCall: unknown function %q", calleeName)
		return vZero
	}
	// Coerce arguments to match expected parameter types when available.
	if e, ok := l.knownFuncs[calleeName]; ok && e.overloadDecl != nil {
		if sym := l.cr.Symbols[e.overloadDecl]; sym != nil && sym.Type != nil {
			// Compute the source-arg index for each lowered arg by
			// subtracting any prepended implicit receiver (method
			// calls add the receiver as args[0]).
			argOffset := len(args) - len(x.Args)
			if argOffset < 0 {
				argOffset = 0
			}
			for i := range args {
				if byRef[i] {
					// In/out loan position: the arg is the caller's
					// slot pointer; the value-type coercion below would
					// wrongly ptrtoint it. Leave it as `ptr`.
					continue
				}
				if i < len(sym.Type.Params) && sym.Type.Params[i] != nil && sym.Type.Params[i].Kind != check.TkBad {
					// Finding #60: union upcast before generic
					// coerce, so the wrapped ptr matches the
					// declared parameter type rather than
					// double-coercing the scalar.
					if sym.Type.Params[i].Kind == check.TkUnion {
						srcIdx := i - argOffset
						if srcIdx >= 0 && srcIdx < len(x.Args) {
							if w, ok := l.maybeWrapInVariant(
								args[i], x.Args[srcIdx].Value,
								sym.Type.Params[i]); ok {
								args[i] = w
								continue
							}
						}
					}
					// Finding #506: passing to or from an unsigned
					// 64-bit word parameter is a binding checked by
					// each side's reading (a word past 2**63 does not
					// fit an Integral parameter's signed storage).
					if srcIdx := i - argOffset; ordSubst == nil && srcIdx >= 0 && srcIdx < len(x.Args) {
						l.emitWordBindCheck(sym.Type.Params[i], args[i], x.Args[srcIdx].Value, "RangeOverflow")
					}
					if srcIdx := i - argOffset; srcIdx >= 0 && srcIdx < len(x.Args) && check.IsIntegralCourier(sym.Type.Params[i]) && args[i].ty != "i128" && isIntType(args[i].ty) {
						args[i] = l.wideValue(args[i], x.Args[srcIdx].Value) // finding #563
					}
					expected := ir.LLVMType(sym.Type.Params[i])
					if ordSubst != nil {
						expected = ir.LLVMType(substTypeParams(sym.Type.Params[i], ordSubst))
					}
					if expected != args[i].ty {
						args[i] = value{reg: coerce(l.b, args[i], expected), ty: expected}
					}
				}
			}
		}
	}
	// An imported callee's Integral parameters (finding #563): widen into a
	// 128-bit one, range-check into a 64-bit one.
	if e, ok := l.knownFuncs[calleeName]; ok && e.overloadDecl != nil && l.cr.Symbols[e.overloadDecl] == nil {
		if xs := l.symOf(e.overloadDecl); xs != nil && xs.Type != nil {
			l.adaptIntegralArgs(x, args, byRef, xs.Type.Params)
		}
	}
	// Coerce arguments for runtime calls using the declared extern signature.
	// Gate on the mangled name's presence in runtimeExterns so the
	// persistent-collection dispatch above (which routes through a name
	// not in runtimeCalls) coerces args the same way the standard
	// runtimeCalls entries do.
	if paramTypes := externParamTypes(mangled); len(paramTypes) > 0 {
		for i := range args {
			if byRef[i] {
				continue
			}
			if i < len(paramTypes) && paramTypes[i] != args[i].ty {
				args[i] = value{reg: coerce(l.b, args[i], paramTypes[i]), ty: paramTypes[i]}
			}
		}
	}
	var parts []string
	for _, a := range args {
		parts = append(parts, fmt.Sprintf("%s %s", a.ty, a.reg))
	}
	if r, ok := l.inlineAccessorCall(mangled, args); ok {
		// a read (or write) of a layout the compiler builds: inline
		// (rt_accessors.go), never the runtime's call
		if r == "" {
			return value{reg: "void", ty: "void"}
		}
		if mangled == "@brava_rt_seq_first" || mangled == "@brava_rt_seq_last" {
			return l.seqEndValue(x, r)
		}
		return value{reg: r, ty: retTy}
	}
	if retTy == "void" {
		if mangled == "@brava_rt_seq_append" && len(args) == 2 {
			if l.emitTypedSeqVoid("seq_append", l.listElemOfArg(x), "ptr "+args[0].reg, "i64 "+args[1].reg) {
				return value{reg: "void", ty: "void"}
			}
		}
		l.emitRTCall("void %s(%s)", mangled, strings.Join(parts, ", "))
		return value{reg: "void", ty: "void"}
	}
	if mangled == "@brava_rt_seq_reverse" && len(args) == 1 {
		if tr, ok := l.emitTypedSeqPtr("seq_reverse", l.listElemOfArg(x), "ptr "+args[0].reg); ok {
			return value{reg: tr, ty: "ptr"}
		}
	}
	r := l.b.FreshReg()
	l.emitRTCallAssign(r, "%s %s(%s)", retTy, mangled, strings.Join(parts, ", "))
	return value{reg: r, ty: retTy}
}

// seqEndValue is the value of `first(xs)` / `last(xs)` whose slot word r
// was read: a boxed or optional element is decoded from its slot.
func (l *lowerer) seqEndValue(x *parse.CallExpr, r string) value {
	retTy := "i64"
	{
		var recvs []parse.Expr
		if me, ok := x.Func.(*parse.MemberExpr); ok {
			recvs = append(recvs, me.Object)
		}
		if len(x.Args) > 0 {
			recvs = append(recvs, x.Args[0].Value)
		}
		for _, recv := range recvs {
			if _, et := l.receiverElemInfo(recv); et != nil {
				if isBoxedElem(et) {
					return l.unboxWide(r, et) // the slot holds the box (finding #782)
				}
				if isOptElem(et) {
					// The slot holds the option's box (finding #1005; FX7
					// sweep: the box's address was the value).
					return slotDecode(l.b, r, ir.LLVMType(et))
				}
				break
			}
		}
	}
	return value{reg: r, ty: retTy}
}

// calleeMutableParams returns the per-position `mutable` mask of a
// bare-identifier USER callee — the only callees that take the §0.3.1
// in/out loan (finding #241 item B). It mirrors the checker's `userFn`
// gate (calleeParams in rule_mutable_discipline.go): the resolved
// FunctionDecl must be a key in cr.Symbols, i.e. defined in this
// compilation unit. Imported stdlib collection ops (`append(mutable s,
// e)`, …) are NOT in cr.Symbols, so they return a nil mask and keep the
// by-value handle calling convention their runtime helpers expect.
//
// The mask is read from the overload the checker picked
// (cr.Overload[call]), not from the first declaration the callee name
// resolves to: two overloads may differ in which parameter is `mutable`.
// A method-style call `v.f(args)` uses cr.MethodOverload[call] (#499);
// its receiver is parameter 1, so the mask covers call.Args = parameters
// 2.. and is shifted by one. Returns nil for qualified callees and
// anything unresolved.
// takesMutableSlots reports a callee that takes each `mutable` parameter
// as the caller's slot address (the in/out loan): a function of this
// unit, or a bodied Brava function of a used package (PriorityQueue's
// dequeue, finding #580). A runtime-served signature (bodyless,
// intrinsic, external) keeps the by-value handle convention.
func (l *lowerer) takesMutableSlots(fd *parse.FunctionDecl) bool {
	if _, own := l.cr.Symbols[fd]; own {
		return true
	}
	return (fd.Body != nil || fd.Interface) && fd.IntrinsicName == "" && !fd.IsExternal
}

func (l *lowerer) calleeMutableParams(call *parse.CallExpr) []bool {
	var sym *check.Symbol
	skip := 0
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		if ov := l.cr.Overload[call]; ov != nil {
			sym = ov
		} else if s, ok := l.cr.Refs[fn]; ok {
			sym = s
		}
	default:
		if ov := l.cr.MethodOverload[call]; ov != nil {
			sym = ov
			skip = 1
		}
	}
	if sym == nil {
		return nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd == nil {
		// A universe stub bound to a consumed class's own function by
		// its first argument (`dequeue(mutable q)` on a PriorityQueue,
		// finding #580).
		if id, isIdent := call.Func.(*parse.IdentExpr); isIdent && len(call.Args) > 0 {
			if key := l.externClassFuncForArg(id.Name.Name, call.Args[0].Value, len(call.Args)); key != "" {
				if e, found := l.knownFuncs[key]; found && e.overloadDecl != nil {
					fd, ok = e.overloadDecl, true
				}
			}
		}
	}
	if !ok || fd == nil || len(fd.Params) < skip {
		return nil
	}
	if !l.takesMutableSlots(fd) {
		return nil
	}
	mut := make([]bool, len(fd.Params)-skip)
	for i := range mut {
		mut[i] = fd.Params[i+skip].Mutable
	}
	return mut
}

// calleeParamTypes returns the parameter types of the function call
// resolves to (after a method call's receiver), or nil.
func (l *lowerer) calleeParamTypes(call *parse.CallExpr) []*check.TypeInfo {
	var sym *check.Symbol
	skip := 0
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		if ov := l.cr.Overload[call]; ov != nil {
			sym = ov
		} else if s, ok := l.cr.Refs[fn]; ok {
			sym = s
		}
	default:
		if ov := l.cr.MethodOverload[call]; ov != nil {
			sym = ov
			skip = 1
		}
	}
	if sym == nil || sym.Kind != check.SymFunction || sym.Type == nil || sym.Type.Kind != check.TkFunc || len(sym.Type.Params) < skip {
		return nil
	}
	return sym.Type.Params[skip:]
}

// argSlotAddr returns the address (a `ptr` value) of the caller variable
// slot named by e, when e is a slot-backed `mutable` local or `mutable`
// parameter. This is the pointer handed to a `mutable` parameter for the
// in/out loan. Returns (_, false) when e is not such a binding.
func (l *lowerer) argSlotAddr(e parse.Expr) (value, bool) {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return value{}, false
	}
	sym, ok := l.cr.Refs[id]
	if !ok || sym == nil {
		return value{}, false
	}
	if ms, ok := l.mutSlots[sym.Name]; ok {
		return value{reg: ms.reg, ty: "ptr"}, true
	}
	return value{}, false
}

// lowerPersistentCollDispatch maps the persistent forms of the
// collection builtins (`insert`, currently) to their `_persistent`
// runtime helpers. The persistent form is identified by the call's
// result TypeInfo carrying a collection kind (TkSequence / TkSet /
// TkCollection / TkClass): the mutable form has no return type so
// cr.TypeOf[x] is nil or TkUnit. Returns (mangled, retType, true)
// when the persistent form fires; (_, _, false) when the call should
// fall through to the standard runtimeCalls / knownFuncs dispatch.
//
// Finding #142 owns the `insert` arm. Sibling persistent ops landed
// independently: #141 (append) via lowerSeqAppendPersistent and #143
// (put) via lowerCollPutPersistent, both as standalone pre-dispatch
// helpers earlier in lowerCallOrdinary rather than additional arms
// of this switch.
func (l *lowerer) lowerPersistentCollDispatch(x *parse.CallExpr, calleeName string, retInfo *check.TypeInfo) (string, string, bool) {
	if retInfo == nil {
		return "", "", false
	}
	// The persistent forms of `append`, `insert`, and `put` (the
	// targets of findings #141 / #142 / #143) are defined inside
	// Brava's Collections classes (List(Element) / Map(Key,Value) /
	// Set(Element)). Universe-singleton singletons for List/Map/Set
	// have Kind TkSequence / TkCollection / TkSet; a parametric
	// instantiation like `List(Score)` resolves at the call site as
	// TkClass. Accept both so the dispatch covers the stdlib's
	// class-declared parametric shape and any future universe-only
	// shortcut. The calleeName check is what bounds misfire risk —
	// `insert` / `append` / `put` are not universe-bound builtin
	// names and any user-defined function by those names returning
	// a class type would have to be deliberately shaped like the
	// Collections operations to be miscompiled.
	switch retInfo.Kind {
	case check.TkSequence, check.TkSet, check.TkCollection, check.TkClass:
	default:
		return "", "", false
	}
	// insert is now handled earlier by lowerListInsert (finding #238),
	// which also covers the mutable in-place form and does not depend on
	// the call's resolved return type (a universe-bound stub leaves it
	// TkBad). No persistent collection op is dispatched here at present.
	return "", "", false
}

// runtimeCalls maps Brava's built-in names to their runtime extern.
// These are the calls the lowerer synthesises when a user function of
// the same name is not in scope. Each entry records the LLVM mangled
// name and return type so the caller can type the result correctly.
var runtimeCalls = map[string]struct{ name, ret string }{
	// Console I/O is the Io package's (lowerIoCall).
	// Finding #43 M6b — Panic.suppressed_count(info) returns the
	// length of info.suppressed. Reads info+32 → List(PanicInfo)
	// ptr (null treated as 0) → brava_rt_seq_length. The list is
	// populated by brava_rt_panic_record_suppressed in WithStmt's
	// release-on-unwind dispatch (§15.4.4 point 3).
	"suppressed_count": {name: "@brava_rt_panic_suppressed_count", ret: "i64"},
	// Conversions
	"int_to_string":  {name: "@brava_rt_int_to_string", ret: "ptr"},
	"bool_to_string": {name: "@brava_rt_bool_to_string", ret: "ptr"},
	"hex_to_string":  {name: "@brava_rt_hex_to_string", ret: "ptr"},
	"real_to_string": {name: "@brava_rt_real_to_string", ret: "ptr"},
	// List operations
	"seq_new":    {name: "@brava_rt_seq_new_raw", ret: "ptr"},
	"seq_append": {name: "@brava_rt_seq_append", ret: "void"},
	"seq_at":     {name: "@brava_rt_seq_at", ret: "i64"},
	"seq_set":    {name: "@brava_rt_seq_set", ret: "void"},
	"seq_length": {name: "@brava_rt_seq_length", ret: "i64"},
	// Finding #159 — mutable clear() on List / Set / Map (all seq-backed)
	// resets the element count to 0 in place.
	"clear": {name: "@brava_rt_seq_clear", ret: "void"},
	// Map primitives (legacy names)
	"append":   {name: "@brava_rt_seq_append", ret: "void"},
	"length":   {name: "@brava_rt_seq_length", ret: "i64"},
	"count":    {name: "@brava_rt_seq_length", ret: "i64"},
	"size":     {name: "@brava_rt_seq_length", ret: "i64"},
	"coll_put": {name: "@brava_rt_coll_put", ret: "void"},
	"coll_get": {name: "@brava_rt_coll_get", ret: "i64"},
	"put":      {name: "@brava_rt_coll_put", ret: "void"},
	"get":      {name: "@brava_rt_coll_get", ret: "i64"},
	// first/last on Lists: the runtime checks the stdlib
	// `require count(s) >= 1` (AssertError, R-17-LIST-2) and returns
	// the first / last slot.
	"first": {name: "@brava_rt_seq_first", ret: "i64"},
	"last":  {name: "@brava_rt_seq_last", ret: "i64"},
	// Finding #47 M9 — reverse on a List(T) returns a fresh List
	// holding the same slot values in reverse order. Defined in
	// runtime/sequences.brava.
	"reverse": {name: "@brava_rt_seq_reverse", ret: "ptr"},
	// Omnibus stage A2 — remove(xs, i) on a List panics
	// IndexOutOfRange if i is out of bounds; otherwise shifts
	// subsequent elements down and returns the removed value.
	"remove": {name: "@brava_rt_seq_remove", ret: "i64"},
	// Memory
	"alloc": {name: "@brava_rt_alloc", ret: "ptr"},
	"free":  {name: "@brava_rt_free", ret: "void"},
}

// notImplementedBuiltins lists universe builtins whose every lowered form
// is dispatched earlier (collection shapes, scalar abs / min / max,
// position operations, callback respond, the Query aggregates of a free
// `max(xs)`). A call that reaches the end of the dispatch with one of
// these names has argument shapes no form takes: it is a compile-time
// error (finding #1161), never a program that panics "not yet
// implemented" at run time.
var notImplementedBuiltins = map[string]bool{
	"contains": true,
	"abs":      true,
	"min":      true,
	"max":      true,
	"empty":    true,
	"pop":      true,
	"respond":  true, // phase 4: request-response callback reply
}

// externClassFuncKey returns the `<Class>_<fn>` knownFuncs key of a public
// function of a public class of the imported package pkg, for the
// package-qualified call `Pkg.fn(...)` (R-07-STRUCT-8, R-12-COLL-1), or "".
func (l *lowerer) externClassFuncKey(pkg, fn string) string {
	for _, ext := range l.externs {
		if ext.Pkg == nil || ext.Pkg.Name != pkg {
			continue
		}
		for _, e := range ext.Pkg.Public {
			cd, ok := e.Decl.(*parse.ClassDecl)
			if !ok {
				continue
			}
			key := cd.Name.Name + "_" + fn
			if _, ok := l.knownFuncs[key]; ok {
				return key
			}
		}
	}
	return ""
}

// instanceRetType is the LLVM result type of a generic instance: a yield
// function returns the List it accumulates, any other its substituted
// result type.
func instanceRetType(fd *parse.FunctionDecl, rets []*check.TypeInfo, subst map[string]*check.TypeInfo) string {
	if functionYields(fd) {
		return "ptr"
	}
	if len(rets) > 1 {
		inst := make([]*check.TypeInfo, len(rets))
		for i, r := range rets {
			inst[i] = substTypeParams(r, subst)
		}
		return ir.LLVMType(resultsType(inst))
	}
	return ir.LLVMType(substTypeParams(rets[0], subst))
}

// foreignInstanceCallee registers, on demand, a function of the consumed
// package whose generic instance is being lowered in this module (l.cr is
// then that package's CheckResult): a private helper or a constructor the
// instance body calls (PriorityQueue's precedes / new_PriorityQueue,
// finding #580). The package's own .obj defines it; a generic one with a
// type argument that is not word-ordered gets an instance of its own.
func (l *lowerer) foreignInstanceCallee(x *parse.CallExpr) (funcEntry, bool) {
	if l.instSubst == nil {
		return funcEntry{}, false
	}
	var ext *ExternPkg
	for i := range l.externs {
		if l.externs[i].CR == l.cr {
			ext = &l.externs[i]
			break
		}
	}
	if ext == nil {
		return funcEntry{}, false
	}
	var sym *check.Symbol
	if ov := l.cr.Overload[x]; ov != nil {
		sym = ov
	} else if id, ok := x.Func.(*parse.IdentExpr); ok {
		sym = l.cr.Refs[id]
	}
	if sym == nil {
		return funcEntry{}, false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.Body == nil || fd.IntrinsicName != "" {
		return funcEntry{}, false
	}
	e, ok := l.foreignFnEntry(*ext, fd)
	if !ok {
		return funcEntry{}, false
	}
	return l.foreignInstanceOf(e, fd, x), true
}

// foreignFnEntry is the funcByDecl entry of fd, a bodied function of the
// consumed package ext whose code is being lowered in this module (a
// generic instance, a constant's initialiser), registered and declared on
// demand under the symbol the package's own lowering emits.
func (l *lowerer) foreignFnEntry(ext ExternPkg, fd *parse.FunctionDecl) (funcEntry, bool) {
	if e, ok := l.funcByDecl[fd]; ok {
		return e, true
	}
	mangled := l.externMangledFor(ext, fd)
	if mangled == "" {
		return funcEntry{}, false
	}
	retType := ir.LLVMType(returnType(l.cr, fd))
	if len(fd.Returns) == 0 {
		retType = "void"
	}
	e := funcEntry{mangled: mangled, retType: retType, overloadDecl: fd}
	l.funcByDecl[fd] = e
	l.declareForeignFn(fd, e)
	return e, true
}

// foreignIntrinsicCallee is the intrinsic-bound function a call names in a
// consumed package's code lowered here, or nil.
func (l *lowerer) foreignIntrinsicCallee(x *parse.CallExpr) *parse.FunctionDecl {
	if l.foreignExtern() == nil {
		return nil
	}
	sym := l.cr.Overload[x]
	if sym == nil {
		if id, ok := x.Func.(*parse.IdentExpr); ok {
			sym = l.cr.Refs[id]
		}
	}
	if sym == nil {
		return nil
	}
	if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd.IntrinsicName != "" {
		return fd
	}
	return nil
}

// foreignExtern is the consumed package whose code is being lowered in
// this module (l.cr is its CheckResult), or nil.
func (l *lowerer) foreignExtern() *ExternPkg {
	if l.foreignInstCR == nil || l.foreignInstCR != l.cr {
		return nil
	}
	for i := range l.externs {
		if l.externs[i].CR == l.cr {
			return &l.externs[i]
		}
	}
	return nil
}

// declareForeignFn declares the consumed-package function fd under e's
// symbol when a generic instance lowered here calls it and the module
// neither defines nor declares that symbol.
func (l *lowerer) declareForeignFn(fd *parse.FunctionDecl, e funcEntry) {
	if l.foreignInstCR == nil || e.intrinsicName != "" || l.cr.Symbols[fd] == nil || l.declaredExterns[e.mangled] {
		return
	}
	for _, f := range l.b.Mod.Funcs {
		if f.Name == e.mangled {
			return
		}
	}
	var paramTypes []string
	if fs := l.cr.Symbols[fd]; fs != nil && fs.Type != nil {
		for _, pt := range fs.Type.Params {
			paramTypes = append(paramTypes, ir.LLVMType(pt))
		}
	}
	l.addExtern(e.retType + " " + e.mangled + "(" + strings.Join(paramTypes, ", ") + ")")
	l.declaredExterns[e.mangled] = true
}

// foreignInstanceOf is e, or the instance of the generic fd this call
// needs (instantiateCall).
func (l *lowerer) foreignInstanceOf(e funcEntry, fd *parse.FunctionDecl, x *parse.CallExpr) funcEntry {
	var argExprs []parse.Expr
	for _, a := range x.Args {
		argExprs = append(argExprs, a.Value)
	}
	if name, subst, ok := l.instantiateCall(fd, e.mangled, argExprs, x); ok {
		e.mangled = name
		if sym := l.symOf(fd); sym != nil && sym.Type != nil && len(sym.Type.Returns) > 0 {
			e.retType = instanceRetType(fd, sym.Type.Returns, subst)
			l.noteResultSubst(x, sym.Type.Returns, subst)
		}
	}
	return e
}

// adaptIntegralArgs brings each argument bound to an imported callee's
// `Integral` parameter to that parameter's storage (finding #563): widened
// into one carried at 128 bits (check.IsIntegralCourier), range-checked
// and truncated into a 64-bit one. A method call's receiver is args[0]
// ahead of x.Args.
func (l *lowerer) adaptIntegralArgs(x *parse.CallExpr, args []value, byRef map[int]bool, params []*check.TypeInfo) {
	off := len(args) - len(x.Args)
	if off < 0 {
		off = 0
	}
	for i := range args {
		src := i - off
		if i >= len(params) || params[i] == nil || src < 0 || src >= len(x.Args) || byRef[i] {
			continue
		}
		switch p := params[i]; {
		case check.IsIntegralCourier(p) && args[i].ty != "i128" && isIntType(args[i].ty):
			args[i] = l.wideValue(args[i], x.Args[src].Value)
		case args[i].ty == "i128" && p.Kind == check.TkIntegral && !check.IsWide(p):
			args[i] = l.toBindStorage(args[i], x.Args[src].Value, p)
		}
	}
}

// hoistArgsInSourceOrder evaluates a call's arguments in source order
// (R-11-ARGORDER-1, finding #1308) when the checker reordered them into
// parameter order (CallExpr.ArgSource). It lowers each non-trivial
// argument, in the order written, to an exprOverride value that the
// ordinary parameter-order binding then reads; a trivial argument (a
// name or literal) has no effect and cannot panic, so its position is
// unobservable. The returned func removes the overrides.
func (l *lowerer) hoistArgsInSourceOrder(x *parse.CallExpr) func() {
	noop := func() {}
	if len(x.ArgSource) != len(x.Args) || len(x.Args) < 2 {
		return noop
	}
	var order []int // indices of Args whose evaluation order is observable
	for k, a := range x.Args {
		if a.Mutable || a.From || a.KeyExpr != nil || trivialArg(a.Value) {
			continue
		}
		if ti := l.cr.TypeOf[a.Value]; ti == nil || ti.Kind == check.TkRange {
			continue
		}
		order = append(order, k)
	}
	if len(order) < 2 {
		return noop
	}
	sort.SliceStable(order, func(i, j int) bool { return x.ArgSource[order[i]] < x.ArgSource[order[j]] })
	inParamOrder := true
	for i := 1; i < len(order); i++ {
		if order[i] < order[i-1] {
			inParamOrder = false
		}
	}
	if inParamOrder {
		return noop // source order and parameter order agree
	}
	if l.exprOverride == nil {
		l.exprOverride = make(map[parse.Expr]value)
	}
	var set []parse.Expr
	for _, k := range order {
		e := x.Args[k].Value
		if _, pre := l.exprOverride[e]; pre {
			continue
		}
		v := l.lowerExprV(e)
		l.exprOverride[e] = v
		set = append(set, e)
	}
	return func() {
		for _, e := range set {
			delete(l.exprOverride, e)
		}
	}
}

// trivialArg reports an argument that has no effect and cannot panic:
// a literal, a name, or a field of a name.
func trivialArg(e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IdentExpr, *parse.IntLiteral, *parse.RealLiteral, *parse.StringLiteral, *parse.CharLiteral:
		return true
	case *parse.MemberExpr:
		_, ok := x.Object.(*parse.IdentExpr)
		return ok
	}
	return false
}
