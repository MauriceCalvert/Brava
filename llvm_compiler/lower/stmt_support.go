package lower

import (
	"bravac/lower/facts"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
	"bravac/scan"
)

// stmt_support.go — the helpers the statement lowering shared with the
// expression lowering and the OIR emitter: range checks of a binding, the
// compound operators, a declared type, a typed panic's raise, the
// iterator protocol's callee, a union subject's cases. The statement
// lowering itself is deleted (docs/implement/rc_migration_plan.md P11): every function
// body is emitted from its OIR (oir_auto.go).

// asI1 coerces a value to an i1 suitable for a conditional branch. i1
// values are passed through; anything else is compared against zero.
func asI1(b *ir.Builder, v value) string {
	if v.ty == "i1" {
		return v.reg
	}
	r := b.FreshReg()
	if v.ty == "ptr" {
		b.Emit("%s = icmp ne ptr %s, null", r, v.reg)
	} else {
		b.Emit("%s = icmp ne %s %s, 0", r, v.ty, v.reg)
	}
	return r
}

// splitAggregate is the element types of the LLVM literal struct type ty
// (`{i1, {i1, i64}, ptr}`: i1, {i1, i64}, ptr); nil for any other type.
func splitAggregate(ty string) []string {
	if !strings.HasPrefix(ty, "{") || !strings.HasSuffix(ty, "}") {
		return nil
	}
	if strings.TrimSpace(ty[1:len(ty)-1]) == "" {
		return []string{} // `{}`: an aggregate of no members (a fieldless object)
	}
	var out []string
	depth, start := 0, 1
	for i := 1; i < len(ty)-1; i++ {
		switch ty[i] {
		case '{', '[', '<':
			depth++
		case '}', ']', '>':
			depth--
		case ',':
			if depth == 0 {
				out = append(out, strings.TrimSpace(ty[start:i]))
				start = i + 1
			}
		}
	}
	return append(out, strings.TrimSpace(ty[start:len(ty)-1]))
}

// resolveDeclType maps an AST TypeExpr to a TypeInfo by name lookup
// against the CheckResult's Symbol table. Used by maybeWrapAsVariant
// to recover the declared type at lowering time when the resolver
// hasn't stored a Symbol for the declaration (function-body
// TypedVarDecls — resolve.go:1041-1046). Returns nil when the type
// expression isn't a single NamedType or no matching SymType is
// registered.
func (l *lowerer) resolveDeclType(t parse.TypeExpr) *check.TypeInfo {
	if l.instSubst == nil && t != nil {
		// The checker's type of the written type expression, when it
		// recorded one (an `@Range(Small)`, an imported name; FX14).
		if ti := l.cr.TypeOf[t]; ti != nil && ti.Kind != check.TkBad {
			return ti
		}
	}
	nt, ok := t.(*parse.NamedType)
	if !ok || len(nt.Name) != 1 {
		return nil
	}
	// Finding #400: inside a generic instance a type parameter names its
	// concrete type argument.
	if c, ok := l.instSubst[nt.Name[0].Name]; ok {
		return c
	}
	for _, sym := range l.cr.Symbols {
		if sym != nil && sym.Kind == check.SymType && sym.Name == nt.Name[0].Name &&
			sym.Type != nil {
			return sym.Type
		}
	}
	if ti, ok := check.BuiltinTypes()[nt.Name[0].Name]; ok {
		return ti
	}
	// A type a `use` makes visible (Bits.Word64 written `Word64`): any
	// scope resolves it, names never being shadowed (FX14: `@Word64`
	// resolved to nothing and its local became a raw pointer, so a
	// present 0 read as NONE).
	for _, sc := range l.cr.Scopes {
		if sc == nil {
			continue
		}
		if sym := sc.Lookup(nt.Name[0].Name); sym != nil && sym.Kind == check.SymType && sym.Type != nil {
			return sym.Type
		}
	}
	return nil
}

// compoundArithOp maps a compound-assignment token to the corresponding
// arithmetic operator token, for use with emitOverflowArith. Returns 0
// for operators that don't use overflow intrinsics (div, mod, power).
func compoundArithOp(op scan.TokenKind) scan.TokenKind {
	switch op {
	case scan.PLUS_EQ:
		return scan.PLUS
	case scan.MINUS_EQ:
		return scan.MINUS
	case scan.STAR_EQ:
		return scan.STAR
	}
	return 0
}

// compoundOp maps a compound-assignment token to the LLVM integer
// arithmetic instruction mnemonic.
func compoundOp(op scan.TokenKind) string {
	switch op {
	case scan.PLUS_EQ:
		return "add"
	case scan.MINUS_EQ:
		return "sub"
	case scan.STAR_EQ:
		return "mul"
	case scan.SLASH_EQ:
		return "sdiv"
	case scan.BAND_EQ:
		return "and"
	case scan.BOR_EQ:
		return "or"
	case scan.BXOR_EQ:
		return "xor"
	}
	return "add"
}

// compoundFloatOp maps a compound-assignment token to the LLVM
// floating-point arithmetic mnemonic. Used when the assignment
// target is a Real / digits-N slot (lowered as `double`).
func compoundFloatOp(op scan.TokenKind) string {
	switch op {
	case scan.PLUS_EQ:
		return "fadd"
	case scan.MINUS_EQ:
		return "fsub"
	case scan.STAR_EQ:
		return "fmul"
	case scan.SLASH_EQ:
		return "fdiv"
	}
	return "fadd"
}

// boundsOf returns the inclusive bounds a bounded integer type must be
// range-checked against, or ok=false when it carries none. A range
// subtype uses its declared bounds; Byte is the built-in 0..255. The
// same shape extends to any future fixed-width integer (e.g. a uint16
// subrange): the check is on the logical bounds at word width, so the
// storage width never enters here.
func boundsOf(ti *check.TypeInfo) (lo, hi int64, ok bool) {
	if ti == nil {
		return 0, 0, false
	}
	switch ti.Kind {
	case check.TkRange:
		if ti.BoundsUnresolved() {
			return 0, 0, false
		}
		return ti.Low, ti.High, true
	case check.TkByte:
		return 0, 255, true
	case check.TkEnum:
		// Finding #417: an enumeration subset admits only its ordinal
		// window; `Weekday(d)` and bindings check against it.
		if ti.EnumSubset {
			return ti.Low, ti.High, true
		}
	case check.TkChar:
		// A glyph subset of CodePoint (#431): its first and last members.
		if ti.CharSubset {
			return ti.Low, ti.High, true
		}
	case check.TkBoolean:
		// Finding #427: `Boolean(x)` is an explicit conversion like any
		// other — an out-of-0..1 source must panic ConversionOverflow,
		// not truncate silently.
		return 0, 1, true
	}
	return 0, 0, false
}

// emitBoundCheck panics panicKind when the i64 value val is outside
// [lo, hi].
func (l *lowerer) emitBoundCheck(val string, lo, hi int64, panicKind string) {
	tooLow := l.b.FreshReg()
	tooHigh := l.b.FreshReg()
	outOfRange := l.b.FreshReg()
	okL := l.b.FreshLabel("range_ok")
	failL := l.b.FreshLabel("range_fail")
	l.b.Emit("%s = icmp slt i64 %s, %d", tooLow, val, lo)
	l.b.Emit("%s = icmp sgt i64 %s, %d", tooHigh, val, hi)
	l.b.Emit("%s = or i1 %s, %s", outOfRange, tooLow, tooHigh)
	l.checkBranch(facts.CheckRange, outOfRange, false, okL, failL, panicWith(panicKind))
	l.b.StartBlock(okL)
}

// (emitRangeCheck / emitRangeCheckNamed deleted 2026-06-10: no callers —
// every live path narrows through emitNarrowCheck below or emitBoundCheck
// directly.)

// emitNarrowCheck range-checks a value that is about to be narrowed to a
// bounded integer slot (Byte, a range subtype, or any future fixed-width
// integer) and panics RangeOverflow when it is out of bounds. The check
// runs at word width (i64): a storage-width value (e.g. an i8 Byte) is
// widened first — sign-aware on the declared lower bound — so the
// overflow cannot be lost to the truncation that follows. This is the
// narrowing guard R-02-ARITH-4 requires "at the storage site"; the
// word-width arithmetic that produced v is itself unchecked, so a
// legitimate intermediate that overshoots (`(a+a)-a`) does not spuriously
// panic — only the value committed to storage is checked. No-op for
// non-bounded or non-integer types (#305).
func (l *lowerer) emitNarrowCheck(ti *check.TypeInfo, v value) {
	l.emitNarrowCheckFrom(ti, v, nil)
}

// emitNarrowCheckFrom is emitNarrowCheck for the value of the expression
// src (nil when unknown): a binding to or from an unsigned 64-bit word
// type checks the value by its own reading (finding #506).
func (l *lowerer) emitNarrowCheckFrom(ti *check.TypeInfo, v value, src parse.Expr) {
	if l.emitWordBindCheck(ti, v, src, "RangeOverflow") {
		return
	}
	// Delta (i128 fixed-point) binding: check the scaled value against
	// the declared bounds. Sibling of the integer arm below — with the
	// per-operation M5 arithmetic checks removed (R-02-ARITH-5: only
	// the bound value is checked), the binding is where an
	// out-of-range delta result panics RangeOverflow.
	if ti != nil && ti.Kind == check.TkDecimal && v.ty == "i128" {
		l.emitDeltaRangeCheck(v.reg, ti)
		return
	}
	lo, hi, ok := boundsOf(ti)
	if !ok || !isIntType(v.ty) {
		return
	}
	val := v.reg
	if v.ty != "i64" {
		ext := "zext"
		if lo < 0 {
			ext = "sext"
		}
		// A narrow value whose whole extended domain lies inside lo..hi
		// cannot fail (an i8 Byte returned as a Byte): emit no check.
		if w := intWidth(v.ty); w > 0 && w < 64 {
			dlo, dhi := int64(0), int64(1)<<uint(w)-1
			if ext == "sext" {
				dlo, dhi = -(int64(1) << uint(w-1)), int64(1)<<uint(w-1)-1
			}
			if lo <= dlo && dhi <= hi {
				return
			}
		}
		r := l.b.FreshReg()
		l.b.Emit("%s = %s %s %s to i64", r, ext, v.ty, v.reg)
		val = r
	}
	l.emitBoundCheck(val, lo, hi, "RangeOverflow")
}

// destructureDeclSym returns the local a typed destructuring target
// declares (resolve.go binds it with Decl = st).
func (l *lowerer) destructureDeclSym(st *parse.DestructureStmt, name string) *check.Symbol {
	return l.declSymOf(st, name)
}

// declSymOf returns the local named name whose declaring node is decl: a
// destructuring, or the `with` that binds several results.
func (l *lowerer) declSymOf(decl parse.Node, name string) *check.Symbol {
	for _, sc := range l.cr.Scopes {
		for _, sym := range sc.Symbols[name] {
			if sym.Decl == decl {
				return sym
			}
		}
	}
	return nil
}

// raiseTyped raises the panic statement st of a non-String payload, its
// value payload: the payload's bits or pointer, a fresh PanicInfo, the
// payload type's name and formatter (R-15-TRY-2). One definition for the
// old lowering and the OIR emitter. owned: the payload is a counted
// reference the raise hands to the panic's state, which releases it when
// the panic is recovered (propagation by return, #1066).
func (l *lowerer) raiseTyped(st *parse.PanicStmt, payload value, owned bool) {
	valReg := payload.reg
	scalarTy := ""
	if payload.ty != "ptr" {
		valReg = "null"
		// A scalar payload (an integer, boolean, enumeration or real
		// value) travels as its bits in the payload's pointer slot; the
		// handler arm and the image formatter read them back.
		if bits, ok := l.scalarPayloadBits(payload); ok {
			valReg, scalarTy = bits, payload.ty
		}
	}
	l.emitPanicSite(st)
	infoReg := l.b.FreshReg()
	l.emitRTCallAssign(infoReg, "ptr @brava_rt_panic_info_new()")
	// A 128-bit payload (a delta or digits value, a wide integer) does
	// not fit the pointer slot: it is stored in the task's reserved
	// block and travels as that slot's address (no allocation,
	// R-15-SINK-20).
	if payload.ty == "i128" {
		slot := l.b.FreshReg()
		l.b.Emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 %d", slot, infoReg, widePayloadOffset)
		l.b.Emit("store i128 %s, ptr %s, "+pAl8+"", payload.reg, slot)
		valReg, scalarTy = slot, "i128"
	}
	// Tag the payload with its type's name so a handler `case e is
	// when Oops` can dispatch on it (R-15-TRY-2).
	typeReg := "null"
	if ti := check.PanicPayloadType(l.cr, st.Value); ti != nil && ti.Kind != check.TkBad {
		if name := check.DisplayName(l.cr, ti); name != "" && name != "<bad>" {
			typeReg = l.bravaStringConst(name)
		}
	}
	fmtReg := "null"
	if (payload.ty == "ptr" || scalarTy != "") && !l.runtime {
		if pti := check.PanicPayloadType(l.cr, st.Value); pti != nil {
			if name := l.panicFormatter(pti, scalarTy); name != "" {
				fmtReg = name
			}
		}
	}
	own := 0
	if owned && payload.ty == "ptr" {
		own = 1
	}
	l.emitRaise("void @brava_rt_panic_typed(ptr %s, ptr %s, ptr %s, ptr %s, i64 %d)",
		valReg, infoReg, typeReg, fmtReg, own)
}

// cataloguePanicKind returns the §15.6 catalogue kind when e is a
// `Panic.<Kind>(...)` constructor for one of the closed catalogue groups
// (which have no user group layout), else ("", false). Matching is on the
// `Panic` namespace qualifier plus a catalogue-member name, so a
// user-defined group that merely shares a name is not captured. Finding
// #279.
// isCataloguePanic: e is a catalogue constructor `Panic.<Kind>(...)`
// (the OIR builder's Builder.Catalogue).
func isCataloguePanic(e parse.Expr) bool {
	_, ok := cataloguePanicKind(e)
	return ok
}

func cataloguePanicKind(e parse.Expr) (string, bool) {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return "", false
	}
	mem, ok := call.Func.(*parse.MemberExpr)
	if !ok {
		return "", false
	}
	obj, ok := mem.Object.(*parse.IdentExpr)
	if !ok || obj.Name.Name != "Panic" {
		return "", false
	}
	kind := mem.Member.Name
	if runtimePanicCatalogue[kind] {
		return kind, true
	}
	return "", false
}

// yieldCallOwned reports e as a call of a Brava-bodied yield function: its
// value is the stream the call built (ownedHeldCall).
func (l *lowerer) yieldCallOwned(e parse.Expr) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	fd, _ := symDecl(l.calleeSym(call)).(*parse.FunctionDecl)
	return fd != nil && hasBody(fd) && functionYields(fd)
}

// isYieldCall reports whether e is a call resolving to a `yield`
// function (FunctionDecl.Yields). The call's TypeOf carries the
// element type; the runtime value is the accumulated sequence
// (finding #410).
func isYieldCall(cr *check.CheckResult, e parse.Expr) bool {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return false
	}
	var sym *check.Symbol
	if ov, ok := cr.Overload[call]; ok && ov != nil {
		sym = ov
	} else if id, ok := call.Func.(*parse.IdentExpr); ok {
		sym = cr.Refs[id]
	}
	if sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	return ok && fd != nil && fd.Yields
}

// coerceBindingFromI64 wraps the result of a seq_at call (always i64)
// for use as a loop-variable binding whose declared LLVM type may be
// different. When the target type matches i64 the helper short-circuits
// and binds the register directly; otherwise it routes through `coerce`,
// which handles i64→ptr via inttoptr (Brava's String / class values
// round-trip through ptrtoint when stored in a sequence cell). Used
// by lowerForSeq for finding #112's per-binding typing fix.
// queryLoopElemType returns the element type of a query chain iterated by
// a for loop: a `select` yields its projection's type, an
// element-preserving combinator its receiver's (receiverElemInfo); nil
// when unknown.
func (l *lowerer) queryLoopElemType(e parse.Expr) *check.TypeInfo {
	call, ok := e.(*parse.CallExpr)
	if !ok {
		return nil
	}
	if me, ok := call.Func.(*parse.MemberExpr); ok && me.Member.Name == "select" {
		if len(call.Args) == 1 {
			return l.cr.TypeOf[call.Args[0].Value]
		}
		return nil
	}
	_, et := l.receiverElemInfo(e)
	return et
}

// userIteratorNext returns the `next(mutable c)` of the class implementing
// Iterator(T) that e's value is an instance of (R-10-LOOP-4), declared in
// this unit or imported: a function whose first parameter is a `mutable`
// value of the class and whose result is an optional element.
func (l *lowerer) userIteratorNext(e parse.Expr) (*parse.FunctionDecl, funcEntry, bool) {
	ti := l.cr.TypeOf[e]
	if ti == nil || ti.Kind != check.TkClass {
		return nil, funcEntry{}, false
	}
	name := l.baseTypeName(ti)
	if name == "" {
		return nil, funcEntry{}, false
	}
	for fd, entry := range l.funcByDecl {
		if fd == nil || fd.Name.Name != "next" || len(fd.Params) != 1 || !fd.Params[0].Mutable ||
			len(fd.Returns) != 1 || fd.Yields || entry.mangled == "" {
			continue
		}
		if _, opt := fd.Returns[0].(*parse.RefType); !opt {
			continue
		}
		if typeExprBaseName(fd.Params[0].Typ) == name {
			return fd, entry, true
		}
	}
	return nil, funcEntry{}, false
}

// userIterator returns the `iterator(c)` function of the class that e's
// value is an instance of, when that class declares one (the Iterable
// contract's single function, a yield function over the class).
func (l *lowerer) userIterator(e parse.Expr) (funcEntry, bool) {
	ti := l.cr.TypeOf[e]
	if ti == nil || ti.Kind != check.TkClass {
		return funcEntry{}, false
	}
	name := l.baseTypeName(ti)
	if name == "" {
		return funcEntry{}, false
	}
	for fd, entry := range l.funcByDecl {
		if fd == nil || fd.Name.Name != "iterator" || len(fd.Params) != 1 || !fd.Yields {
			continue
		}
		if typeExprBaseName(fd.Params[0].Typ) == name {
			// a generic class's iterator: its instance over the value's
			// type (every generic call instantiates, finding #977)
			if mangled, _, ok := l.instantiateTypes(fd, entry.mangled, []*check.TypeInfo{ti}, nil); ok {
				entry.mangled = mangled
				entry.retType = "ptr"
			}
			return entry, true
		}
	}
	return funcEntry{}, false
}

// userIteratorDecl is the `iterator` yield function of the Iterable
// object e's class (userIterator), or nil.
func (l *lowerer) userIteratorDecl(e parse.Expr) *parse.FunctionDecl {
	ti := l.cr.TypeOf[e]
	if ti == nil || ti.Kind != check.TkClass {
		return nil
	}
	name := l.baseTypeName(ti)
	for fd := range l.funcByDecl {
		if fd != nil && fd.Name.Name == "iterator" && len(fd.Params) == 1 && fd.Yields && typeExprBaseName(fd.Params[0].Typ) == name {
			return fd
		}
	}
	return nil
}

// typeExprBaseName is the last name segment of a named or parameterised
// type expression (`Tree(T)` -> "Tree").
func typeExprBaseName(te parse.TypeExpr) string {
	switch t := te.(type) {
	case *parse.NamedType:
		if len(t.Name) > 0 {
			return t.Name[len(t.Name)-1].Name
		}
	case *parse.ParamType:
		return typeExprBaseName(t.Base)
	}
	return ""
}

// narrowPathKey is the narrowedVariants key of a case subject: the
// identifier's name, or the dotted path of a field path rooted at one
// (`p.body`, `rp.value.body`; finding #573). Any other subject has no
// key and is not narrowed.
func narrowPathKey(e parse.Expr) string {
	switch x := e.(type) {
	case *parse.IdentExpr:
		return x.Name.Name
	case *parse.MemberExpr:
		if obj := narrowPathKey(x.Object); obj != "" && x.Member.Name != "" {
			return obj + "." + x.Member.Name
		}
	}
	return ""
}

// narrowedWhole returns the union value of a narrowed case subject for a
// bare reference x that flows into a slot of the union type: inside
// `when Err`, `return r` passes the whole Result on (finding #893), while
// `for x in s` over a Bag's list reads the payload.
func (l *lowerer) narrowedWhole(x *parse.IdentExpr) (value, bool) {
	if !l.narrowWholeUses[x] {
		return value{}, false
	}
	info, ok := l.narrowedVariants[x.Name.Name]
	if !ok {
		return value{}, false
	}
	return value{reg: info.ptr, ty: "ptr"}, true
}

// unionSubjectCases returns the variant Cases list for a case-stmt
// subject, or nil when the subject is not a union. Brief 49 / finding
// #40 — used by lowerCase to switch between value-compare and
// tag-compare dispatch.
func (l *lowerer) unionSubjectCases(subject parse.Expr) []check.UnionCase {
	ti, ok := l.cr.TypeOf[subject]
	if !ok || ti == nil {
		return nil
	}
	// Any type that carries variant Cases dispatches by tag. This covers
	// genuine TkUnion types and the built-in Result, which is modelled as
	// a TkContract whose TypeInfo nonetheless carries the Ok/Err Cases
	// (finding #229) so its `case` lowers via brava_rt_variant_tag rather
	// than the null-pointer value-compare that always picked Ok.
	if len(ti.Cases) > 0 {
		return ti.Cases
	}
	if ti.Kind != check.TkUnion {
		return nil
	}
	// Some union TypeInfos carry their variants only on the declaring
	// TypeDecl (mirrors rule_case.go:128's discovery shape).
	td, ok := l.cr.DeclForType(ti).(*parse.TypeDecl)
	if !ok {
		return nil
	}
	ub, ok := td.Body.(*parse.UnionTypeBody)
	if !ok {
		return nil
	}
	cases := make([]check.UnionCase, len(ub.Members))
	for i, m := range ub.Members {
		cases[i] = check.UnionCase{Name: m.Name.Name, Member: !ub.VariantList}
	}
	return cases
}

// patternVariantTag returns the source-order tag of the variant named
// by a `when` pattern value, looked up against the subject union's
// Cases list. Returns (0, false) if the value is not a variant choice
// (choiceVariantName) or does not name any variant in the union.
func (l *lowerer) patternVariantTag(v parse.Expr, cases []check.UnionCase) (int64, bool) {
	name := choiceVariantName(v)
	if name == "" {
		return 0, false
	}
	for i, uc := range cases {
		if uc.Name == name {
			return int64(i), true
		}
	}
	return 0, false
}

// caseArmLayout finds the layout of the variant or member a `when` arm
// names, preferring the subject union's qualified key: a type may be a
// member of several unions with different tags.
func (l *lowerer) caseArmLayout(subject parse.Expr, name string) (variantLayout, bool) {
	if vl, ok := l.unionVariantLayout(l.cr.TypeOf[subject], name); ok {
		return vl, true
	}
	if ti := l.cr.TypeOf[subject]; ti != nil && ti.Kind == check.TkUnion {
		if un := check.DisplayName(l.cr, ti); un != "" {
			if vl, ok := l.variantLayouts[un+"."+name]; ok {
				return vl, true
			}
		}
	}
	vl, ok := l.variantLayouts[name]
	return vl, ok
}

// choiceVariantName returns the variant a `when` choice names: a bare
// `CdataNode` or a qualified `Node.CdataNode` / `Xml.Node.CdataNode`
// (finding #535). It returns "" for any other expression.
func choiceVariantName(v parse.Expr) string {
	switch x := v.(type) {
	case *parse.IdentExpr:
		return x.Name.Name
	case *parse.MemberExpr:
		switch x.Object.(type) {
		case *parse.IdentExpr, *parse.MemberExpr:
			return x.Member.Name
		}
	}
	return ""
}
