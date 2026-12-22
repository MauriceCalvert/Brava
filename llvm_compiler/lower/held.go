package lower

import (
	"fmt"
	"sort"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// held.go — what a value of a type holds, and the walks over it (named
// chan_holders.go until R12: the channel-end holders it once tracked are
// counted values like any other).
//
// A counted value (a channel end, a class object, a collection, a String,
// a Wide box, a counted union, a group or optional holding one) is
// reached through the Store's header (D-RC-1). The OIR decides every copy
// and drop of one (oir_auto.go: every function goes through the OIR); this
// file answers the type questions the emitter asks -- whether a type holds
// counted parts (holdsEnds, isHolder, collPartsHold), a generic
// instance's types (substInstance, instFieldType) -- and generates the
// per-type walks (heldWalkFn: the retain and release a dup or drop of a
// value of the type runs) and the descriptors' children functions
// (variantChildrenFn). The old lowering's classification of reads,
// results and temporaries, its holder tracking and its temporaries were
// deleted with the old statement lowering (docs/implement/rc_migration_plan.md P11).

// holdsEnds reports whether a value of type ti is a channel end or
// holds one in a shape the walks cover.
func (l *lowerer) holdsEnds(ti *check.TypeInfo, depth int) bool {
	if ti == nil || depth > 8 {
		return false
	}
	if ti.Kind == check.TkRef && ti.RawAddress {
		// a compiler-private unit's raw address (`@Byte`, a runtime
		// record's `@R`, R-16-INTR-17): never counted
		return false
	}
	ti = check.AsList(ti) // a String is a List(CodePoint) (R-03-STRING-4)
	if l.chanEndSide(ti) >= 0 {
		return true
	}
	if l.taskHandle(ti) {
		// A Task(T) token is a counted reference to its task's record
		// (phase P9, docs/implement/rc_migration_plan.md 6.2): its dup and drop are the
		// runtime's task_retain and task_release (partFn).
		return true
	}
	if l.panicRecordTree(ti) {
		// A PanicRecord, its PanicRecordInfo and a PanicSuppressed are the
		// runtime's objects, counted in their Store headers (a sent record's
		// are acquired by the runtime, a sink's record lives in the task's
		// block with immortal ones): the last holder's drop gives back what
		// the fields hold and frees it (brava_rt_store_release,
		// finding #1371).
		return true
	}
	if check.IsHardwareRaw(ti) {
		// A Hardware.Raw is a raw seq (its bit length, then its bytes,
		// lowerHardwareRawCall) shared by its holders and counted in its
		// header like a List (D-RC-1): the last holder's drop frees it.
		return true
	}
	switch ti.Kind {
	case check.TkGroup:
		// A group value on the heap is shared by its holders and counted
		// like a class object (R-00-PERF-3, finding #846): its last
		// holder's drop releases its fields and frees it.
		// A generic instance is counted like its non-generic
		// counterpart (finding #848); an erased type (an unresolved
		// type parameter) is not.
		gl, ok := l.layoutForTypeInfo(ti)
		return ok && gl.counted && !hasTypeParam(ti)
	case check.TkSequence, check.TkSet, check.TkCollection:
		// A List / Set / Map value is shared by its holders and counted
		// in its seq header (R-00-PERF-3, finding #784): its last
		// holder's drop releases its elements and frees it.
		return true
	case check.TkRef:
		// An optional holder is its value or NONE (a null pointer): it
		// holds what its value holds, and the walks skip a NONE.
		return ti.Elem != nil && (l.chanEndSide(ti.Elem) >= 0 ||
			(ir.LLVMType(ti) == "ptr" && l.holdsEnds(ti.Elem, depth+1)))
	case check.TkUnion:
		// A counted union's value (finding #853) is shared by its
		// holders: the last holder's drop frees it.
		return l.countedUnion(ti) != nil
	case check.TkContract:
		// A Result instance is a counted union (finding #854); a
		// compiler-provided iterator a counted cell holding its source
		// (iterator.go, D-RC-1). An `Iterable(T)` value is at run time
		// the List it accumulates (iterable_bind.go): counted like one
		// (FX9; a binding or a result of that type kept its List for the
		// program's life).
		return resultInst(ti) || l.isIteratorCell(ti) || l.iterListView(ti) != nil
	case check.TkClass:
		if l.externalClass(ti) {
			// A `class C is external` value (StringOps' StringBuilder) is
			// storage the runtime acquired from the Store: counted in its
			// header, released by it (brava_rt_store_release) at its last
			// holder's drop (phase P8).
			return true
		}
		// A class object is shared by its holders: it holds ends through
		// its reference count (heldWalkFnF). A Releasable class has one
		// owner, which releases it (§15.4).
		if len(ti.Params) > 0 {
			// A generic instance (finding #848): a monomorphised body
			// rebinds the type-parameter nodes, so the answer is not
			// cached.
			gl, ok := l.layoutForTypeInfo(ti)
			return ok && !hasTypeParam(ti) && !l.implementsReleasable(ti) && gl.typeName != "ParsedValue"
		}
		// A type-parameter node rebound by a monomorphised body
		// (lowerGenericInstance) is not cached either (finding #849).
		_, rebound := l.instTypeNames[ti]
		if v, ok := l.rcClass[ti]; ok && !rebound {
			return v
		}
		if l.rcClass == nil {
			l.rcClass = map[*check.TypeInfo]bool{}
		}
		// Every object is counted (R-00-PERF-3, finding #768): its
		// last holder's drop frees it.
		// Parse's ParsedValue is no object: it carries a value of any
		// type the compiler converts (finding #527).
		gl, ok := l.layoutForTypeInfo(ti)
		v := ok && !l.implementsReleasable(ti) && gl.typeName != "ParsedValue"
		if !rebound {
			l.rcClass[ti] = v
		}
		return v
	}
	return false
}

// ctorFromTemplate reports a group constructor `G(from t, f = e, ...)`
// whose template t is copied (finding #845).
// A class's closing construction `return C(from t, ...)` copies the
// same way (finding #850): the template is borrowed and the new object
// takes a reference to each field it keeps.
func (l *lowerer) ctorFromTemplate(x *parse.CallExpr) bool {
	if len(x.Args) == 0 {
		return false
	}
	if x.Args[0].From && l.ctorGroupName(x) != "" {
		return true
	}
	// The parser closes a template constructor with a synthetic
	// `return C(t, f = f, ...)` whose first, unnamed argument is the
	// template parameter (parseCtorBody).
	if !x.Synthetic || x.Args[0].Name.Name != "" {
		return false
	}
	id, ok := x.Func.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := l.cr.Refs[id]
	return sym != nil && sym.Kind == check.SymType && sym.Type != nil && sym.Type.Kind == check.TkClass
}

// iterListView is the List(T) an `Iterable(T)` value is at run time
// (iterable_bind.go), or nil when ti is no Iterable(T).
func (l *lowerer) iterListView(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil || ti.Kind != check.TkContract || len(ti.Params) != 1 || !l.isIterableSlot(ti) {
		return nil
	}
	el := ti.Params[0]
	return &check.TypeInfo{Kind: check.TkSequence, Elem: el, Params: []*check.TypeInfo{el}}
}

// coreOpCall reports whether the call x names a Core collection or Query
// operation (a universe operation, a prelude form, a function of package
// Collections or Query), not a function of the program's own.
func (l *lowerer) coreOpCall(x *parse.CallExpr) bool {
	if sym := l.calleeSym(x); sym != nil {
		return sym.Decl == nil || check.InCorePackage(sym, "Query", "Collections")
	}
	if sym := l.cr.CoreMethodOverload[x]; sym != nil {
		return true
	}
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		sym := l.cr.Refs[f]
		return sym == nil || sym.Kind == check.SymBuiltin
	case *parse.MemberExpr:
		// A collection's own operation in the method form, which the
		// checker left unresolved (`a.merge(b)`): lowered by the compiler.
		if l.cr.MethodOverload[x] != nil {
			return false
		}
		ot := libView(l.cr.TypeOf[f.Object])
		return ot != nil && isCollKind(ot.Kind)
	}
	return false
}

// isHolder reports a holder type that is not itself an end.
func (l *lowerer) isHolder(ti *check.TypeInfo) bool {
	return ti != nil && l.chanEndSide(ti) < 0 && l.holdsEnds(ti, 0)
}

// symDecl is sym's declaration, or nil.
func symDecl(sym *check.Symbol) parse.Node {
	if sym == nil {
		return nil
	}
	return sym.Decl
}

// allocObject assigns to a fresh register new Store storage for a class
// object or group value of layout gl and returns it: its descriptor in the
// header (objectDescriptor) and its first reference in the header's count
// (R-00-PERF-3, findings #746, #846; D-RC-1, phase P2).
func (l *lowerer) allocObject(gl groupLayout) string {
	if gl.generic {
		panic(fmt.Sprintf("lower: a %s built with its generic declaration's layout, not its instance's (value-representation step 5)", gl.typeName))
	}
	sizeReg := l.emitSizeof(gl.typeName)
	obj := l.b.FreshReg()
	if !gl.counted {
		l.emitRTCallAssign(obj, "ptr @brava_rt_alloc(i64 %s)", sizeReg)
		return obj
	}
	l.emitAcquireAligned(obj, l.objectDescriptor(gl), sizeReg, gl.align)
	return obj
}

// variantChildrenFn returns the function that releases the references the
// payload of a value of the variant vl holds (its descriptor's children,
// variantDescriptor); "" when the payload holds none.
func (l *lowerer) variantChildrenFn(vl variantLayout) string {
	key := "children:" + vl.typeName
	if n, ok := l.heldWalks[key]; ok {
		return n
	}
	holds := false
	for _, fti := range vl.fieldTypeInfos {
		if l.holdsEnds(fti, 0) {
			holds = true
		}
	}
	if !holds {
		return ""
	}
	if l.heldWalks == nil {
		l.heldWalks = map[string]string{}
	}
	name := fmt.Sprintf("@brava_held_children.%d", len(l.heldWalks)+1)
	l.heldWalks[key] = name
	l.noteHeldWalk(name)
	var lines []string
	emit := func(f string, a ...any) { lines = append(lines, "  "+fmt.Sprintf(f, a...)) }
	for i, fti := range vl.fieldTypeInfos {
		if !l.holdsEnds(fti, 0) {
			continue
		}
		emit("%%f%d = %s", i, vl.variantGEPText("%v", i))
		fv := fmt.Sprintf("%%x%d", i)
		if vl.storeTy(i) != vl.fieldTypes[i] {
			panic(fmt.Sprintf("lower: union holder field stored as %s (value-representation step 4)", vl.storeTy(i)))
		}
		switch fty := vl.fieldTypes[i]; fty {
		case "ptr":
			emit("%s", ir.LoadLine(ir.Load{Dst: fv, Ty: "ptr", Addr: fmt.Sprintf("%%f%d", i)}))
		case "i64":
			emit("%s", ir.LoadLine(ir.Load{Dst: fmt.Sprintf("%%w%d", i), Ty: "i64", Addr: fmt.Sprintf("%%f%d", i)}))
			emit("%s = inttoptr i64 %%w%d to ptr", fv, i)
		default:
			panic(fmt.Sprintf("lower: union holder field of LLVM type %s (finding #854)", fty))
		}
		if side := l.chanEndSide(fti); side >= 0 {
			l.ensureExtern("@brava_rt_chan_release")
			emit("call void @brava_rt_chan_release(ptr %s, i64 %d)", fv, side)
			continue
		}
		emit("call void %s(ptr %s)", l.heldWalkFn("release", fti), fv)
	}
	emit("ret void")
	fn := &ir.Function{Name: name, Sig: ir.MustSignature(fmt.Sprintf("internal void %s(ptr %%v)", name))}
	fn.Blocks = []*ir.BasicBlock{{Label: "entry", Lines: lines}}
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	return name
}

// hasBody reports a function declared with a Brava body (a library
// signature has none, or an empty one).
func hasBody(fd *parse.FunctionDecl) bool {
	return fd.Body != nil && len(fd.Body.Stmts) > 0
}

// walkHeld emits the retain or release (op) of every end the value v of
// type ti holds.
func (l *lowerer) walkHeld(op string, v value, ti *check.TypeInfo) {
	ti = check.AsList(ti)
	reg := coerce(l.b, v, "ptr")
	if side := l.chanEndSide(ti); side >= 0 {
		l.emitRTCall("void @brava_rt_chan_%s(ptr %s, i64 %d)", op, reg, side)
		return
	}
	l.b.Emit("call void %s(ptr %s)", l.partFn(op, ti), reg)
}

// heldKey names a holder type for its walk functions.
func (l *lowerer) heldKey(ti *check.TypeInfo) string {
	ti = check.AsList(ti)
	if side := l.chanEndSide(ti); side >= 0 {
		return fmt.Sprintf("E%d", side)
	}
	if l.taskHandle(ti) {
		return "T"
	}
	if check.IsHardwareRaw(ti) {
		return "Raw"
	}
	if l.panicRecordTree(ti) {
		return "PR"
	}
	switch ti.Kind {
	case check.TkGroup:
		gl, _ := l.layoutForTypeInfo(ti)
		return "G(" + gl.typeName + l.heldArgsKey(ti) + ")"
	case check.TkClass:
		if l.externalClass(ti) {
			return "X(" + l.baseTypeName(ti) + ")"
		}
		gl, _ := l.layoutForTypeInfo(ti)
		return "C(" + gl.typeName + l.heldArgsKey(ti) + ")"
	case check.TkSequence:
		if el := setElemType(ti); isPackTI(el) {
			// a stream of `yield a, b` packs: its seq_free gives each pack
			// back by the stream's descriptor (packStreamDescriptor), never
			// a word List's typed free (the packs, and the boxes of their
			// 128-bit or optional parts, were left live)
			return fmt.Sprintf("L(P%p)", el)
		}
		return "L(" + l.heldKeyOpt(setElemType(ti)) + ")"
	case check.TkSet:
		return "S(" + l.heldKeyOpt(setElemType(ti)) + ")"
	case check.TkRef:
		return "R(" + l.heldKeyOpt(ti.Elem) + ")"
	case check.TkUnion:
		// A scalar-payload counted union shares one walk: the count
		// before the tag. One whose payload holds references walks them
		// per tag (finding #854).
		if l.unionPayloadHolds(ti) {
			return "U(" + l.unionPrefix[ti] + fmt.Sprintf("%p", ti) + ")"
		}
		return "U"
	case check.TkContract:
		if v := l.iterListView(ti); v != nil {
			return l.heldKey(v)
		}
		if resultInst(ti) {
			return "Res(" + l.heldKeyOpt(ti.Cases[0].Fields[0].Type) + "," + l.heldKeyOpt(ti.Cases[1].Fields[0].Type) + ")"
		}
		if l.isIteratorCell(ti) {
			return "It" // every iterator cell has one walk (iterCellChildren)
		}
	case check.TkCollection:
		return "M(" + l.heldKeyOpt(mapKey(ti)) + "," + l.heldKeyOpt(mapVal(ti)) + ")"
	}
	panic(fmt.Sprintf("lower: no channel-end walk for type kind %v (finding #727)", ti.Kind))
}

// heldArgsKey distinguishes the walks of the instances of one generic
// group or class (finding #848): they share a layout, and their fields
// hold different parts.
func (l *lowerer) heldArgsKey(ti *check.TypeInfo) string {
	if len(ti.Params) == 0 {
		return ""
	}
	if l.heldArgsVisiting[ti] {
		return ";rec" // a recursive instance names itself
	}
	if l.heldArgsVisiting == nil {
		l.heldArgsVisiting = map[*check.TypeInfo]bool{}
	}
	l.heldArgsVisiting[ti] = true
	defer delete(l.heldArgsVisiting, ti)
	var b strings.Builder
	for _, f := range ti.Fields {
		ft := l.instFieldType(ti, f.Type)
		k := l.heldKeyOpt(ft)
		if k == "-" && ft != nil && !hasTypeParam(ft) && isBoxedWide(ir.LLVMType(ft)) {
			// A field boxed across its erased slot (boxedField): the walk
			// gives the box back, so it differs from a word field's.
			k = "B"
		}
		b.WriteString(";" + k)
	}
	return b.String()
}

// instFieldType resolves the field type ft of the generic instance
// inst (finding #848): the checker substitutes a bare type parameter
// (`first: T`) but keeps a generic field (`a: Pair(T)`) over the
// parameter, so the instance's arguments are substituted through it.
func (l *lowerer) instFieldType(inst, ft *check.TypeInfo) *check.TypeInfo {
	if ft == nil || len(inst.Params) == 0 || !hasTypeParam(ft) {
		return ft
	}
	base := l.cr.GenericBase(inst)
	names := l.typeParamNames(base)
	if len(names) != len(inst.Params) {
		return ft
	}
	subst := map[string]*check.TypeInfo{}
	for i, n := range names {
		subst[n] = inst.Params[i]
	}
	return l.substInstance(ft, subst, 0)
}

// typeParamNames are the declared type-parameter names of the generic
// group or class base.
func (l *lowerer) typeParamNames(base *check.TypeInfo) []string {
	if base == nil {
		return nil
	}
	var params []parse.TypeParam
	crs := []*check.CheckResult{l.cr}
	for _, ext := range l.externs {
		crs = append(crs, ext.CR)
	}
	for _, cr := range crs {
		if cr == nil {
			continue
		}
		switch d := cr.DeclForType(base).(type) {
		case *parse.GroupDecl:
			params = d.Params
		case *parse.ClassDecl:
			params = d.Params
		default:
			continue
		}
		break
	}
	var out []string
	for _, p := range params {
		out = append(out, p.Name.Name)
	}
	if out == nil {
		for _, p := range base.Params {
			if p != nil && p.Kind == check.TkTypeParam {
				out = append(out, p.ParamName)
			}
		}
	}
	return out
}

// substInstance is ft with the type parameters of subst replaced,
// through generic group and class arguments.
func (l *lowerer) substInstance(ft *check.TypeInfo, subst map[string]*check.TypeInfo, depth int) *check.TypeInfo {
	if ft == nil || depth > 8 {
		return ft
	}
	switch {
	case ft.Kind == check.TkTypeParam:
		if r, ok := subst[ft.ParamName]; ok {
			return r
		}
		return ft
	case ft.Kind == check.TkRef:
		if ft.RawAddress {
			return &check.TypeInfo{Kind: check.TkRef, Elem: l.substInstance(ft.Elem, subst, depth+1), RawAddress: true}
		}
		// `@T` with T optional is T (R-08-MAP_OPT-3, FX11)
		return check.OptionalOf(l.substInstance(ft.Elem, subst, depth+1))
	case ft.Kind == check.TkFunc:
		// a function type: its parameters' and results' types (its
		// Params are no type arguments)
		if !mentionsTypeParamFn(ft) {
			return ft
		}
		clone := *ft
		clone.Params = make([]*check.TypeInfo, len(ft.Params))
		for i, p := range ft.Params {
			clone.Params[i] = l.substInstance(p, subst, depth+1)
		}
		clone.Returns = make([]*check.TypeInfo, len(ft.Returns))
		for i, r := range ft.Returns {
			clone.Returns[i] = l.substInstance(r, subst, depth+1)
		}
		return &clone
	case len(ft.Params) == 0 || !hasTypeParam(ft):
		return ft
	}
	args := make([]*check.TypeInfo, len(ft.Params))
	for i, p := range ft.Params {
		args[i] = l.substInstance(p, subst, depth+1)
	}
	base := l.cr.GenericBase(ft)
	if base == nil {
		base = ft
	}
	key := fmt.Sprintf("%p", base)
	for _, a := range args {
		key += fmt.Sprintf(",%p", a)
	}
	if t, ok := l.instTypes[key]; ok {
		return t
	}
	clone := *ft
	clone.Params = args
	clone.InstanceOf = base
	// The instance is recorded before its fields are substituted, so a
	// recursive group's cycle maps to a cycle (finding #998).
	if l.instTypes == nil {
		l.instTypes = map[string]*check.TypeInfo{}
	}
	l.instTypes[key] = &clone
	if ft.Fields != nil {
		inner := map[string]*check.TypeInfo{}
		for i, n := range l.typeParamNames(base) {
			if i < len(args) {
				inner[n] = args[i]
			}
		}
		clone.Fields = make([]check.Field, len(base.Fields))
		copy(clone.Fields, base.Fields)
		for i := range clone.Fields {
			clone.Fields[i].Type = l.substInstance(clone.Fields[i].Type, inner, depth+1)
		}
	}
	if len(base.Cases) > 0 && len(ft.Cases) == len(base.Cases) {
		// a generic union's (Core's Result's) variants, substituted as its
		// fields are: its payload types name the instance's arguments
		inner := map[string]*check.TypeInfo{}
		for i, n := range l.typeParamNames(base) {
			if i < len(args) {
				inner[n] = args[i]
			}
		}
		clone.Cases = make([]check.UnionCase, len(base.Cases))
		for i, c := range base.Cases {
			clone.Cases[i] = c
			clone.Cases[i].Fields = make([]check.Field, len(c.Fields))
			copy(clone.Cases[i].Fields, c.Fields)
			for j := range clone.Cases[i].Fields {
				clone.Cases[i].Fields[j].Type = l.substInstance(c.Fields[j].Type, inner, depth+1)
			}
		}
	}
	return &clone
}

// hasTypeParam reports a generic type with an unresolved type parameter
// among its arguments (an erased body's type).
func hasTypeParam(ti *check.TypeInfo) bool {
	if ti.Kind == check.TkRef && ti.Elem != nil && len(ti.Elem.Params) > 0 {
		// `@Node` of a group nested in a generic class: the optional of
		// an instance open in the class's parameters (finding #998)
		return hasTypeParam(ti.Elem)
	}
	for _, p := range ti.Params {
		if p == nil || p.Kind == check.TkTypeParam || (len(p.Params) > 0 && hasTypeParam(p)) {
			return true
		}
	}
	return false
}

// mapKey and mapVal are a Map type's key and value types.
func mapKey(ti *check.TypeInfo) *check.TypeInfo {
	if ti.Key == nil && len(ti.Params) >= 2 {
		return ti.Params[0]
	}
	return ti.Key
}

func mapVal(ti *check.TypeInfo) *check.TypeInfo {
	if ti.Value == nil && len(ti.Params) >= 2 {
		return ti.Params[1]
	}
	return ti.Value
}

// heldKeyOpt is heldKey, or "-" for a part that holds no end.
func (l *lowerer) heldKeyOpt(ti *check.TypeInfo) string {
	if !l.holdsEnds(ti, 0) {
		if l.slotOwns(ti) {
			return "W" // a counted 128-bit box (slotOwns)
		}
		return "-"
	}
	return l.heldKey(ti)
}

// heldWalkFn returns the internal function that retains or releases
// (op) every end a holder of type ti reaches, emitting it on first use.
func (l *lowerer) heldWalkFn(op string, ti *check.TypeInfo) string {
	return l.heldWalkFnF(op, ti, false)
}

// heldWalkFnF is heldWalkFn; for a class with fields set it walks the
// object's fields instead of its reference count.
func (l *lowerer) heldWalkFnF(op string, ti *check.TypeInfo, fields bool) string {
	ti = check.AsList(ti)
	if l.taskHandle(ti) {
		return l.partFn(op, ti) // a Task(T) token (holdsEnds)
	}
	if v := l.iterListView(ti); v != nil && (op == "retain" || op == "release") && !fields {
		// an Iterable(T) value: its List or a lazy stream, counted and
		// released by its header (lazy.go)
		l.lazyHelpers()
		return "@brava_held_" + op + ".iterable"
	}
	if v := l.iterListView(ti); v != nil {
		ti = v // an Iterable(T) value is its List (holdsEnds)
	}
	key := op + ":" + l.heldKey(ti)
	if fields {
		key += ":fields"
	}
	if n, ok := l.heldWalks[key]; ok {
		return n
	}
	if l.heldWalks == nil {
		l.heldWalks = map[string]string{}
	}
	name := fmt.Sprintf("@brava_held_%s.%d", op, len(l.heldWalks)+1)
	l.heldWalks[key] = name
	l.noteHeldWalk(name)
	fn := &ir.Function{Name: name, Sig: ir.MustSignature(fmt.Sprintf("internal void %s(ptr %%v)", name))}
	var blocks []*ir.BasicBlock
	cur := &ir.BasicBlock{Label: "entry"}
	blocks = append(blocks, cur)
	n := 0
	fresh := func() string { n++; return fmt.Sprintf("%%t%d", n) }
	emit := func(f string, a ...any) { cur.Lines = append(cur.Lines, "  "+fmt.Sprintf(f, a...)) }
	start := func(label string) {
		cur = &ir.BasicBlock{Label: label}
		blocks = append(blocks, cur)
	}
	child := func(reg string, cti *check.TypeInfo) {
		if side := l.chanEndSide(cti); side >= 0 {
			fnm := "@brava_rt_chan_" + op
			l.ensureExtern(fnm)
			emit("call void %s(ptr %s, i64 %d)", fnm, reg, side)
			return
		}
		emit("call void %s(ptr %s)", l.partFn(op, cti), reg)
	}
	emit("%%isnull = icmp eq ptr %%v, null")
	emit("br i1 %%isnull, label %%done, label %%go")
	start("go")
	kind := ti.Kind
	if kind == check.TkGroup && !fields {
		kind = check.TkClass // counted like an object (finding #846)
	} else if kind == check.TkClass && fields {
		kind = check.TkGroup
	}
	if check.IsHardwareRaw(ti) {
		kind = check.TkBad // a raw seq: counted below, no part to walk
	}
	if (ti.Kind == check.TkClass && l.externalClass(ti)) || l.panicRecordTree(ti) {
		// an external class's value (StringOps' StringBuilder): the
		// Store's count; the last drop releases it by its header, as the
		// runtime acquired it (brava_rt_store_release drops and releases)
		l.ensureStoreHelpers()
		if op == "retain" {
			emit("call void @brava_store_dup(ptr %%v)")
		} else {
			l.ensureExtern("@brava_rt_store_release")
			emit("call void @brava_rt_store_release(ptr %%v)")
		}
		kind = check.TkBad
	}
	counted := (isCollKind(kind) || check.IsHardwareRaw(ti)) && !fields
	switch {
	case counted:
		// The holder count is the Store header's (finding #784, D-RC-1),
		// changed only by the Store's primitives (store.go), like a class
		// object's: a copy into a new holder adds one; the last holder's
		// drop releases the elements and frees the storage. An inline or
		// interior seq is immortal: neither changes it.
		l.ensureStoreHelpers()
		if op == "retain" {
			emit("call void @brava_store_dup(ptr %%v)")
			break
		}
		emit("%%last = call i1 @brava_store_drop(ptr %%v)")
		emit("br i1 %%last, label %%free, label %%done")
		start("free")
		// seq_free releases the slots' references by the value's
		// descriptor (phase P3, D-RC-2), the record that made each copy
		// of a slot take one.
		var freeElem *check.TypeInfo
		if kind == check.TkSequence || kind == check.TkSet {
			freeElem = setElemType(ti)
		}
		if wty, ok := typedWordElem(freeElem); ok && !l.collPartsHold(ti) && !isPackTI(freeElem) {
			if fn, ok := l.typedInstanceFor("seq_free_typed", freeElem); ok {
				zero := "0"
				if wty == "double" {
					zero = "0.0"
				}
				emit("call void %s(ptr %%v, %s %s)", fn, wty, zero)
				break
			}
		}
		if k, v, kw, vw, ok := typedMapKinds(ti); ok && !l.collPartsHold(ti) {
			if fn, ok := l.typedInstanceFor2("coll_free_typed", k, v); ok {
				emit("call void %s(ptr %%v, %s %s, %s %s)", fn, kw, zeroOf(kw), vw, zeroOf(vw))
				break
			}
		}
		l.ensureExtern("@brava_rt_seq_free")
		emit("call void @brava_rt_seq_free(ptr %%v)")
	}
	switch kind {
	case check.TkRef:

		child("%v", ti.Elem)
	case check.TkUnion, check.TkContract:
		// The holder count is the Store header's (allocVariant, finding
		// #853, D-RC-1), changed only by the Store's primitives
		// (store.go); the last holder's drop queues the value on the
		// release queue with its payload's release (fields: the walk of
		// the payload alone), which gives back the payload's references
		// and frees the block later, a bounded amount of work per step
		// (R-00-PERF-4, Runtime/release.brava); a value whose payload
		// holds nothing is freed at once.
		l.ensureStoreHelpers()
		if op == "retain" {
			emit("call void @brava_store_dup(ptr %%v)")
			break
		}
		holds := l.unionPayloadHolds(ti) || l.isIteratorCell(ti)
		if !fields {
			emit("%%last = call i1 @brava_store_drop(ptr %%v)")
			emit("br i1 %%last, label %%free, label %%done")
			start("free")
			if holds {
				rel := l.releaseObjectFn(ti)
				emit("call void %s(ptr %%v, ptr %s)", rel, l.heldWalkFnF("release", ti, true))
			} else {
				l.ensureExtern("@brava_rt_free")
				emit("call void @brava_rt_free(ptr %%v)")
			}
			break
		}
		if l.unionPayloadHolds(ti) {
			// Release the payload's references of the value's variant
			// (finding #854), then free the block.
			emit("%s", loadTagText("%tag", l.unionTagType(ti), "%v"))
			for _, vl := range l.unionHolderVariants(ti) {
				hit, next := fresh()[1:]+"_hit", fresh()[1:]+"_next"
				eq := fresh()
				emit("%s = icmp eq i64 %%tag, %d", eq, vl.tag)
				emit("br i1 %s, label %%%s, label %%%s", eq, hit, next)
				start(hit)
				for i, fti := range vl.fieldTypeInfos {
					if !l.holdsEnds(fti, 0) {
						continue
					}
					fp, fv := fresh(), fresh()
					emit("%s = %s", fp, vl.variantGEPText("%v", i))
					fty := vl.fieldTypes[i]
					if vl.storeTy(i) != fty {
						panic(fmt.Sprintf("lower: union holder field stored as %s (value-representation step 4)", vl.storeTy(i)))
					}
					emit("%s", ir.LoadLine(ir.Load{Dst: fv, Ty: fty, Addr: fp}))
					switch fty {
					case "ptr":
					case "i64":
						p := fresh()
						emit("%s = inttoptr i64 %s to ptr", p, fv)
						fv = p
					default:
						panic(fmt.Sprintf("lower: union holder field of LLVM type %s (finding #854)", fty))
					}
					child(fv, fti)
				}
				emit("br label %%%s", next)
				start(next)
			}
		}
		if l.isIteratorCell(ti) {
			// an iterator cell gives back its source's reference
			emit("call void %s(ptr %%v)", l.iterCellChildren())
		}
	case check.TkClass:
		// The holder count is the Store header's (D-RC-1, phase P2),
		// changed only by the Store's primitives (store.go): a copy into a
		// new holder adds one; the last holder's drop releases the fields
		// and frees the object. Holders may be in different tasks
		// (R-00-PERF-3). A frame group is immortal (count 0): neither
		// changes it.
		l.ensureStoreHelpers()
		if op == "retain" {
			emit("call void @brava_store_dup(ptr %%v)")
			break
		}
		emit("%%last = call i1 @brava_store_drop(ptr %%v)")
		emit("br i1 %%last, label %%free, label %%done")
		start("free")
		// the object joins the release queue with the walk of its fields,
		// which gives back their references later, a bounded amount of
		// work per step (R-00-PERF-4, Runtime/release.brava); an object
		// whose fields hold nothing is freed at once
		if ti.Kind == check.TkClass && len(ti.Params) == 0 {
			// The importing unit's view can omit private field types.
			l.ensureExtern("@brava_rt_release_described_object")
			children := "null"
			if l.fieldsHold(ti) {
				children = l.heldWalkFnF("release", ti, true)
			}
			emit("call void @brava_rt_release_described_object(ptr %%v, ptr %s, i1 %t)",
				children, l.holdsChanEnd(ti))
		} else if l.fieldsHold(ti) {
			rel := l.releaseObjectFn(ti)
			emit("call void %s(ptr %%v, ptr %s)", rel, l.heldWalkFnF("release", ti, true))
		} else {
			l.ensureExtern("@brava_rt_free")
			emit("call void @brava_rt_free(ptr %%v)")
		}
	case check.TkGroup:
		gl, _ := l.layoutForTypeInfo(ti)
		for _, f := range ti.Fields {
			f.Type = l.instFieldType(ti, f.Type)
			if l.taskScopeType(f.Type) {
				// The runtime scope release ends the token and frees it.
				continue
			}
			if bx, ok := gl.fieldIndex(f.Name); ok && op == "release" && l.boxedField(gl, bx, f.Type) {
				// A generic field holding a 128-bit or optional value
				// boxed across its erased slot: the box is the object's
				// own (made when the field was written, shared by a
				// template copy, which takes its reference), given back
				// with it.
				fp, fv := fresh(), fresh()
				emit("%s = %s", fp, gl.fieldGEPText("%v", bx))
				emit("%s", ir.LoadLine(ir.Load{Dst: fv, Ty: "ptr", Addr: fp}))
				emit("call void %s(ptr %s)", l.boxPartFn("release"), fv)
				continue
			}
			if op == "release" && f.Type != nil && f.Type.Kind == check.TkClass && len(f.Type.Params) == 0 && l.implementsReleasable(f.Type) {
				// a Releasable field of a released Releasable object: the
				// object's release released it (R-15-WITH-1); its storage
				// is given back with the object's, by its header (#1135)
				if idx, ok := gl.fieldIndex(f.Name); ok && gl.fieldTypes[idx] == "ptr" {
					fp, fv := fresh(), fresh()
					emit("%s = %s", fp, gl.fieldGEPText("%v", idx))
					emit("%s", ir.LoadLine(ir.Load{Dst: fv, Ty: "ptr", Addr: fp}))
					l.ensureExtern("@brava_rt_store_release")
					emit("call void @brava_rt_store_release(ptr %s)", fv)
				}
				continue
			}
			if !l.holdsEnds(f.Type, 0) {
				continue
			}
			idx, ok := gl.fieldIndex(f.Name)
			if !ok {
				panic(fmt.Sprintf("lower: holder field %s missing from layout %s (finding #655)", f.Name, gl.typeName))
			}
			fp, fv := fresh(), fresh()
			emit("%s = %s", fp, gl.fieldGEPText("%v", idx))
			fty := gl.fieldTypes[idx]
			if gl.storeTy(idx) != fty {
				panic(fmt.Sprintf("lower: holder field %s stored as %s (value-representation step 4)", f.Name, gl.storeTy(idx)))
			}
			emit("%s", ir.LoadLine(ir.Load{Dst: fv, Ty: fty, Addr: fp}))
			switch fty {
			case "ptr":
			case "i64":
				p := fresh()
				emit("%s = inttoptr i64 %s to ptr", p, fv)
				fv = p
			default:
				panic(fmt.Sprintf("lower: holder field %s of LLVM type %s (finding #727)", f.Name, fty))
			}
			child(fv, f.Type)
		}
	case check.TkSequence, check.TkSet, check.TkCollection:
		if counted || !l.collPartsHold(ti) {
			break
		}
		step, parts := 1, []*check.TypeInfo{setElemType(ti)}
		if ti.Kind == check.TkCollection {
			step, parts = 2, []*check.TypeInfo{mapKey(ti), mapVal(ti)}
		}
		cur.Lines = append(cur.Lines, seqCountText("%n", "%v")...)
		emit("br label %%head")
		start("head")
		emit("%%i = phi i64 [0, %%go], [%%i1, %%body]")
		emit("%%more = icmp slt i64 %%i, %%n")
		emit("br i1 %%more, label %%body, label %%done")
		start("body")
		for k, pt := range parts {
			if !l.slotOwns(pt) {
				continue
			}
			ix, raw, ep := fresh(), fresh(), fresh()
			emit("%s = add i64 %%i, %d", ix, k)
			// (ix < n: in range, read with no check)
			cur.Lines = append(cur.Lines, l.seqSlotText(raw, "%v", ix)...)
			emit("%s = inttoptr i64 %s to ptr", ep, raw)
			child(ep, pt)
		}
		emit("%%i1 = add i64 %%i, %d", step)
		emit("br label %%head")
	}
	if counted || !isCollKind(kind) || !l.collPartsHold(ti) {
		emit("br label %%done")
	}
	start("done")
	emit("ret void")
	fn.Blocks = blocks
	l.b.Mod.Funcs = append(l.b.Mod.Funcs, fn)
	return name
}

// isCollKind reports a List, Set or Map kind: a seq-backed value.
func isCollKind(k check.TypeKind) bool {
	return k == check.TkSequence || k == check.TkSet || k == check.TkCollection
}

// collPartsHold reports whether the elements (a Map's keys or values)
// of the collection type ti are holders.
func (l *lowerer) collPartsHold(ti *check.TypeInfo) bool {
	if ti.Kind == check.TkCollection {
		return l.slotOwns(mapKey(ti)) || l.slotOwns(mapVal(ti))
	}
	return l.slotOwns(setElemType(ti))
}

// localDeclSym returns the symbol a function-local declaration defines.
func (l *lowerer) localDeclSym(st *parse.TypedVarDecl) *check.Symbol {
	if sym := l.cr.Symbols[st]; sym != nil {
		return sym
	}
	for _, sc := range l.cr.Scopes {
		for _, sym := range sc.Symbols[st.Name.Name] {
			if sym.Decl == parse.Node(st) {
				return sym
			}
		}
	}
	return nil
}

// unionHolderVariants lists the variants of the counted union ti whose
// payload holds references (finding #854), in tag order.
// A generic instance's payload types are the base's, substituted
// (finding #854).
func (l *lowerer) unionHolderVariants(ti *check.TypeInfo) []variantLayout {
	if resultInst(ti) {
		var out []variantLayout
		for i := range 2 {
			fti := ti.Cases[i].Fields[0].Type
			if l.holdsEnds(fti, 0) {
				out = append(out, l.resultVariantOf(ti, i, "a Result's release")) // the instance's layout (inst_layout.go)
			}
		}
		return out
	}
	base := l.countedUnion(ti)
	if base == nil {
		return nil
	}
	var out []variantLayout
	for _, vl := range l.unionLayouts[base] {
		inst := vl
		inst.fieldTypeInfos = make([]*check.TypeInfo, len(vl.fieldTypeInfos))
		holds := false
		for i, fti := range vl.fieldTypeInfos {
			if base != ti {
				fti = l.instFieldType(ti, fti)
			}
			inst.fieldTypeInfos[i] = fti
			if l.holdsEnds(fti, 0) {
				holds = true
			}
		}
		if holds {
			out = append(out, inst)
		}
	}
	sort.Slice(out, func(i, j int) bool { return out[i].tag < out[j].tag })
	return out
}

// unionPayloadHolds reports a counted union with a payload field that
// holds references (finding #854).
func (l *lowerer) unionPayloadHolds(ti *check.TypeInfo) bool {
	return len(l.unionHolderVariants(ti)) > 0
}

// countedUnion returns the union whose layouts a value of the counted
// union ti uses: ti itself, or the generic base of an instance whose
// arguments are concrete (finding #854); nil when ti is not counted.
func (l *lowerer) countedUnion(ti *check.TypeInfo) *check.TypeInfo {
	if ti == nil || ti.Kind != check.TkUnion {
		return nil
	}
	if l.unionCounted[ti] {
		if len(ti.Params) > 0 {
			return nil // the generic declaration itself
		}
		return ti
	}
	if len(ti.Params) == 0 && len(ti.Cases) > 0 {
		// A type-parameter node a generic instance rebound to a union
		// (lowerGenericInstance copies the union's TypeInfo into it): the
		// copy shares the union's cases (FX9: Query's flat_map instance
		// over a union R built its stream with no element walk, and
		// lost its elements when the projection was dropped).
		for k, counted := range l.unionCounted {
			if counted && len(k.Params) == 0 && len(k.Cases) == len(ti.Cases) && &k.Cases[0] == &ti.Cases[0] {
				return k
			}
		}
	}
	if len(ti.Params) == 0 || hasTypeParam(ti) {
		return nil
	}
	if base := l.cr.GenericBase(ti); base != nil && l.unionCounted[base] {
		return base
	}
	return nil
}

// resultInst reports a concrete instance of the built-in Result(T, E)
// (registerBuiltinResultLayout): its values are counted like a union's
// (finding #854).
func resultInst(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkContract && ti.InstanceOf != nil && isResultBase(ti.InstanceOf) &&
		len(ti.Cases) == 2 && len(ti.Cases[0].Fields) == 1 && len(ti.Cases[1].Fields) == 1 && !hasTypeParam(ti)
}

// isResultBase reports the universe's Result(T, E) declaration.
func isResultBase(ti *check.TypeInfo) bool {
	return ti != nil && ti.Kind == check.TkContract && len(ti.Cases) == 2 &&
		ti.Cases[0].Name == "Ok" && ti.Cases[1].Name == "Err" && len(ti.Params) == 2
}

// builtCollection reports an expression whose collection value is always
// a new one the operation built: a slice, a gather or a selection by
// an index list (`xs[ks]`, `xs.at(ks)`), the Map views `keys` and
// `values`, `intersect` and `difference`, and the query steps that build
// their result (`where`, `select`, `order_by`, …); a passthrough step
// (`from`, `to_list`, `to_sequence`, `to_set`) when its receiver is one.
// It answers a representation question (setFromStream: such a value is a
// List in its own order at run time), never an ownership one: every
// result is owned (D-RC-12) and the OIR decides its copies and drops.
func (l *lowerer) builtCollection(e parse.Expr, depth int) bool {
	if depth > 16 {
		return false
	}
	switch x := e.(type) {
	case *parse.ConcatExpr:
		return l.listConcat(x)
	case *parse.IndexExpr:
		at := l.exprTypeInfo(x.Array)
		if at == nil || !isCollKind(at.Kind) {
			return false
		}
		if x.Via == "slice" || x.Via == "at" {
			return true
		}
		it := l.cr.TypeOf[x.Index]
		return x.Via == "" && it != nil && (it.Kind == check.TkSequence || it.Kind == check.TkSet)
	case *parse.CallExpr:
		if l.yieldCallOwned(x) {
			return true // a yield call's stream is the new List it built
		}
		switch f := x.Func.(type) {
		case *parse.MemberExpr:
			if id, ok := f.Object.(*parse.IdentExpr); ok {
				if sym := l.cr.Refs[id]; sym != nil && sym.Kind == check.SymPackage {
					return false
				}
			}
			switch f.Member.Name {
			case "where", "select", "order_by", "order_by_descending", "then_by", "then_by_descending",
				"distinct", "distinct_by", "skip", "take", "take_while", "skip_while", "flat_map",
				"chunk", "windows", "group_by", "fill", "reverse", "to_set", "intersect", "difference", "merge",
				"keys", "values":
				// to_set builds a new Set (FX7: the merge of the source
				// with itself), whatever its source (FX9 sweep).
				return true
			case "from", "to_list", "to_sequence":
				// A source that is not sequence-backed (a range, an
				// Iterable object, a String) is materialised: the List is
				// new (FX9 sweep).
				return l.builtCollection(f.Object, depth+1) || l.nonSeqElem(f.Object) != nil
			}
		case *parse.IdentExpr:
			switch f.Name.Name {
			case "where", "select", "distinct", "distinct_by", "skip", "take", "take_while", "skip_while",
				"flat_map", "chunk", "windows", "group_by", "reverse", "to_set":
				// The free form of a Core operation building a new
				// collection, as its method form (FX9 sweep: the free
				// `reverse(xs)` lent to a call was never dropped).
				return l.coreOpCall(x)
			case "to_list", "to_sequence":
				return l.coreOpCall(x) && len(x.Args) == 1 &&
					(l.builtCollection(x.Args[0].Value, depth+1) || l.nonSeqElem(x.Args[0].Value) != nil)
			}
			switch f.Name.Name {
			case "keys", "values", "intersect", "difference",
				// Query's sorts are lowered by the compiler (no body):
				// the sorted copy is new (#1209, the free form).
				"order_by", "order_by_descending", "then_by", "then_by_descending":
			default:
				return false
			}
			sym := l.calleeSym(x)
			if sym == nil || sym.Kind == check.SymBuiltin || sym.Decl == nil {
				return true
			}
			fd, ok := sym.Decl.(*parse.FunctionDecl)
			return ok && !hasBody(fd)
		}
	}
	return false
}

// listConcat reports x as a List `&` (lowerConcat's seq_concat), not a
// String's or a Parser sequence's.
func (l *lowerer) listConcat(x *parse.ConcatExpr) bool {
	ti := l.cr.TypeOf[x.Left]
	return ti != nil && ti.Kind == check.TkSequence
}

// dropSeq gives back one reference to the List, Set or Map v, freeing it
// with the references its slots hold (by its own descriptor, seq_free) at
// the last: a collection's drop that needs no static type.
func (l *lowerer) dropSeq(v value) {
	if v.reg == "" || (v.ty != "ptr" && v.ty != "i64") {
		return
	}
	l.ensureStoreHelpers()
	l.ensureExtern("@brava_rt_seq_free")
	p := coerce(l.b, v, "ptr")
	last := l.b.FreshReg()
	l.b.Emit("%s = call i1 @brava_store_drop(ptr %s)", last, p)
	fr, dn := l.b.FreshLabel("seq_drop_free"), l.b.FreshLabel("seq_drop_done")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", last, fr, dn)
	l.b.StartBlock(fr)
	l.emitRTCall("void @brava_rt_seq_free(ptr %s)", p)
	l.b.Emit("br label %%%s", dn)
	l.b.StartBlock(dn)
}

// panicRecordTree reports a type of the PanicRecord tree (§15.8.2, §17.26):
// the groups PanicRecord, PanicRecordInfo and PanicSuppressed, which the
// runtime builds (runtimeRecord) and holders count (finding #1371).
func (l *lowerer) panicRecordTree(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkGroup {
		return false
	}
	gl, ok := l.layoutForTypeInfo(ti)
	if !ok || !gl.runtimeRecord {
		return false
	}
	switch gl.typeName {
	case "PanicRecord", "PanicRecordInfo", "PanicSuppressed", "PanicInfo":
		return true
	}
	return false
}

// externalClass reports a `class C is external` type (its storage and
// operations are the runtime's: StringOps' StringBuilder), declared in this
// unit or a consumed package.
func (l *lowerer) externalClass(ti *check.TypeInfo) bool {
	if ti == nil || ti.Kind != check.TkClass {
		return false
	}
	if v, ok := l.extClass[ti]; ok {
		return v
	}
	ext := false
	crs := []*check.CheckResult{l.cr}
	for _, e := range l.externs {
		if e.CR != nil {
			crs = append(crs, e.CR)
		}
	}
	for _, cr := range crs {
		if sym := cr.DeclaringSymbolForType(ti); sym != nil {
			if cd, ok := sym.Decl.(*parse.ClassDecl); ok {
				ext = cd.External
				break
			}
		}
	}
	if l.extClass == nil {
		l.extClass = map[*check.TypeInfo]bool{}
	}
	l.extClass[ti] = ext
	return ext
}

// fieldsHold reports whether the fields walk of the class or group ti
// (heldWalkFnF with fields) gives back anything: a field that holds a
// reference, a Releasable field's storage or a boxed generic field. An
// object whose fields hold nothing is freed at its last drop; any other
// joins the release queue with that walk (R-00-PERF-4).
func (l *lowerer) fieldsHold(ti *check.TypeInfo) bool {
	gl, _ := l.layoutForTypeInfo(ti)
	for _, f := range ti.Fields {
		ft := l.instFieldType(ti, f.Type)
		if bx, ok := gl.fieldIndex(f.Name); ok && l.boxedField(gl, bx, ft) {
			return true
		}
		if ft != nil && ft.Kind == check.TkClass && len(ft.Params) == 0 && l.implementsReleasable(ft) {
			return true
		}
		if l.holdsEnds(ft, 0) {
			return true
		}
	}
	return false
}

// holdsChanEnd reports whether a value of type ti is, or can hold, a
// channel end. Dropping the last end is observable (a channel closes:
// R-13-CLIFE-2, -3, -7), so such a value is released whole at its last
// drop — iteratively, by the release queue, never recursively — rather
// than a bounded piece at a time (R-00-PERF-4; Runtime/release.brava).
func (l *lowerer) holdsChanEnd(ti *check.TypeInfo) bool {
	return ti != nil && (l.chanEndSide(ti) >= 0 || l.chanEndNested(ti))
}

// releaseObjectFn is the runtime function that queues a dead object or
// variant of type ti: brava_rt_release_object_now when it can hold a
// channel end (holdsChanEnd), else brava_rt_release_object.
func (l *lowerer) releaseObjectFn(ti *check.TypeInfo) string {
	fn := "@brava_rt_release_object"
	if l.holdsChanEnd(ti) {
		fn = "@brava_rt_release_object_now"
	}
	l.ensureExtern(fn)
	return fn
}

// noteHeldWalk records a walk the lowerer generated: its calls need no
// test (p6Quiet), and p6Infer checks that it raises nothing.
func (l *lowerer) noteHeldWalk(sym string) {
	if l.heldWalkSyms == nil {
		l.heldWalkSyms = map[string]bool{}
	}
	l.heldWalkSyms[sym] = true
}
