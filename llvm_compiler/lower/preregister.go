package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// walkPackage drives the two-pass walks. For a program-unit it iterates
// the single file's top-level decls with empty package prefix; for a
// true package it iterates Public, then Internal, then Private with
// the package leaf name as prefix — matching the pre-2.1 walk over a
// synthesized PackageDecl.
func (l *lowerer) walkPackage(pkg *parse.Package, fn func(*lowerer, parse.Node, string)) {
	if pkg.IsProgramUnit {
		for _, d := range pkg.Files[0].Decls {
			fn(l, d, "")
		}
		return
	}
	// A provider unit (`package X provides P`) mangles its members
	// under the consumer name P, so its definitions satisfy the symbols
	// P's `is separate` slots declared (brief 80, §12.14).
	mangleName := pkg.Name
	if len(pkg.Provides) > 0 {
		mangleName = pkg.Provides[len(pkg.Provides)-1].Name
	}
	for _, e := range pkg.Public {
		fn(l, e.Decl, mangleName)
	}
	for _, e := range pkg.Internal {
		fn(l, e.Decl, mangleName)
	}
	for _, e := range pkg.Private {
		fn(l, e.Decl, mangleName)
	}
}

// preregisterDecl walks the AST and records every function's mangled
// name and return type. Call-site lowering uses this table so the
// order of declarations in source does not matter.
func (l *lowerer) preregisterDecl(n parse.Node, pkg string) {
	switch d := n.(type) {
	case *parse.PackageDecl:
		inner := manglePackageName(d)
		for _, m := range d.Decls {
			l.preregisterDecl(m, inner)
		}
	case *parse.ClassDecl:
		l.preregisterClass(d, l.cr)
		for _, m := range d.Public {
			l.preregisterDecl(m, pkg)
		}
		for _, m := range d.Private {
			l.preregisterDecl(m, pkg)
		}
	case *parse.GroupDecl:
		l.preregisterGroup(d, l.cr, nil)
	case *parse.TypeDecl:
		// Union types — build a per-variant tagged struct layout and
		// emit a named LLVM type for each. Other TypeDecl bodies (enum,
		// range, exact, approx, named) need no layout: they resolve to
		// scalar or pointer types directly. Brief 49 / finding #40.
		if ub, ok := d.Body.(*parse.UnionTypeBody); ok {
			l.preregisterUnion(d, ub, l.cr)
		}
	case *parse.FunctionDecl:
		if universeStub(d) {
			break
		}
		mangled := ir.Mangle(l.manglePkg(pkg), d.Name.Name)
		if sym := externSymName(d); sym != "" {
			mangled = "@" + sym
		}
		retType := ir.LLVMType(returnType(l.cr, d))
		// If a function with this name is already registered BY THIS
		// UNIT, we have overloads. Suffix both with their parameter types.
		// A same-named function of an imported package (registered by
		// registerExternPkg under the bare key) is not an overload of this
		// one: the symbol a package defines depends only on its own
		// declarations, never on which packages the importer happened to
		// load first (finding #531). The local declaration takes the bare
		// key; calls to the imported one resolve through funcByDecl.
		prev, exists := l.knownFuncs[d.Name.Name]
		exists = exists && l.localFuncNames[d.Name.Name]
		if l.localFuncNames == nil {
			l.localFuncNames = make(map[string]bool)
		}
		l.localFuncNames[d.Name.Name] = true
		if exists {
			// Re-suffix the previous entry if it hasn't been suffixed yet.
			if prev.overloadDecl != nil && l.funcByDecl[prev.overloadDecl].mangled == prev.mangled {
				prevSuffix := paramTypeSuffix(l.cr, prev.overloadDecl)
				prev.mangled = ir.Mangle(l.manglePkg(pkg), d.Name.Name) + prevSuffix
				l.knownFuncs[d.Name.Name] = prev
				l.funcByDecl[prev.overloadDecl] = prev
			}
			suffix := paramTypeSuffix(l.cr, d)
			newMangled := mangled + suffix
			// If param-type suffix alone collides, append "_ret_<retType>"
			// to both entries to disambiguate.
			if prev.mangled == newMangled {
				prevRet := prev.retType
				if prevRet == "" {
					prevRet = "void"
				}
				prev.mangled = prev.mangled + "_ret_" + prevRet
				l.knownFuncs[d.Name.Name] = prev
				if prev.overloadDecl != nil {
					l.funcByDecl[prev.overloadDecl] = prev
				}
				retSuffix := retType
				if retSuffix == "" {
					retSuffix = "void"
				}
				newMangled = newMangled + "_ret_" + retSuffix
			}
			// If still colliding with any registered function, add a
			// numeric disambiguator.
			if l.mangledExists(newMangled) {
				for seq := 2; ; seq++ {
					candidate := fmt.Sprintf("%s_%d", newMangled, seq)
					if !l.mangledExists(candidate) {
						newMangled = candidate
						break
					}
				}
			}
			entry := funcEntry{
				mangled:       newMangled,
				retType:       retType,
				intrinsicName: d.IntrinsicName,
				intrinsicArgs: d.IntrinsicArgs,
				overloadDecl:  d,
			}
			l.funcByDecl[d] = entry
		} else {
			entry := funcEntry{
				mangled:       mangled,
				retType:       retType,
				intrinsicName: d.IntrinsicName,
				intrinsicArgs: d.IntrinsicArgs,
				overloadDecl:  d,
			}
			l.knownFuncs[d.Name.Name] = entry
			l.funcByDecl[d] = entry
		}
	case *parse.GatewayDecl:
		// This unit defines its gateways' callback bridges (#438).
		for _, m := range d.Decls {
			if cb, ok := m.(*parse.CallbackDecl); ok {
				if l.localCallbacks == nil {
					l.localCallbacks = map[*parse.CallbackDecl]bool{}
				}
				l.localCallbacks[cb] = true
			}
		}
		// each member's binding: the checker may resolve a call to the
		// member's FunctionDecl (one with a contract) or to its
		// ExternalFunction projection; the call is the binding's either way
		for _, m := range d.Decls {
			if fd, ok := m.(*parse.FunctionDecl); ok {
				for _, fn := range d.Funcs {
					if fn.Span == fd.Span && fn.Name.Name == fd.Name.Name {
						if l.gatewayBinding == nil {
							l.gatewayBinding = map[*parse.FunctionDecl]*parse.ExternalFunction{}
						}
						l.gatewayBinding[fd] = fn
					}
				}
			}
		}
		for _, fn := range d.Funcs {
			mangled := l.gatewayCallee(fn) // finding #421
			retType := ir.LLVMType(gatewayReturnType(l.cr, fn))
			entry := funcEntry{mangled: mangled, retType: retType}
			if fd := gatewayIntrinsicDecl(d, fn.Name.Name); fd != nil {
				entry.intrinsicName = fd.IntrinsicName
				entry.gatewayIntrinsic = true
				entry.intrinsicArgs = fd.IntrinsicArgs
			}
			l.knownFuncs[fn.Name.Name] = entry
		}
		// The gateway's own groups and unions of Brava types (a gateway
		// keeps ordinary state as any unit does) get their layouts as a
		// package's do; extern.go does the same for an imported gateway.
		for _, m := range d.Decls {
			switch gd := m.(type) {
			case *parse.GroupDecl, *parse.TypeDecl:
				l.preregisterDecl(gd, "")
			}
		}
		// Provider gateway (`gateway X provides P`, finding #210): its
		// bodied functions fill P's `is separate` slots, so they mangle
		// under the consumer name P — preregister each so call sites in
		// their bodies resolve and the linker binds the slots.
		if len(d.Provides) > 0 {
			consumer := d.Provides[len(d.Provides)-1].Name
			for _, m := range d.Decls {
				if fd, ok := m.(*parse.FunctionDecl); ok && fd.Body != nil {
					l.preregisterDecl(fd, consumer)
				}
			}
		} else if len(d.Name) > 0 {
			// Ordinary gateway (§16.2): its bodied functions are Brava
			// functions mangled under the gateway name, callable as
			// `Gw.f(...)` (finding #497).
			gw := d.Name[len(d.Name)-1].Name
			for _, m := range d.Decls {
				if fd, ok := m.(*parse.FunctionDecl); ok && fd.Body != nil {
					l.preregisterDecl(fd, gw)
				}
			}
		}
	}
}

// registerBuiltinLayouts installs groupLayouts for universe-declared
// groups that have no AST node and therefore never flow through
// preregisterGroup. Without these entries, lowerMember's fast path
// misses for receivers typed as one of these universe groups and the
// fallback runtime dictionary lookup (brava_rt_field_get) mismatches
// the runtime's flat struct layout, crashing at runtime.
//
// Currently only PanicInfo qualifies — its layout is fixed by
// brava_rt_panic_info_new in panic_info.brava (5 slots × 8 bytes =
// 40 bytes; offsets per §15.2). Finding #75 M2.
func (l *lowerer) registerBuiltinLayouts() {
	l.groupLayouts["PanicInfo"] = groupLayout{
		typeName:      "PanicInfo",
		fieldNames:    []string{"source", "line", "stack", "utc_microseconds", "suppressed"},
		fieldTypes:    []string{"ptr", "i64", "ptr", "i64", "ptr"},
		runtimeRecord: true,
	}
	l.b.Mod.AddTypeDecl("%PanicInfo = type { ptr, i64, ptr, i64, ptr }")
	// §17.26 (finding #1295): the info a PanicRecord carries is its own
	// bounded type, laid out as the PanicInfo is; its suppressed entries are
	// PanicSuppressed groups (source, line, payload_image).
	l.groupLayouts["PanicRecordInfo"] = groupLayout{
		typeName:      "PanicRecordInfo",
		fieldNames:    []string{"source", "line", "stack", "utc_microseconds", "suppressed"},
		fieldTypes:    []string{"ptr", "i64", "ptr", "i64", "ptr"},
		runtimeRecord: true,
	}
	l.b.Mod.AddTypeDecl("%PanicRecordInfo = type { ptr, i64, ptr, i64, ptr }")
	l.groupLayouts["PanicSuppressed"] = groupLayout{
		typeName:      "PanicSuppressed",
		fieldNames:    []string{"source", "line", "payload_image"},
		fieldTypes:    []string{"ptr", "i64", "ptr"},
		runtimeRecord: true,
	}
	l.b.Mod.AddTypeDecl("%PanicSuppressed = type { ptr, i64, ptr }")
	// R-15-SINK-5: the PanicRecord the scheduler sends on panic_to
	// (sched_panic_record: payload_type, payload_image, info, annotations).
	l.groupLayouts["PanicRecord"] = groupLayout{
		typeName:      "PanicRecord",
		fieldNames:    []string{"payload_type", "payload_image", "info", "annotations"},
		fieldTypes:    []string{"ptr", "ptr", "ptr", "ptr"},
		runtimeRecord: true,
	}
	l.b.Mod.AddTypeDecl("%PanicRecord = type { ptr, ptr, ptr, ptr }")
	// R-15-SINK-4: the SinkResult a sink returns (outcome, annotations, exit_code).
	l.groupLayouts["SinkResult"] = groupLayout{
		typeName:   "SinkResult",
		fieldNames: []string{"outcome", "annotations", "exit_code"},
		fieldTypes: []string{"ptr", "ptr", "{i1, i64}"},
	}
	l.b.Mod.AddTypeDecl("%SinkResult = type { ptr, ptr, {i1, i64} }")
	// R-15-REG-2: the SinkOptions a registration may carry (priority, and the
	// budget as a count of microseconds, from a Clock Duration).
	l.groupLayouts["SinkOptions"] = groupLayout{
		typeName:   "SinkOptions",
		fieldNames: []string{"priority", "budget"},
		fieldTypes: []string{"i64", "i64"},
	}
	l.b.Mod.AddTypeDecl("%SinkOptions = type { i64, i64 }")
	// A SinkResult or SinkOptions value is built by the program and is a
	// group value like any other: counted in its Store header (R-00-PERF-3,
	// D-RC-1), released by its last holder (a sink's result by the adapter
	// that applies it, sinkResultAdapter).
	for _, n := range []string{"SinkResult", "SinkOptions"} {
		ti := check.UniverseSinkRecord(n)
		gl := l.groupLayouts[n]
		gl.counted = true
		l.groupLayouts[n] = gl
		if l.layoutByType == nil {
			l.layoutByType = make(map[*check.TypeInfo]groupLayout)
		}
		if l.layoutOwner == nil {
			l.layoutOwner = make(map[string]*check.TypeInfo)
		}
		l.layoutByType[ti] = gl
		l.layoutOwner[n] = ti
	}
	// #289 A1 — §15.6 panic catalogue value-form layouts. Each
	// constructible group is a flat record of String (ptr) descriptor
	// fields; the universe TypeInfo (check/universe.go) carries the
	// matching field schema. Lets `Panic.<Kind>(field=…)` lower via
	// lowerConstructor and field reads resolve.
	for _, g := range []struct {
		name   string
		fields []string
	}{
		{"IndexOutOfRange", []string{"index", "length"}},
		{"EmptyCollection", []string{"operation", "container"}},
		{"RangeOverflow", []string{"value", "target_type"}},
		{"DivisionByZero", []string{"numerator", "divisor_type"}},
	} {
		types := make([]string, len(g.fields))
		for i := range types {
			types[i] = "ptr"
		}
		// a catalogue value is a group value like any other: counted in
		// its Store header (D-RC-1), its String fields released by its
		// last holder's drop, as SinkResult / SinkOptions above
		gl := groupLayout{
			typeName:   g.name,
			fieldNames: g.fields,
			fieldTypes: types,
			counted:    true,
		}
		l.groupLayouts[g.name] = gl
		if ti := check.PanicCatalogueValueForm(g.name); ti != nil {
			l.layoutByType[ti] = gl
			l.layoutOwner[g.name] = ti
		}
		l.b.Mod.AddTypeDecl(fmt.Sprintf("%%%s = type { %s }",
			g.name, strings.Join(types, ", ")))
	}
	// SinkTimeout's value form (§15.8.5): its sink's name and its budget,
	// a Clock Duration stored as its microseconds (as SinkOptions')
	stl := groupLayout{
		typeName:   "SinkTimeout",
		fieldNames: []string{"sink_name", "budget"},
		fieldTypes: []string{"ptr", "i64"},
		counted:    true,
	}
	l.groupLayouts["SinkTimeout"] = stl
	l.b.Mod.AddTypeDecl("%SinkTimeout = type { ptr, i64 }")
	if ti := check.PanicCatalogueValueForm("SinkTimeout"); ti != nil {
		l.layoutByType[ti] = stl
		l.layoutOwner["SinkTimeout"] = ti
	}
	// Deadlock's value form (§17.26, R-13-DET-7): `{call}`, the ordinal of
	// the DeadlockCall (Join 0, Send 1, Receive 2). The scheduler raises it
	// with one of three immutable records in the runtime's static block
	// (sched_raise_deadlock), so a handler borrows it (runtimeRecord).
	dl := groupLayout{
		typeName:      "Deadlock",
		fieldNames:    []string{"call"},
		fieldTypes:    []string{"i8"}, // an enumeration is stored as its byte ordinal
		runtimeRecord: true,
	}
	l.groupLayouts["Deadlock"] = dl
	l.b.Mod.AddTypeDecl("%Deadlock = type { i8 }")
	if ti := check.PanicCatalogueValueForm("Deadlock"); ti != nil {
		l.layoutByType[ti] = dl
		l.layoutOwner["Deadlock"] = ti
	}
}

// registerBuiltinResultLayout installs the variant layouts for the
// built-in Result(T, E) union. It runs before the user-decl walk and
// reserves the `Result` layout prefix for Core's Result by identity
// (builtinResultPrefixKey, finding #1263): a program's own `type Result`
// (legal to declare, ambiguous to name bare, R-12-COLL-2) is an ordinary
// union whose layouts live under its own TypeInfo and another prefix
// (unionLayoutPrefix), never in Core's `Result.Ok` / `Result.Err` keys.
// The bare `Ok` / `Err` keys stay a user union's when it declares them
// (its record overwrites them, as before).
//
// Result has no AST TypeDecl, so preregisterUnion never sees it. Without
// these layouts, `Ok(x)` / `Err(x)` matched no construction arm and
// lowered to `ret ptr null`; the case dispatch fell to a null-pointer
// value-compare; and `r.value` / `r.error` dereferenced null — the
// finding #229 segfault. With them, construction, brava_rt_variant_tag
// dispatch and payload GEP all run through the union machinery.
//
// Result is the one truly-generic union (Result(Score, String),
// Result(Index, Error), … all share one named LLVM struct), so the
// payload is a single uniform i64 slot rather than a per-instantiation
// type: every Brava value lowers to i64-or-ptr; ptr payloads (String,
// references) are ptrtoint'd in at construction and inttoptr'd back at
// the typed field read (lowerMember coerces the load to the checker's
// resolved field type).
// builtinResultPrefixKey holds Core's Result's place in unionPrefix: the
// built-in Result has no union TypeInfo of its own in a module (each
// BuildUniverse makes a fresh one, and its instances are copies), so the
// reservation is this key's.
var builtinResultPrefixKey = &check.TypeInfo{Kind: check.TkContract}

func (l *lowerer) registerBuiltinResultLayout() {
	if l.unionLayouts == nil {
		l.unionLayouts = map[*check.TypeInfo]map[string]variantLayout{}
		l.unionPrefix = map[*check.TypeInfo]string{}
	}
	l.unionPrefix[builtinResultPrefixKey] = "Result"
	okVL := variantLayout{
		typeName: "Result_Ok_var", unionName: "Result", variantName: "Ok", builtinResult: true,
		tag: 0, tagTy: unionTagTypeN(2), fieldNames: []string{"value"}, fieldTypes: []string{"i64"},
		counted:        true, // its instances are counted (resultInst, finding #854)
		fieldTypeInfos: []*check.TypeInfo{nil},
		generic:        true, // each instance has its own (resultVariant)
	}
	errVL := variantLayout{
		typeName: "Result_Err_var", unionName: "Result", variantName: "Err", builtinResult: true,
		tag: 1, tagTy: unionTagTypeN(2), fieldNames: []string{"error"}, fieldTypes: []string{"i64"},
		counted:        true, // its instances are counted (resultInst, finding #854)
		fieldTypeInfos: []*check.TypeInfo{nil},
		generic:        true, // each instance has its own (resultVariant)
	}
	l.variantLayouts["Ok"] = okVL
	l.variantLayouts["Err"] = errVL
	l.variantLayouts["Result.Ok"] = okVL
	l.variantLayouts["Result.Err"] = errVL
	l.b.Mod.AddTypeDecl("%Result_Ok_var = type { i8, i64 }")
	l.b.Mod.AddTypeDecl("%Result_Err_var = type { i8, i64 }")
}

// preregisterGroup records the struct layout for a non-parameterised
// group and emits a named LLVM type declaration into the module header.
// Parameterised groups (Params non-empty) are skipped — they are
// instantiated lazily and handled via the runtime helper path.
//
// fieldDefaults is populated from the AST `*parse.GroupDecl.Fields[i]
// .Default` slot (paired by name with the resolved TypeInfo's field
// order). The CheckResult TypeInfo strips the AST default expressions,
// so the layout has to consult the parser's GroupDecl directly. Brief
// 51 / finding #42 gap A — used by lowerConstructor to apply declared
// defaults to omitted slots.
//
// Brief 53: parametric groups (len(d.Params) > 0) are no longer
// skipped — TkTypeParam-typed fields lower to i64 (the uniform
// parametric slot width) and a single layout entry serves every
// instantiation. See LLVMType in lower/ir/types.go for the rationale.
// constInits maps a package's constant names to their initialiser
// expressions, used to pre-resolve a field default that is a bare
// constant reference (see preregisterGroup). nil for the program's own
// groups, whose constant Refs are already in l.cr.
func (l *lowerer) preregisterGroup(d *parse.GroupDecl, cr *check.CheckResult, constInits map[string]parse.Expr) {
	sym := cr.Symbols[d]
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkGroup {
		return
	}
	ti := sym.Type
	if len(ti.Fields) == 0 {
		// A group that declares no field is an object like any other
		// (R-00-PERF-3, finding #976): an empty layout, the Store header
		// only, counted and released by its last holder.
		if len(d.Fields) == 0 && len(d.Params) == 0 {
			l.registerLayout(ti, groupLayout{typeName: d.Name.Name})
		}
		return
	}
	// Index AST defaults by field name so we tolerate any ordering
	// discrepancy between ti.Fields and d.Fields. In practice they
	// match source order, but the lookup-by-name path is robust.
	astDefaults := make(map[string]parse.Expr, len(d.Fields))
	for _, fd := range d.Fields {
		if fd.Default != nil {
			astDefaults[fd.Name.Name] = fd.Default
		}
	}
	var names []string
	var types []string
	defaults := make([]parse.Expr, 0, len(ti.Fields))
	for _, f := range ti.Fields {
		names = append(names, f.Name)
		ft := "i64" // default
		if f.Type != nil {
			ft = ir.LLVMType(f.Type)
		}
		types = append(types, ft)
		def := astDefaults[f.Name] // nil if no default
		// #289 A3 gap a: an imported group's default `field = CONSTANT`
		// (e.g. SystemManifest's `quanta_limit = SYSTEM_SERVICE_QUANTA_LIMIT`)
		// references a package constant whose Ref is absent from the
		// imported CheckResult (.bravai-loaded CRs carry resolved
		// TypeInfo, not the group body's Refs), so lowering it at a
		// consumer construction site folds the ident to zero. Substitute
		// the constant's own initialiser (a literal — the §14.3.2
		// per-build default), which lowers correctly against any CR.
		if id, ok := def.(*parse.IdentExpr); ok && constInits != nil {
			if init, found := constInits[id.Name.Name]; found {
				def = init
			}
		}
		defaults = append(defaults, def)
	}
	l.registerLayout(ti, groupLayout{
		typeName:      d.Name.Name,
		fieldNames:    names,
		fieldTypes:    types,
		fieldDefaults: defaults,
		inlineCaps:    l.inlineGroupCaps(d, ti),
		inlineTags:    l.inlineFieldTags(ti),
		generic:       len(d.Params) > 0,
	})
}

// packageConstInits builds a name→initialiser map of a package's public
// and internal constants, for pre-resolving constant-valued group field
// defaults across the import boundary (#289 A3 gap a).
func packageConstInits(pkg *parse.Package) map[string]parse.Expr {
	if pkg == nil {
		return nil
	}
	m := map[string]parse.Expr{}
	add := func(entries []parse.PackageEntry) {
		for _, e := range entries {
			if cd, ok := e.Decl.(*parse.ConstDecl); ok && cd.Init != nil {
				m[cd.Name.Name] = cd.Init
			}
		}
	}
	add(pkg.Public)
	add(pkg.Internal)
	return m
}

// preregisterClass registers the struct layout for a class and emits
// the LLVM type declaration, mirroring preregisterGroup for groups.
//
// Class fields live as *parse.TypedVarDecl entries in d.Private; the
// AST default is the TypedVarDecl.Init slot. Brief 51 populates
// fieldDefaults the same way as groups so class constructors that
// omit a defaulted field write the declared initialiser into the
// slot rather than leaving garbage memory.
//
// Brief 53: parametric classes (len(d.Params) > 0) are no longer
// skipped — TkTypeParam-typed fields lower to ptr (matching
// LLVMType's default for the parametric kind). One layout entry
// serves every instantiation; receivers of all instantiated forms
// share the same struct shape, and the boundaries between concrete
// types and the parametric slot are handled by coerce() at the
// constructor (store) and member-access (load) sites.
//
// Finding #50: the resolver populates class field types against a
// scope that does NOT bind the class's type parameters (see
// check/resolve.go ClassDecl arm), so a field declared as
// `value: T` resolves to BadType inside the registered TypeInfo.
// Detect type-param references via the AST and treat them as
// uniform-ptr parametric slots when building the layout.
func (l *lowerer) preregisterClass(d *parse.ClassDecl, cr *check.CheckResult) {
	sym := cr.Symbols[d]
	if sym == nil || sym.Type == nil {
		return
	}
	ti := sym.Type
	if len(ti.Fields) == 0 {
		// A class that declares no field has an empty layout (R-00-PERF-3,
		// finding #976): counted, or linear when it is Releasable
		// (R-00-RC-9), as a class with fields is; its release frees the
		// store (finding 2237). A collection class and the runtime's
		// CancelToken cell keep their own representation.
		if len(d.Params) == 0 && !check.CollectionClasses[d.Name.Name] && d.Name.Name != "CancelToken" &&
			l.declaresNoField(ti) {
			l.registerLayout(ti, groupLayout{typeName: d.Name.Name})
		}
		return
	}
	paramNames := make(map[string]bool, len(d.Params))
	for _, p := range d.Params {
		paramNames[p.Name.Name] = true
	}
	astTypes := make(map[string]parse.TypeExpr)
	astDefaults := make(map[string]parse.Expr)
	for _, m := range d.Private {
		if tv, ok := m.(*parse.TypedVarDecl); ok {
			if tv.Init != nil {
				astDefaults[tv.Name.Name] = tv.Init
			}
			if tv.Typ != nil {
				astTypes[tv.Name.Name] = tv.Typ
			}
		}
	}
	var names []string
	var types []string
	defaults := make([]parse.Expr, 0, len(ti.Fields))
	paramOf := make([]int, len(ti.Fields))
	for i, f := range ti.Fields {
		paramOf[i] = -1
		if te, ok := astTypes[f.Name]; ok {
			if nt, ok := te.(*parse.NamedType); ok && len(nt.Name) == 1 {
				for k, p := range d.Params {
					if p.Name.Name == nt.Name[0].Name {
						paramOf[i] = k
					}
				}
			}
		}
		names = append(names, f.Name)
		ft := "i64"
		if f.Type != nil && f.Type.Kind != check.TkBad &&
			f.Type.Kind != check.TkTypeParam {
			ft = ir.LLVMType(f.Type)
		} else if te, ok := astTypes[f.Name]; ok {
			if nt, ok := te.(*parse.NamedType); ok && len(nt.Name) == 1 &&
				paramNames[nt.Name[0].Name] {
				ft = "ptr" // parametric field — uniform ptr slot.
			}
		} else if f.Type != nil && f.Type.Kind == check.TkTypeParam {
			ft = "ptr"
		}
		types = append(types, ft)
		defaults = append(defaults, astDefaults[f.Name])
	}
	l.registerLayout(ti, groupLayout{
		typeName:      d.Name.Name,
		fieldNames:    names,
		fieldTypes:    types,
		fieldDefaults: defaults,
		inlineCaps:    l.inlineClassCaps(d, ti),
		inlineTags:    l.inlineFieldTags(ti),
		generic:       len(d.Params) > 0,
		paramOf:       paramOf,
	})
}

// registerLayout records the layout of the group or class ti and emits
// its LLVM type declaration (`%Name = type { ... }`). A second type of
// the same name — a group of that name in another imported package —
// keeps the first one's bare-name entry and gets the LLVM name
// `%Name.N` (a dot is legal in an LLVM identifier); layoutByType resolves each TypeInfo to its own layout.
func (l *lowerer) registerLayout(ti *check.TypeInfo, gl groupLayout) {
	name := gl.typeName
	gl.counted = ti != nil && (ti.Kind == check.TkClass || ti.Kind == check.TkGroup)
	if ti != nil && len(gl.fieldNames) > 0 {
		// The cell layout (value-representation step 4, cell_layout.go):
		// fields at their storage, in check.CellLayoutOf's order.
		if len(ti.Fields) != len(gl.fieldNames) {
			panic(fmt.Sprintf("lower: layout of %s: %d fields for %d declared", name, len(gl.fieldNames), len(ti.Fields)))
		}
		tis := make([]*check.TypeInfo, len(ti.Fields))
		for i, f := range ti.Fields {
			if f.Name != gl.fieldNames[i] {
				panic(fmt.Sprintf("lower: layout of %s: field %d is %s, declared %s", name, i, gl.fieldNames[i], f.Name))
			}
			tis[i] = f.Type
		}
		cell := check.CellLayoutOf(ti, cellTarget)
		gl.slots, gl.storeTypes, gl.storeSigned, gl.storeNone = planCell(cell, gl.fieldNames, tis, gl.fieldTypes, 0)
		gl.align = cell.Align
	}
	if l.layoutByType == nil {
		l.layoutByType = make(map[*check.TypeInfo]groupLayout)
	}
	if prev, ok := l.layoutByType[ti]; ok && prev.typeName != "" {
		// Re-registration of the same type: refresh it in place.
		gl.typeName = prev.typeName
		l.layoutByType[ti] = gl
		if prev.typeName == name {
			l.groupLayouts[name] = gl
		}
		return
	}
	if owner, taken := l.layoutOwner[name]; taken && owner != ti && ti != nil {
		n := 2
		for {
			cand := fmt.Sprintf("%s.%d", name, n)
			if _, used := l.layoutOwner[cand]; !used {
				gl.typeName = cand
				break
			}
			n++
		}
	} else {
		l.groupLayouts[name] = gl
	}
	if l.layoutOwner == nil {
		l.layoutOwner = make(map[string]*check.TypeInfo)
	}
	l.layoutOwner[gl.typeName] = ti
	if ti != nil {
		l.layoutByType[ti] = gl
	}
	// The object's reference count (R-00-PERF-3, findings #746, #846) is
	// the Store header's (D-RC-1, phase P2), in front of the fields.
	fields := strings.Join(cellStructTypes(gl.slots, gl.storeTypes, 0), ", ")
	if gl.slots == nil {
		fields = strings.Join(gl.fieldTypes, ", ")
	}
	for _, c := range gl.inlineCaps {
		if c != 0 {
			fields += ", " + inlineBlockType(c)
		}
	}
	l.b.Mod.AddTypeDecl(fmt.Sprintf("%%%s = type { %s }", gl.typeName, fields))
}

// preregisterUnion records a tagged struct layout for every member of
// a union type and emits a named LLVM type for each. Variant typeName
// uses the variant's own unqualified name suffixed with `_var`; the
// first field is the i64 discriminant (source-order index in the
// declaring UnionTypeBody.Members list) and the remaining fields are
// the declared payload in source order. Nullary variants (e.g.
// `Quit`) get a layout with just the tag. Brief 49 / finding #40.
func (l *lowerer) preregisterUnion(d *parse.TypeDecl, ub *parse.UnionTypeBody, cr *check.CheckResult) {
	// Pull resolved per-variant payload TypeInfos from the union's
	// TypeInfo when available. resolveTypeExpr at resolve.go:1284 fills
	// in TypeInfo.Cases[i].Fields[j].Type for every variant payload.
	var resolvedCases []check.UnionCase
	if sym := cr.Symbols[d]; sym != nil && sym.Type != nil &&
		sym.Type.Kind == check.TkUnion {
		resolvedCases = sym.Type.Cases
	}
	prefix, shared, ok := l.unionLayoutPrefix(d.Name.Name, cr.Symbols[d])
	if !ok {
		return // this union's layouts are registered already
	}
	var ut *check.TypeInfo
	if sym := cr.Symbols[d]; sym != nil && sym.Type != nil && sym.Type.Kind == check.TkUnion {
		ut = sym.Type
	}
	// A variant-list union whose every payload field is a scalar is
	// counted (finding #853): its values carry a holder count in the
	// eight bytes before the tag (allocVariant), and the last holder's
	// drop frees them. One whose payload holds a reference stays
	// uncounted: its payload's references are not walked.
	// A generic union is counted through its instances (countedUnion);
	// an erased payload field is walked as its instance's argument.
	counted := ut != nil
	generic := ut != nil && len(ut.Params) > 0
	var recorded []string
	record := func(key string, vl variantLayout) {
		for _, ft := range vl.fieldTypes {
			if ft == "" {
				counted = false
			}
		}
		// A reference payload field (finding #854) is released per tag
		// by the last holder's drop; an erased one is not walked.
		if len(vl.fieldTypeInfos) != len(vl.fieldTypes) {
			counted = false
		}
		for _, fti := range vl.fieldTypeInfos {
			if fti == nil || fti.Kind == check.TkBad || (!generic && hasTypeParam(fti)) {
				counted = false
			}
		}
		if ut != nil {
			l.unionLayouts[ut][vl.variantName] = vl
		}
		if shared {
			l.variantLayouts[key] = vl
		}
		recorded = append(recorded, key)
	}
	defer func() {
		if !counted {
			return
		}
		if l.unionCounted == nil {
			l.unionCounted = map[*check.TypeInfo]bool{}
		}
		l.unionCounted[ut] = true
		for name, vl := range l.unionLayouts[ut] {
			vl.counted = true
			l.unionLayouts[ut][name] = vl
		}
		if shared {
			for _, key := range recorded {
				vl := l.variantLayouts[key]
				vl.counted = true
				l.variantLayouts[key] = vl
			}
		}
	}()
	for i, m := range ub.Members {
		// Qualify the LLVM struct name with the parent union to avoid
		// collisions when two unions in the same module declare a
		// variant with the same bare name (legal under qualified
		// access, per R-05-BARE-2-pos_run).
		typeName := prefix + "_" + m.Name.Name + "_var"
		// Build LLVM type strings for payload fields. The tag slot is
		// the narrowest storage holding the member count, at offset 0
		// (design 2.2, plan step 7).
		var fieldNames []string
		var fieldTypes []string
		var fieldTypeInfos []*check.TypeInfo
		tagTy := unionTagTypeN(len(ub.Members))
		llvmFields := []string{tagTy}
		for j, f := range m.Fields {
			fieldNames = append(fieldNames, f.Name.Name)
			ft := "i64"
			var fti *check.TypeInfo
			// Prefer the resolver's TypeInfo (handles user-defined
			// range / group / class types); fall back to the
			// best-effort syntactic mapping for builtins.
			if i < len(resolvedCases) && j < len(resolvedCases[i].Fields) &&
				resolvedCases[i].Fields[j].Type != nil &&
				resolvedCases[i].Fields[j].Type.Kind != check.TkBad {
				fti = resolvedCases[i].Fields[j].Type
				ft = ir.LLVMType(fti)
			} else if f.Typ != nil {
				if ti := typeExprToTypeInfo(f.Typ); ti != nil && ti.Kind != check.TkBad {
					fti = ti
					ft = ir.LLVMType(ti)
				} else if nt, ok := f.Typ.(*parse.NamedType); ok && len(nt.Name) > 0 {
					// User-defined payload type (group / class / range)
					// whose TypeInfo the resolver carried on the declaring
					// TypeDecl, not on the union's TypeInfo.Cases — so
					// resolvedCases missed (an imported union's Cases are
					// empty; the variants live on the AST). Resolve it by
					// name against the owning CheckResult so a cross-package
					// two-hop read `subject.payload.field` can recover the
					// payload group's layout (finding #197 — folded #195
					// sub-scope; without it the second hop drops to the
					// corrupting runtime-hashtable field_get path).
					if alias := l.lookupTypeSymbol(nt.Name[len(nt.Name)-1].Name, cr); alias != nil {
						fti = alias
						ft = ir.LLVMType(alias)
					}
				}
			}
			fieldTypes = append(fieldTypes, ft)
			fieldTypeInfos = append(fieldTypeInfos, fti)
			llvmFields = append(llvmFields, ft)
		}
		// A union of existing types (`A | B`, R-05-SYNTAX-1): the
		// member's value is the whole payload, one slot of the member
		// type's LLVM type — a nested union member is its tagged ptr
		// (R-05-COMPOSE-3). Registered under the qualified key only: a
		// type may be a member of several unions, each with its own tag.
		if !ub.VariantList {
			var mti *check.TypeInfo
			if i < len(resolvedCases) {
				mti = resolvedCases[i].Type
			}
			if mti == nil || mti.Kind == check.TkBad {
				if m.Name.Name != "" {
					mti = l.lookupAnyTypeSymbol(m.Name.Name, cr)
				}
			}
			ft := "i64"
			if mti != nil && mti.Kind != check.TkBad {
				if t := ir.LLVMType(mti); t != "" {
					ft = t
				}
			}
			vl := variantLayout{
				typeName:       typeName,
				unionName:      d.Name.Name,
				variantName:    m.Name.Name,
				tag:            int64(i),
				tagTy:          tagTy,
				fieldNames:     []string{"_payload"},
				fieldTypes:     []string{ft},
				fieldTypeInfos: []*check.TypeInfo{mti},
				member:         true,
			}
			vl.planPayload()
			record(d.Name.Name+"."+m.Name.Name, vl)
			l.b.Mod.AddTypeDecl(fmt.Sprintf("%%%s = type { %s, %s }", typeName, tagTy, vl.storeTy(0)))
			continue
		}
		// Type-alias variant fallback: when the member declares no
		// fields BUT a same-named type symbol exists in the resolver
		// (e.g. `type Number is Index | Score` where Index is itself
		// a range type), add a single synthetic payload slot whose
		// type is the alias's LLVM type. This carries the scalar
		// payload across union-typed assignments — the wrap happens
		// at TypedVarDecl in stmt.go. Pure nullary variants (`Quit`)
		// have no aliased type and keep their tag-only layout.
		// Brief 49 / finding #40.
		if len(m.Fields) == 0 {
			if aliasTI := l.lookupTypeSymbol(m.Name.Name, cr); aliasTI != nil &&
				aliasTI.Kind != check.TkUnion {
				ft := ir.LLVMType(aliasTI)
				fieldNames = append(fieldNames, "_payload")
				fieldTypes = append(fieldTypes, ft)
				fieldTypeInfos = append(fieldTypeInfos, aliasTI)
				llvmFields = append(llvmFields, ft)
			}
		}
		vl := variantLayout{
			typeName:       typeName,
			unionName:      d.Name.Name,
			variantName:    m.Name.Name,
			tag:            int64(i),
			tagTy:          tagTy,
			fieldNames:     fieldNames,
			fieldTypes:     fieldTypes,
			fieldTypeInfos: fieldTypeInfos,
		}
		// The payload fields at their storage, in check's order
		// (value-representation step 4, cell_layout.go).
		vl.planPayload()
		llvmFields = append([]string{tagTy}, cellStructTypes(vl.slots, vl.storeTypes, 1)...)
		// Two keys for the same layout:
		//   - bare variant name (`Move`, `Quit`) — used when the
		//     resolver flattened the variant via brief-21 D4a;
		//   - qualified `<UnionName>.<VariantName>` — used by the
		//     qualified-form callers (`Cmd.Quit`, `ResultA.Ok`).
		// On bare-name collision between two unions the qualified
		// key is the authoritative path; the bare key wins last-
		// write semantics (R-05-BARE-2 flags ambiguous bare uses as
		// E_NAME_AMBIGUOUS at compile time so the bare-key collision
		// never propagates to a lowered call site).
		// A BoundedList payload field is stored in the variant's block
		// (finding #852); the declaration alone decides, so every module
		// agrees on the layout.
		anyInline := false
		caps := make([]int64, len(fieldTypeInfos))
		for k, fti := range fieldTypeInfos {
			if k < len(m.Fields) {
				caps[k] = l.inlineFieldSlots(fti)
			}
			if caps[k] != 0 {
				anyInline = true
				llvmFields = append(llvmFields, inlineBlockType(caps[k]))
			}
		}
		if anyInline {
			vl.inlineCaps = caps
			vl.inlineTags = make([]int, len(caps))
			for k, fti := range fieldTypeInfos {
				vl.inlineTags[k] = listSlotTag(fti)
			}
		}
		record(m.Name.Name, vl)
		record(d.Name.Name+"."+m.Name.Name, vl)
		l.b.Mod.AddTypeDecl(fmt.Sprintf("%%%s = type { %s }",
			typeName, strings.Join(llvmFields, ", ")))
	}
}

// lookupAnyTypeSymbol is lookupTypeSymbol including union types (a
// nested union member, R-05-COMPOSE-1).
func (l *lowerer) lookupAnyTypeSymbol(name string, cr *check.CheckResult) *check.TypeInfo {
	if ti := l.lookupTypeSymbol(name, cr); ti != nil {
		return ti
	}
	for _, sym := range cr.Symbols {
		if sym != nil && sym.Kind == check.SymType && sym.Name == name && sym.Type != nil {
			return sym.Type
		}
	}
	return nil
}

// lookupTypeSymbol returns the TypeInfo for a Brava type symbol
// known by name in the current CheckResult. Used by preregisterUnion
// to detect type-alias variant members (`Number is Index | Score`,
// where Index resolves to a SymType for the range alias) so the
// generated variant struct can carry a payload slot of the alias's
// LLVM type. Returns nil if no SymType with that name is registered.
func (l *lowerer) lookupTypeSymbol(name string, cr *check.CheckResult) *check.TypeInfo {
	// Universe / built-in scalars.
	if ti, ok := check.BuiltinTypes()[name]; ok && ti.Kind != check.TkUnion {
		return ti
	}
	// User-defined type declarations.
	for _, sym := range cr.Symbols {
		if sym != nil && sym.Kind == check.SymType && sym.Name == name &&
			sym.Type != nil && sym.Type.Kind != check.TkUnion {
			return sym.Type
		}
	}
	return nil
}

// unionLayoutPrefix returns the LLVM name prefix for the variant structs
// of the union name declared by sym, and whether the union also owns the
// string keys of variantLayouts (the first union of that name does). ok
// is false when this union's layouts are registered already. A union of
// a name another union took gets the prefix `name.N` (finding #535).
func (l *lowerer) unionLayoutPrefix(name string, sym *check.Symbol) (prefix string, shared, ok bool) {
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkUnion {
		return name, true, true
	}
	ut := sym.Type
	if l.unionLayouts == nil {
		l.unionLayouts = map[*check.TypeInfo]map[string]variantLayout{}
		l.unionPrefix = map[*check.TypeInfo]string{}
	}
	if _, done := l.unionLayouts[ut]; done {
		return "", false, false
	}
	taken := map[string]bool{}
	for _, p := range l.unionPrefix {
		taken[p] = true
	}
	prefix = name
	for n := 2; taken[prefix]; n++ {
		prefix = fmt.Sprintf("%s.%d", name, n)
	}
	l.unionPrefix[ut] = prefix
	l.unionLayouts[ut] = map[string]variantLayout{}
	return prefix, prefix == name, true
}

// unionVariantLayout returns the layout of variant name of the union ut
// when ut's layouts are registered.
func (l *lowerer) unionVariantLayout(ut *check.TypeInfo, name string) (variantLayout, bool) {
	if ut == nil {
		return variantLayout{}, false
	}
	vl, ok := l.unionLayouts[ut][name]
	return vl, ok
}

// gatewayIntrinsicDecl returns the `is intrinsic` declaration of the
// gateway function name, or nil (finding #709).
func gatewayIntrinsicDecl(gw *parse.GatewayDecl, name string) *parse.FunctionDecl {
	for _, m := range gw.Decls {
		if fd, ok := m.(*parse.FunctionDecl); ok && fd.Name.Name == name && fd.IntrinsicName != "" {
			return fd
		}
	}
	return nil
}

// universeStub reports a body-less, non-external declaration whose name
// the universe binds as a function stub: the typing surfaces package
// Collections writes down for `append`, `count`, `contains`, …
// (R-17-COLL-3). Such a declaration is never registered or emitted;
// calls to the name lower through the universe collection dispatch
// (#759).
func universeStub(fd *parse.FunctionDecl) bool {
	if fd.Body != nil || fd.IsSeparate || fd.IsExternal || fd.IntrinsicName != "" || externSymName(fd) != "" {
		return false
	}
	return check.BuiltinFunctionNames()[fd.Name.Name]
}
