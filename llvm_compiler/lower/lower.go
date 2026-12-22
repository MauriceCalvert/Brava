// Package lower implements Pass 6 of the Brava LLVM compiler: AST-to-
// LLVM-IR lowering. The package uses `lower/ir` as its thin IR builder
// and reads resolved types from `check.CheckResult`. The design is
// specified in llvm_compiler/07_lowering.md.
//
// The first-cut lowering is pragmatic: it emits a well-formed module
// header, declares the runtime externs every program uses, and
// produces a function body for every function with an LLVM-typed
// signature. Statement and expression lowering handles the arithmetic
// and control-flow core; higher-level operations (generics, closures,
// gateway FFI, concurrency) emit stub calls into the runtime.
//
// File layout (finding #129 stage 2 -- topical split):
//
//   - lower.go        -- package entry, *lowerer struct, ExternPkg,
//     LowerWithExterns / Lower, top-level
//     declaration dispatcher, errorf / mangledExists.
//   - preregister.go  -- two-pass walk: walkPackage + preregisterDecl
//     and the per-type preregister helpers
//     (preregisterGroup, preregisterClass,
//     preregisterUnion) plus registerBuiltinLayouts
//     and lookupTypeSymbol.
//   - layout.go       -- struct / variant field layouts, layoutForObject,
//     emitSizeof, baseTypeName, release-function
//     lookup, paramTypeSuffix.
//   - extern.go       -- extern registration (registerExternPkg /
//     registerExternDecl), the runtimeExterns map,
//     ensureExtern, externParamTypes, and the
//     emitRTCall / emitRTCallAssign call emitters.
//   - strings.go      -- LLVM string-literal interning + emission of
//     the per-module string table.
//   - panic.go        -- emitPanicMsg.
//   - decl.go         -- top-level declaration lowering (functions,
//     groups, classes, constants); every function body is
//     emitted from its OIR (oir_auto.go, oir_emit*.go,
//     oir_p6*.go): the old statement lowering is deleted
//     (docs/implement/rc_migration_plan.md P11).
//   - stmt_support.go -- the range checks, compound operators and
//     typed raise the emitter shares with the expression
//     lowering.
//   - held.go         -- what a type holds (counted parts) and the
//     per-type walks and descriptors' children functions.
//   - derived.go      -- derived-class equality / comparison synthesis.
//   - intrinsic_privileged.go -- privileged intrinsics that need AST
//     access (method_address, Panic.register*).
//   - expr.go         -- expression dispatcher (lowerExprV / lowerExpr)
//     plus cross-category helpers.
//   - expr_atom.go    -- atom expressions: literals, identifiers, unary,
//     concat.
//   - expr_binary.go  -- binary expressions with overflow / div-zero /
//     shift-bounds guards.
//   - call.go         -- call dispatcher (lowerCall); per-callee-kind
//     arms live in call_intrinsic.go, call_convert.go,
//     call_variant.go, and call_map.go.
//   - expr_member.go  -- member access and safe navigation.
package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/facts"
	"bravac/lower/ir"
	"bravac/parse"
)

// ExternPkg pairs a parsed stdlib *parse.Package with the CheckResult
// produced when the stdlib was compiled. The user-program lowerer needs
// both: the Package supplies the FunctionDecl AST nodes (used as
// funcByDecl keys), and the CheckResult supplies the resolved Symbols
// from which parameter and return types are read. Symbols are
// populated per-package during each compileParsed pass, so the user
// CheckResult does not carry stdlib type information — every extern
// must thread its own CR.
//
// Brief 45: produced by the driver from ctx.compiledFiles for every
// isStdlib compile that the user's `use Pkg` chain pulled in; passed
// to LowerWithExterns for the user-program lower.
type ExternPkg struct {
	Pkg *parse.Package
	CR  *check.CheckResult
	// IsProvider marks a package whose object is compiled locally and
	// joins this build's link set as a bound provider — a §12.14 manifest
	// `ProviderBinding` provider, or the manifest `panic_sink =
	// User(class_name="Pkg.Class")` floor-sink package. Such a package's
	// class methods may be EMITTED as definitions / declared by the
	// floor-deliver fragment under the same consumer-mangled name, so
	// registerExternClassMethods must skip them to avoid a duplicate
	// `declare`/`define` collision (finding #262 FLOOR blocker). Set by the
	// driver (collectStdlibExterns) from ctx.Manifest.
	IsProvider bool
	// IsLibrary marks a package of the standard library (loaded from the
	// --stdlib root), whose class functions may share a name with a
	// compiler-provided operation the lowerer dispatches itself. A user
	// package's class functions always bind to their bodies (finding
	// #700: a user class's `insert` / `to_sequence` were unknown).
	IsLibrary bool
	// IsRuntime marks another unit of the language runtime, in a runtime
	// build (Options.Runtime): its functions link as `@brava_rt_<name>`,
	// like this unit's own.
	IsRuntime bool
}

// Lower walks the resolved AST and returns the LLVM IR text for the
// module. The returned string is a valid .ll file; the driver pipes it
// to `opt` and `llc` to produce object code.
//
// The pass makes two walks. The first pre-registers every function's
// mangled name and return type so call sites can link against them
// without forward declarations. The second walk emits the actual
// function bodies.
//
// Brief 15 stage 2.1: signature now takes *parse.Package. Program-unit
// inputs (no `package` declaration) walk Files[0].Decls with empty
// package prefix; true packages walk Public/Internal/Private with
// Name as prefix. The byte-equivalence guarantee is that the emitted
// IR matches the pre-2.1 output for every existing single-file and
// multi-file package; the baseline captured at
// runs/dev/lower_refactor_baseline/ documents the audit set.
//
// Brief 45: thin wrapper over LowerWithExterns(pkg, cr, nil). Pass
// extern packages via LowerWithExterns when the user program needs to
// link against stdlib bodies.
func Lower(pkg *parse.Package, cr *check.CheckResult) string {
	return LowerWithExterns(pkg, cr, nil)
}

// LowerWithExterns is Lower with explicit linkage against pre-compiled
// stdlib packages. Each ExternPkg's Public FunctionDecls are pre-
// registered into the user lowerer's funcByDecl and knownFuncs tables
// (under the qualified key `<Pkg>_<name>`) and a `declare <retType>
// @brava_<Pkg>_<name>(<params>)` line is emitted into the user module
// header. The user IR's call sites then lower to direct
// `call @brava_<Pkg>_<name>(...)` instructions backed by those
// declares; lld-link resolves the symbols against the stdlib .obj
// produced by the driver in the same invocation.
//
// Brief 45: brought up in service of finding #45 (single-file pipeline
// did not link stdlib bodies; every package-call site collapsed to
// vZero). Private and Internal stdlib functions are not linkable from
// outside; intrinsic functions have no LLVM definition to link
// against. Both are skipped during extern registration.
func LowerWithExterns(pkg *parse.Package, cr *check.CheckResult, externs []ExternPkg) string {
	return LowerWithTarget(pkg, cr, externs, "")
}

// LowerWithTarget is LowerWithExterns with an explicit build-target
// triple used to fold the Platform package's compile-time constants
// (finding #123 M1). The driver passes ctx.Manifest.TargetTriple; the
// no-triple callers (Lower / LowerWithExterns, used by tests and the
// irvalidate tool) pass "" and Platform members fold against the
// fallback little-endian x86_64 / EmbeddedNone shape.
//
// This is the historical string-only entry point: it discards the
// lowerer's diagnostics. The driver uses LowerWithTargetErrors instead.
func LowerWithTarget(pkg *parse.Package, cr *check.CheckResult, externs []ExternPkg, targetTriple string) string {
	ll, diags := LowerWithTargetErrors(pkg, cr, externs, targetTriple)
	if ll == "" && len(diags) > 0 {
		// a refusal: no module was made, and these callers have no
		// diagnostics to report it by
		panic(Refusal(diags[0]))
	}
	return ll
}

// LowerWithTargetErrors is LowerWithTarget that additionally returns the
// lowerer's accumulated diagnostics (l.errors) alongside the emitted IR.
//
// Finding #265: every l.errorf site appends to l.errors, but until this
// entry point existed no driver path read the slice — the string-only
// wrappers (Lower / LowerWithExterns / LowerWithTarget, used by tests and
// the irvalidate tool) discard it. A construct that hit an l.errorf site
// therefore emitted no instruction, folded to a zero/null placeholder, and
// compiled "successfully" while going silently wrong at runtime. The driver
// calls this variant and surfaces the slice as W_LOWER warnings under
// --warn-lowering — the first phase of the ramp toward a hard E_LOWER once
// every exposed fold has its own fix (the surfacing is off by default so the
// existing fixture suite stays green until then).
func LowerWithTargetErrors(pkg *parse.Package, cr *check.CheckResult, externs []ExternPkg, targetTriple string) (string, []string) {
	return LowerWithOptions(pkg, cr, externs, targetTriple, Options{})
}

// LowerWithOptions is LowerWithTargetErrors with the lowering options
// (Options; the zero value is the default path).
//
// A function the compiler does not lower (a refusal of the OIR builder,
// the insertion pass or the emitter: Refusal) is a compile error: the
// result is no module and the refusal as the unit's diagnostic, which the
// driver reports as E_LOWER (finding #1275). Any other panic is an
// internal error of the compiler and stays one.
func LowerWithOptions(pkg *parse.Package, cr *check.CheckResult, externs []ExternPkg, targetTriple string, opts Options) (ll string, diags []string) {
	defer func() {
		if r := recover(); r != nil {
			rf, ok := r.(Refusal)
			if !ok {
				panic(r)
			}
			ll, diags = "", []string{string(rf)}
		}
	}()
	if opts.OIRExport != "" {
		// inert: reads pkg and cr, writes only the export
		exportOIR(pkg, cr, opts)
	}
	moduleName := pkg.DirPath
	if pkg.IsProgramUnit {
		moduleName = pkg.Files[0].Name
	}
	// Carry the build-target triple onto the emitted module so a
	// --target build is genuinely target-tagged (finding #189: the
	// multi-target float bit-identity harness diffs the float-computation
	// IR across two --target builds). The datalayout stays the default —
	// strict-FP f64 lowering is datalayout-independent, and the harness
	// runs at --stop-after-ir, not codegen.
	m := ir.NewModuleWithConfig(moduleName, ir.ModuleConfig{Target: targetTriple})
	// every promise the module prints is a facts value (section 4)
	m.Lint = true
	m.Mode = opts.Promises
	m.Runtime = opts.Runtime
	m.Denied = deniedAccessors()
	set := opts.InstructionSet
	if set == "" {
		set = facts.DefaultInstructionSet
	}
	m.Features = facts.Target{Triple: m.Triple, Set: set}.Features()
	l := &lowerer{
		programUnit:     pkg.IsProgramUnit,
		cr:              cr,
		b:               ir.NewBuilder(m),
		knownFuncs:      make(map[string]funcEntry),
		funcByDecl:      make(map[*parse.FunctionDecl]funcEntry),
		declaredExterns: make(map[string]bool),
		groupLayouts:    make(map[string]groupLayout),
		variantLayouts:  make(map[string]variantLayout),
		stringIdx:       make(map[string]int),
		targetTriple:    targetTriple,
		externs:         externs,
		unitTag:         symbolComponent(pkg.Name),
		testKeep:        opts.TestKeep,
	}
	if opts.DebugInfo {
		l.debug = newDebugInfo(m, pkg, externs, opts)
	}
	if opts.Runtime {
		// the package's symbol component is its leaf (manglePackageName)
		leaf := pkg.Name
		if i := strings.LastIndex(leaf, "."); i >= 0 {
			leaf = leaf[i+1:]
		}
		l.runtime, l.runtimePkg = true, leaf
		l.runtimeEntry = opts.RuntimeEntry
		l.platformEntries = opts.PlatformEntries
	}
	l.debugMode = opts.DebugMode && !l.runtime
	l.proven = opts.Proven
	// The lowerer sees no proof records, so it may not omit the run-time
	// form of a proof obligation (R-00-VERIFY-11): contract checks are
	// evaluated in every build. The runtime declares no such clauses.
	l.contractChecks = !l.runtime
	l.initOIRAuto(pkg, opts)
	l.debugHeap = opts.DebugHeap
	l.testCellAlign = opts.TestCellAlign
	l.testInlineValues = opts.TestInlineValues
	l.rtFacts, l.recordOut = opts.RuntimeFacts, opts.RecordOut
	if l.rtFacts == nil && !l.runtime {
		l.rtFacts = testRuntimeFacts
	}
	l.keepWideBoxes = opts.KeepWideBoxes
	for _, ext := range externs {
		l.registerExternPkg(ext)
	}
	l.registerBuiltinLayouts()
	l.usesTasks = startsTasks(pkg)
	// Built-in Result layout (finding #229) — before the user walk: it
	// holds the `Result` prefix by identity, so a program's own `type
	// Result` is a union of its own under another prefix (#1263).
	l.registerBuiltinResultLayout()
	l.walkPackage(pkg, (*lowerer).preregisterDecl)
	// Register imported aggregate layouts AFTER the local walk so a
	// locally-declared type wins on an unqualified-name clash; the
	// presence guard in registerExternTypes preserves that precedence.
	// Without this, cross-package construction / field read / case-
	// dispatch of an imported group or union falls to the fragile
	// runtime-hashtable / missing-layout path (finding #197 b/c/d).
	for _, ext := range externs {
		l.registerExternTypes(ext)
	}
	// Finding #262 — register a consumed stdlib CLASS's public static
	// methods (e.g. Concurrent.Duration.seconds / to_seconds) so a
	// consumer call links against the stdlib body instead of folding to
	// vZero. Runs AFTER the local preregister walk so the per-method
	// collision guards can see locally-registered symbols.
	for _, ext := range externs {
		l.registerExternClassMethods(ext)
	}
	// Brief 46: synthesise `_eq` / `_lt` for groups deriving Equatable /
	// Comparable. Runs after preregisterDecl so the group struct layouts
	// (and any user-supplied call targets) are already registered;
	// emitDerivedFuncs runs after the body walk so nested-group
	// recursion targets resolve.
	l.preregisterDerived(pkg)
	declFile := map[parse.Node]string{}
	for _, f := range pkg.Files {
		for _, d := range f.Decls {
			declFile[d] = f.Name
		}
	}
	if v := CheckMemorySyscalls(pkg.Files); len(v) > 0 {
		panic("lower: " + strings.Join(v, "; "))
	}
	l.lowerBodies(pkg, declFile)
	if l.debug != nil {
		l.prepareDebugQueueEdits(pkg)
	}
	l.drainGenericInstances()
	if opts.testAfterBodies != nil {
		opts.testAfterBodies(l)
	}
	l.emitDerivedFuncs()
	l.emitUnionEqFuncs()
	l.emitNestedFuncs()
	l.emitPanicFormatters()
	l.emitFrameTable()
	l.oirAutoFinish() // (before p6Helpers: an old-path frame the census let through is refused there)
	// (before the status pass: a constant's store may define the held
	// walks its descriptor names, whose calls the pass rewrites)
	l.emitConstantStores(pkg)
	// a constant's store defines the held walks of its descriptors, and a
	// walk of a typed List (a String field) queues the RuntimeCollections
	// instance that frees it: lower what the stores queued (finding #2441)
	if len(l.genericQueue) > 0 {
		l.drainGenericInstances()
		l.oirAutoFinish()
	}
	if l.debug != nil && !l.runtime {
		l.emitDebugStructuredWriters(pkg)
	}
	if l.p6() {
		l.p6TextToFuncs() // (the text helpers that call status functions: oir_p6_status.go)
		l.p6Helpers()
	}
	if l.runtime {
		l.emitRuntimeImageData()
	}
	l.emitLoadConfig()
	// (every function is emitted; before the status pass reads the calls)
	l.dropUnusedEnsureWrappers()
	l.emitCodeAddresses() // (before the status pass, which reads them)
	l.emitStackChecks()
	l.orderNumberedRegs() // (LLVM numbers unnamed values in definition order: stack_check.go)
	if l.p6() {
		l.p6Infer(pkg) // (after the stack checks: their StackExhausted is a raise)
		var plain map[string]string
		if l.runtime {
			plain = l.runtimePlainSigs() // (the record's signatures, before the status ABI)
		}
		l.p6StatusPass(pkg) // (the status ABI: oir_p6_status.go)
		l.boxResultPromises()
		l.p6WordGone() // (no panic word remains, R11a)
		l.runtimeFacts(plain)
	}
	l.lazyCoroutines() // (the coroutine bodies' final form: lazy.go)
	l.registerDebugVariantDescriptors(pkg)
	l.emitCheckHelpers() // (after p6Infer: the assertions leave C4 and the status ABI as they are)
	l.emitStringTable()
	l.emitFrameTableRemainder()
	l.emitUsed()
	l.emitFrameMarks()
	if l.debug != nil {
		if l.runtime {
			l.emitDebuggerTaskLayout(pkg)
		} else {
			l.emitDebuggerConstants(pkg)
			l.emitDebugEditSource(pkg)
		}
		l.debug.finish(m)
	}
	return m.String(), l.errors
}

// typedTemp is an owned argument temporary and its type (typedTemps).
type typedTemp struct {
	v  value
	ti *check.TypeInfo
}

// mutSlot records the alloca register and LLVM type of a mutable variable.
type mutSlot struct {
	reg string // the alloca register (e.g. "%3")
	ty  string // the element type (e.g. "i64", "ptr")
}

// groupLayout records the declaration-order struct layout of one
// non-parameterised group. Populated during preregisterDecl; consulted
// by lowerConstructor, lowerMember, and lowerAssign.
//
// fieldDefaults parallels fieldNames / fieldTypes: entry i is the AST
// default expression for fieldNames[i], or nil when the field has no
// declared default. Populated by preregisterGroup / preregisterClass
// from the *parse.GroupDecl / *parse.ClassDecl directly (not from the
// CheckResult TypeInfo, which strips the AST). Consulted by
// lowerConstructor to write the default into any omitted slot — brief
// 51 / finding #42 gap A.
type groupLayout struct {
	typeName      string       // LLVM named type: the group's unqualified name
	fieldNames    []string     // field names in declaration order
	fieldTypes    []string     // LLVM type strings in the same order
	fieldDefaults []parse.Expr // declared default exprs (nil if no default)
	// inlineCaps parallels fieldNames: a non-zero entry is the capacity
	// of a bounded List field stored inline in the object (#839 stage
	// 4); the field's ptr slot points at its block, which follows the
	// declared fields.
	inlineCaps []int64
	// inlineTags parallels inlineCaps: the slot tag of the element type of
	// each inline field (finding #1540)
	inlineTags []int
	// counted: the value is counted in its Store header (findings #746,
	// #846; D-RC-1) and acquired with its descriptor (allocObject). A
	// built-in layout fixed by the runtime (PanicInfo, the panic
	// catalogue) is not.
	counted bool
	// runtimeRecord: a universe record the runtime builds in a block it
	// owns (PanicInfo, PanicRecord: the task's reserved panic block and
	// panic_to record, R-14-NOALLOC-7); a program borrows it and never
	// constructs it. It has no count of its own until P6 gives it its
	// header (docs/implement/rc_migration_plan.md P6).
	runtimeRecord bool
	// slots, storeTypes and storeSigned give each field (declaration
	// order) its index in the LLVM struct, its type there and whether a
	// load of it sign-extends (the cell layout of value-representation
	// step 4, cell_layout.go); nil for a layout whose struct is in
	// declaration order at the working types (a runtime record).
	slots       []int
	storeTypes  []string
	storeSigned []bool
	// storeNone gives, for a field of an optional scalar held with NONE in
	// a niche (cellStoreType, plan step 7), the pattern that is NONE
	storeNone []uint64
	// generic marks the layout of a generic group or class's declaration
	// (value-representation step 5, inst_layout.go): each instance has a
	// cell of its own (instanceLayout), so no field of this one is ever
	// addressed (slot panics); paramOf gives, per field, the index of
	// the type parameter a class field's declaration names (-1 for any
	// other field), for a field the resolver left untyped (finding #50).
	generic bool
	paramOf []int
	// instKey is an instance layout's key (instanceLayout), "" otherwise.
	instKey string
	// align is the cell's alignment, its layout's (check.CellLayoutOf),
	// which allocObject asks the Store for (value-representation step 6);
	// 0 for a layout planned without one (at most 16).
	align int
}

// variantLayout records the tagged struct layout of one union variant.
// Brief 49 / finding #40 — every union variant struct begins with its
// discriminant at offset 0, at the tag's narrow width (tagTy, plan step
// 7); declared payload fields follow.
// Nullary variants (e.g. `Quit`) carry only the tag.
type variantLayout struct {
	// typeName is the LLVM named struct (e.g. "Move_var", "Quit_var").
	typeName string
	// unionName is the parent union type's unqualified name.
	unionName string
	// variantName is the variant's unqualified name (matches the map key).
	variantName string
	// tag is the source-order index of this variant in the union's
	// Members list (0-based discriminant value).
	tag int64
	// tagTy is the LLVM type of the tag at offset 0, the narrowest
	// storage holding the union's member count (unionTagTypeN; design
	// 2.2): i8 up to 256 members, i32 beyond.
	tagTy string
	// builtinResult marks the layouts of Core's Result(T, E), known by
	// identity, never by the name `Result` (finding #1263): a program's
	// union of the same name is its own union.
	builtinResult bool
	// member marks a member of a union of existing types (`A | B`):
	// the single `_payload` slot holds the member type's value.
	member bool
	// fieldNames are the declared payload field names in source order.
	// Empty for nullary variants. The synthetic `_tag` slot is implicit;
	// field i in this list lives at struct index slot(i) (cell_layout.go).
	fieldNames []string
	// fieldTypes parallels fieldNames with LLVM type strings.
	fieldTypes []string
	// counted: the value carries a holder count in the eight bytes
	// before the tag (allocVariant; finding #853).
	counted bool
	// fieldTypeInfos parallels fieldNames with the resolver's Brava
	// TypeInfo for each payload field (nil when unavailable). Used by
	// layoutForObject to resolve the group/class layout of an aggregate
	// payload field read through a chained `subject.f.g` access inside a
	// when-arm (finding #195): the LLVM type is a bare `ptr`, so only the
	// TypeInfo carries the field's group/class name.
	fieldTypeInfos []*check.TypeInfo
	// inlineCaps parallels fieldNames: a non-zero entry is the capacity
	// of a BoundedList payload field stored in the variant's own block
	// (finding #852), one [4+Capacity x i64] block per such field after
	// the payload fields.
	inlineCaps []int64
	inlineTags []int // the slot tag of each inline field (finding #1540)
	// slots, storeTypes and storeSigned: as groupLayout's, for the
	// payload fields (the tag at struct index 0).
	slots       []int
	storeTypes  []string
	storeSigned []bool
	// storeNone gives, for a field of an optional scalar held with NONE in
	// a niche (cellStoreType, plan step 7), the pattern that is NONE
	storeNone []uint64
	// generic marks the declaration's layout of a variant of Core's
	// Result(T, E): each instance has its own (resultVariant,
	// inst_layout.go), so no payload field of this one is addressed.
	generic bool
	// align: as groupLayout's, the payload's cell alignment
	// (check.CellPayloadLayout), which allocVariant asks the Store for.
	align int
}

// narrowedVarInfo records that a `case` subject identifier is narrowed
// to a specific union variant inside a when-arm. ptr is the variant
// struct pointer; vl is its layout. lowerMember reads a payload field
// `obj.f` by GEP into struct index (fieldIndex(f) + 1) (finding #195).
type narrowedVarInfo struct {
	ptr string
	vl  variantLayout
}

// lowerer holds per-file state for the lowering walk.
type lowerer struct {
	// lazy generators (lazy.go): the helpers are in the module; the
	// coroutine bodies awaiting their final form; the body being emitted
	lazyDone        bool
	lazyFillDone    bool
	lazyCollectDone bool
	lazyCoros       []lazyCoro
	lazyBody        bool
	// provenAssigned caches, per function, the names its statements assign (proven_range.go).
	provenAssigned map[*parse.FunctionDecl]provenScan
	// provenDeclared: the module declares @brava.proven (declareProven)
	provenDeclared bool
	// intrinsicArgs are the metadata strings of the intrinsic binding being
	// lowered (`is intrinsic "name" "arg"`): the symbol of a runtime-only
	// brava.code_address / brava.link_word (R-16-INTR-16)
	intrinsicArgs     []string
	releasableExt     map[releasableKey]bool // implementsReleasable, of consumed packages' classes
	tryReceiveRefDone bool                   // tryReceiveRefFn emitted
	// cbOwns: the program unit names a pull callback whose ring owns its
	// values (programOwnsCallbacks, #1261); cbOwnsKnown once computed
	cbOwns, cbOwnsKnown bool
	// putDone, when set, is called by emitCollPutRaw right after a Map
	// put's kernel call, before the entries are ordered: the OIR's
	// propagation by return ends the part of the instruction that holds
	// the put's cells (they are in the Map from there) and starts the
	// one that holds a persistent put's new Map (#1223)
	putDone func(r value)
	// oirSeqOfs: the operands of Core collection calls the OIR
	// materialises as Lists (prim:seq-of, oirSeqOf, #1181)
	oirSeqOfs  map[parse.Expr]seqOfInfo
	oirSeqCall map[*parse.CallExpr]map[parse.Expr]bool
	oirFree    map[*parse.CallExpr]*parse.CallExpr // oirFreeForm's, one per method call
	// litDest is the inline block a Set or Map literal fills instead of
	// a fresh seq (finding #855).
	packTIs     map[string]*check.TypeInfo // the pack types of `yield a, b` streams (packTI)
	litDest     string
	litDestCall *parse.CallExpr // the literal litDest is for
	litDestTI   *check.TypeInfo // the type of the block litDest names (literalTI)
	// groupFrameCall / groupFrameDest: the group constructor call that
	// builds its value in a frame slot (finding #845).
	groupFrameCall *parse.CallExpr
	groupFrameDest string
	// curSret is the result block of a result-slot variant; sretCall /
	// sretDest are the pending call rewritten to one (finding #839).
	curSret  string
	sretCall *parse.CallExpr
	sretDest string
	// curReuse: the function being emitted is a template constructor's
	// in-place variant `<symbol>$reuse` (finding #2256, rebind.go).
	curReuse bool
	// curSole: the function being emitted is a sole variant (sole.go,
	// finding #2285), these parameters owned; soleQueued names the
	// variants queued or emitted; instByName the generic instances by
	// symbol
	curSole    []bool
	// curBor: the function being emitted is a projection's borrowing
	// variant `<symbol>$bor` (borrow_result.go); borQueued names the ones
	// queued or emitted
	curBor    bool
	borQueued map[string]bool
	soleQueued map[string]bool
	// curVP: the function being emitted is a by-value-parameter variant
	// `<symbol>.vp` (inline_value_vp.go, sub-step 7.5); vpCache memoises
	// vpParams per declaration
	curVP   *vpState
	vpCache map[*parse.FunctionDecl][]bool
	// the `mutable` parameters of the by-value-parameter variants
	// (inline_value_vp_mut.go, sub-step 7.7): vpInfos memoises vpParams0 per
	// declaration, vpMutOK says which functions keep their writable
	// parameters (decided by dry emissions before any body is emitted),
	// vpMutResolving that the decision is under way (vpParams is then not
	// memoised), vpDry that a variant is being emitted only to be thrown away
	vpInfos        map[*parse.FunctionDecl]*vpInfo
	vpMutOK        map[*parse.FunctionDecl]bool
	vpMutResolving bool
	vpDry          *vpDryRun
	// tokenFree: brava_token_free, the free of a take's token (take.go), is
	// in the module
	tokenFree  bool
	instByName map[string]genericInstance
	// boxedSelects marks the select calls whose projection is a 128-bit
	// value, stored boxed in its result slots (finding #782).
	boxedSelects map[*parse.CallExpr]bool
	// intermediates marks the expressions that are R-02-ARITH-5
	// intermediates — operands of an operator, arguments of a conversion
	// or of abs, min, max, fma, quotient, remainder (markIntermediates):
	// an approximate result there is not range-checked (findings #672,
	// #2292).
	intermediates map[parse.Expr]bool
	// localFuncNames records the function names this unit's own
	// preregister has registered, so an imported same-named function is
	// never mistaken for a local overload (finding #531).
	localFuncNames map[string]bool
	cr             *check.CheckResult
	// localCallbacks: the callback declarations of this unit's gateways,
	// whose trampoline and channel global this module defines; any other
	// callback referenced is declared external (concurrency.go, #438).
	localCallbacks    map[*parse.CallbackDecl]bool
	declaredCallbacks map[*parse.CallbackDecl]bool
	heldWalks         map[string]string
	rcClass           map[*check.TypeInfo]bool            // holdsEnds of a class (finding #746)
	extClass          map[*check.TypeInfo]bool            // externalClass's answers
	facadeTypes       map[*check.TypeInfo]*check.TypeInfo // builtinCollection of a collection class's type
	typeDecls         map[*check.TypeInfo]parse.Node      // typeDecl
	curFd             *parse.FunctionDecl
	// callDepth counts the lowerCall frames being lowered (FX7): a value
	// converted for an argument is dropped by the innermost one.
	callDepth int
	b         *ir.Builder
	// genericInstances / genericQueue: monomorphised generic-function
	// instances emitted and pending (finding #400, generic_inst.go).
	genericInstances map[string]bool
	genericQueue     []genericInstance
	// the getters of used packages' computed constants the OIR reads
	// (oir_const.go)
	// staticLists are the static Lists of package constants emitted in
	// this module (static_const.go), by value.
	staticLists map[*check.StaticValue]staticList
	// staticWides are the static wide boxes (a delta element of a static
	// List) by scaled value, each the constant address of its global.
	staticWides map[string]string
	// staticOptBoxes are the static boxes of present optional scalars (a
	// List, Set or Map slot holding `@T` of a scalar T; finding #1090)
	staticOptBoxes map[string]string
	// foreignInstCR is the consumed package's CheckResult while one of
	// its generic instances is lowered here (lowerGenericInstance), nil
	// otherwise (finding #580).
	foreignInstCR *check.CheckResult
	// homeCR is this module's own CheckResult while foreignInstCR is set.
	homeCR *check.CheckResult
	// argDests: the destination type of an open generic call that is an
	// argument of another generic call (noteGenericArgDests)
	argDests map[parse.Expr]*check.TypeInfo
	// curInstFd: the generic function whose instance is being lowered;
	// fnClass: a function's declaring class (classDeclOf)
	curInstFd *parse.FunctionDecl
	fnClass   map[*parse.FunctionDecl]*parse.ClassDecl
	// instSubst is the type-argument substitution of the generic
	// instance being lowered (nil outside one).
	instSubst map[string]*check.TypeInfo
	// resultSubst is the type arguments of each call of a generic
	// function of several results that calls an instance: the pack's
	// layout is that of the substituted results (results_pack.go).
	resultSubst map[*parse.CallExpr]map[string]*check.TypeInfo
	// heldArgsVisiting guards heldArgsKey against a recursive generic
	// instance (finding #848).
	heldArgsVisiting map[*check.TypeInfo]bool
	// instTypes caches the generic instances instFieldType resolves.
	instTypes map[string]*check.TypeInfo
	// instLayouts are the cells of the instances of generic groups and
	// classes, by instanceLayout's key; instLayoutNames the LLVM type
	// names they took (value-representation step 5, inst_layout.go).
	instLayouts     map[string]groupLayout
	instLayoutNames map[string]bool
	// instVariants are the variant layouts of the instances of Core's
	// Result(T, E), by resultVariant's key.
	instVariants map[string]variantLayout
	// instTypeNames / instCopyNames name type arguments whose TypeInfo
	// has no declaration of its own (an overwritten type-parameter node,
	// a snapshot copy), so equal types share one instance name.
	instTypeNames map[*check.TypeInfo]string
	// instOrigParam maps each type-parameter node the instance being
	// lowered has overwritten to its parameter name (finding #857).
	instOrigParam map[*check.TypeInfo]string
	instCopyNames map[*check.TypeInfo]string
	// closures: emitted global closure records (closure.go, #322).
	closures map[string]bool
	// unsignedRegs marks the i128 registers that read unsigned
	// (wide_unsigned.go, finding #722), keyed by function and register.
	unsignedRegs map[string]bool
	// parseAdapters records the Value adapters emitted for Parse's typed
	// parsers (finding #527, parse_typed.go).
	parseAdapters map[string]bool
	// kernelRunners: the CPU runner records emitted (kernelRunnerRecord, §17.48)
	kernelRunners map[string]bool
	// groupFmtFns maps a group's name to its derived-to_string function,
	// recorded before the body is emitted so a group that holds itself
	// (through a collection or an `@` field) calls itself (finding #994).
	groupFmtFns map[string]string
	// mutSlots maps a mutable variable name to its alloca slot.
	// Populated by MutableVarDecl lowering; consulted by lowerIdent
	// and lowerAssign.
	mutSlots map[string]mutSlot
	// localBindings maps an immutable local variable name to its SSA
	// value. Populated by TypedVarDecl lowering; consulted by lowerIdent.
	localBindings map[string]value
	// exprOverride holds the values of the subexpressions of a
	// subscript-store chain while lowerIndexStore re-reads an element
	// through them (finding #562).
	exprOverride map[parse.Expr]value
	// iterTemps are the Lists materialised for the `Iterable(T)` arguments
	// of the call being lowered (bindIterable, finding #1010): the call
	// borrows them (D-RC-12) and lowerCall drops them after it.
	iterTemps []string
	// typedTemps are the owned temporaries of a call's arguments that are
	// not Lists (a Parser prebuilt into its BuiltParser slot, #1222):
	// dropped after the call by their own type's walk
	typedTemps []typedTemp
	// collecting marks the expressions bindIterable is materialising:
	// their own lowering inside it reads the source itself, not the
	// collected List the checker's CollectBinds would make of it.
	collecting map[parse.Expr]bool
	// narrowedVariants records, for the duration of a `case` when-arm,
	// that a subject identifier is narrowed to a specific union variant.
	// Keyed by the subject's name; carries the variant's struct ptr and
	// layout so lowerMember can read a narrowed-variant payload field by
	// GEP (field i at struct index slot(i), after the tag) rather than
	// the runtime field_get path, which treats the payload as a
	// dictionary and aborts IndexOutOfRange (finding #195).
	narrowedVariants map[string]narrowedVarInfo
	// narrowWholeUses: the bare references to a narrowed case subject that
	// flow into a slot of the union type (a return, a typed binding, a
	// parameter), which read the union value, not the arm's payload
	// (wholeSubjectUses, finding #893).
	narrowWholeUses map[*parse.IdentExpr]bool
	// loopVarLayouts records, for the duration of a `for elem in seq`
	// body, the group/class layout of a loop variable whose element
	// type is a known group/class. The loop binds the element as a
	// `ptr` in localBindings (correctly narrowed via inttoptr) but the
	// synthesized loop-variable IdentExpr never enters cr.TypeOf, so
	// layoutForObject cannot recover the group name from it. Without
	// this, `for p in listOfRecords … p.field` falls to the runtime
	// hashtable field_get path and panics IndexOutOfRange (finding
	// #240). Keyed by the loop variable's name; saved/restored around
	// the body so nested and sequential loops do not leak bindings.
	loopVarLayouts map[string]groupLayout
	// unitTag is the unit's package name as a symbol component: it qualifies
	// the unit's function-table entries (frameEntrySym), since a generic
	// instance one unit defines internally has its twin in other units.
	unitTag string
	// pkg is the name of the currently-surrounding package (empty at
	// top level). It is used to mangle nested function names.
	pkg string
	// stackFns: the Brava function bodies that get the R-15-CAT-8
	// prologue stack check (stack_check.go).
	stackFns []*ir.Function
	// frameBounds: every checked function and its guard's reserve, for the
	// link's frame check (emitFrameMarks)
	frameBounds []frameBound
	// boxResults: the functions whose result is a Box (3.2): a no-raise
	// one's result is `nonnull align 8` (boxResultPromises)
	boxResults map[string]bool
	// gatewayBinding: a gateway member's FunctionDecl to its
	// ExternalFunction projection (preregister)
	gatewayBinding map[*parse.FunctionDecl]*parse.ExternalFunction
	// codeAddrs: the runtime functions whose address the unit takes
	// (brava.code_address), emitted by emitCodeAddresses
	codeAddrs       map[string]bool
	platformEntries map[string]bool
	// externGatewayCR: a used package's gateway binding (registerExternGateway)
	// to that package's check result, which types it
	externGatewayCR map[*parse.ExternalFunction]*check.CheckResult
	// stackFrame: the frame bound of each function emitStackChecks gave
	// the plain prologue check (no guard), for p6StackTwins
	stackFrame map[*ir.Function]int64
	// p6Frames: the functions the OIR emitter wrote (propagation by return)
	// (oir_p6.go); every other function of the module gets p6Helpers
	p6Frames map[*ir.Function]bool
	// p6W3: the W3 facts of each OIR frame, for W3's second reading after
	// the status pass (oir_p6_status.go)
	p6W3 map[*ir.Function]w3Facts
	// p6Raises: the functions of the module p6Infer found raising
	p6Raises map[string]bool
	// p6Kinds: each function's ABI the status pass gave it (by its symbol
	// before the pass)
	p6Kinds map[string]p6Kind
	// p6Why: the raise source p6Infer found for each raising function
	p6Why map[string]string
	// p6Foreign: the symbols of foreign functions the unit binds (`is
	// external "lib" "sym"`): the platform's calling convention, no
	// raise status (oir_p6_status.go p6ExternKind)
	p6Foreign map[string]bool
	// p6TextDefs: the functions written as text in the module's globals
	// (p6TextDefined)
	p6TextDefs map[string]bool
	// heldWalkSyms: the held walks the lowerer generated (noteHeldWalk);
	// p6QuietUsed: the module's helpers a call was emitted without a test
	// for (p6Quiet), each checked by p6Infer to raise nothing
	heldWalkSyms map[string]bool
	// nakedHelpers: ensureNakedHelpers ran; fiberEntry: ensureFiberEntry ran
	nakedHelpers bool
	// storeThreadAddr: ensureStoreThreadAddr ran
	storeThreadAddr bool
	fiberEntry      bool
	p6QuietUsed     map[string]bool
	// strings is a running pool of interned string literals. Each
	// entry becomes a `@.str.N = private constant` line in the module
	// and is referenced by index from the lowered expression.
	strings   []string
	stringIdx map[string]int // O(1) lookup for internString
	// staticStrs marks the pool entries that also need a String
	// header global `@.strh.N` (staticString, finding #592).
	staticStrs map[int]bool
	// staticSubset: the static Lists of a glyph subset's text, one global
	// per (pool entry, List descriptor): its name (staticSubsetList).
	staticSubset map[string]string
	// storeHelpers: the Store's count primitives are in the module
	// (store.go, ensureStoreHelpers).
	storeHelpers bool
	// slotHelpers: brava_slot_load / brava_slot_store (slot_tag.go) are in
	// the module.
	slotHelpers bool
	// elide: inside an instruction of a versioned loop's fast copy
	// (oir.Instr.NoCheck) every check branch passes unconditionally
	elide int
	// loopReport, noLoops, loopsOff: the loop pass's switches (Options;
	// loopsOff while a function is built again without it)
	loopReport        string
	noLoops, loopsOff bool
	noIntervals       bool
	seqSlotPut        bool // @brava_seq_slot_put is defined (rt_accessors.go)
	// seqCap: a List literal of seqCap elements is being made: the seq is
	// made with room for them (seq_new_cap); seqCapUsed: it was so made
	seqCap          int
	seqCapUsed      bool
	iterCellType    bool // %brava.itercell declared (iterator.go)
	cancelTokenType bool // %brava.canceltoken declared (cancel_token.go)
	// partFns: the collection part functions emitted (store.go partFn).
	partFns map[string]bool
	// keepWideBoxes: -rc-free=counted, the boxes of 128-bit collection
	// elements are kept for the program's life (P3's revert switch).
	keepWideBoxes bool
	// storeDescs: the descriptor records of the unit, by LLVM struct
	// type (store.go, storeDescriptor).
	// descTags is the slot tag of each List descriptor record (a key of
	// the record's name in storeDescs): a site that makes a seq of the
	// record's type passes the tag instead of the runtime reading it from
	// the record (finding #1774).
	descTags   map[string]int
	storeDescs map[string]string
	// debugHeap: the unit links the guarded debug runtime (Options).
	debugHeap bool
	// testKeep: Options.TestKeep (emitUsed)
	testKeep string
	// testCellAlign: Options.TestCellAlign (emitAcquireAligned)
	testCellAlign int
	// testInlineValues: Options.TestInlineValues (inlineHeld)
	testInlineValues int
	debugMode        bool
	// proven: the unit's obligations were all discharged (Options.Proven)
	proven bool
	// contractChecks evaluates loop invariants, `'old` postconditions,
	// List insert positions and empty Range endpoints (R-00-VERIFY-11)
	contractChecks bool
	// debugBoundedSlots records only the local declarations lowered to frame blocks.
	debugBoundedSlots map[string]int64
	debugBoundedKeyed map[string]*check.TypeInfo
	// debugInvariantGroups names the groups whose invariant a debug writer checks.
	debugInvariantGroups map[string]*parse.GroupDecl
	// debugEditRefusal names the first construct that keeps a program from live edits.
	debugEditRefusal    string
	debugQueueEnqueue   map[string]debugQueueEdit
	debugBoundedQueues  map[string]debugBoundedQueue
	debugRecordSetEdits []debugCollectionEdit
	// runtime: the module is the language runtime (Options.Runtime);
	// runtimePkg is its package name, whose functions mangle under the
	// `rt` prefix (manglePkg).
	runtime    bool
	runtimePkg string
	// runtimeEntry: the runtime unit is the entry (Options.RuntimeEntry)
	runtimeEntry bool
	// rtFacts: the facts record of the runtime the unit links
	// (Options.RuntimeFacts); recordOut: the runtime's own, which the
	// runtime unit's lowering fills (Options.RecordOut).
	rtFacts   *facts.RuntimeRecord
	recordOut *facts.RuntimeRecord
	// knownFuncs maps a plain function name to the LLVM mangled name
	// we emitted for it. Call-site lowering consults the map to
	// generate `call` instructions with a real target. Unknown names
	// fall through to the runtime-call form.
	knownFuncs map[string]funcEntry
	// funcByDecl maps a specific FunctionDecl to its funcEntry. Used
	// for overloaded functions where the plain name is ambiguous.
	funcByDecl map[*parse.FunctionDecl]funcEntry
	// declaredExterns tracks which @name externs have been added to
	// the module, so ensureExtern is idempotent.
	declaredExterns map[string]bool
	// groupLayouts maps a group's unqualified name to its computed struct
	// layout. Only non-parameterised groups appear here. Used by
	// lowerConstructor, lowerMember, and lowerAssign to emit GEP instead
	// of runtime field_get/field_set.
	groupLayouts map[string]groupLayout
	// layoutByType maps a group's or class's TypeInfo to its layout.
	// Two imported packages may each declare a group of one name
	// (Html.ParseResult, Json.ParseResult): groupLayouts keeps the first
	// under the bare name, and the later one gets a distinct LLVM type
	// name; a value whose TypeInfo is known finds its own layout here.
	layoutByType map[*check.TypeInfo]groupLayout
	// layoutOwner records which TypeInfo each LLVM layout name belongs to.
	layoutOwner map[string]*check.TypeInfo
	// unionLayouts maps a union's TypeInfo to its variant layouts by
	// variant name, and unionPrefix to the LLVM name prefix its variant
	// structs use. Two imported packages may each declare a union of one
	// name whose variants share names (Html.Node, Xml.Node, finding
	// #535): variantLayouts keeps the first under the string keys, the
	// later one gets the prefix `Node.2`, and a value whose TypeInfo is
	// known dispatches and reads through its own layouts here.
	unionLayouts map[*check.TypeInfo]map[string]variantLayout
	// unionCounted marks the counted unions (variantLayout.counted).
	unionCounted map[*check.TypeInfo]bool
	// injected marks the expressions injectAlong wrapped in a new union
	// value (finding #854).
	injected    map[parse.Expr]bool
	unionPrefix map[*check.TypeInfo]string
	// layoutCodecs names the decoder / encoder functions emitted for a
	// laid-out group, class or union (§16.11, finding #570), keyed by
	// TypeInfo and direction ("dec" / "enc").
	layoutCodecs map[layoutCodecKey]string
	// layoutSlots counts the named entry-block allocas the codecs make.
	layoutSlots int
	// taskThunks counts the task entry thunks emitted (finding #586);
	// usesTasks marks a module that starts tasks (preemption points).
	taskThunks int

	// panicFmts are the payload formatters of typed panics (R-15-SINK-20):
	// one internal `ptr (ptr)` function per payload type, emitted at the end
	// of the unit and passed to brava_rt_panic_typed; the runtime calls it
	// when delivery starts.
	panicFmts    []panicFmtEntry
	curFile      string           // the source file of the top-level declaration being lowered
	lineTables   map[string][]int // per source file: the byte offset at which each line starts
	debug        *debugInfo
	panicFmtKeys map[string]string
	sinkAdapters map[string]string // deliver symbol -> its SinkResult adapter
	ftEntries    []ftEntry         // the unit's function table (frame_table.go)
	curSig       string            // the signature of the function being defined
	// siteFn is the symbol of the function being defined when it holds a
	// `panic` statement the function table names, else "": the head of the
	// call chain its raise sites record (panic_frame.go); siteNoted: the
	// raise about to be emitted had its site (and head) recorded by
	// emitPanicSite
	siteFn    string
	siteNoted bool
	// panicArmTypes: inside `when Level` (a scalar type) of a handler's `case`, the
	// panic variable's narrowed type, which the checker does not record per use.
	panicArmTypes map[string]*check.TypeInfo
	usesTasks     bool
	// oirAuto is the OIR code generation's state (oir_auto.go).
	oirAuto *oirAutoState
	// inClassDecl: lowerDecl is inside a class's members
	inClassDecl bool
	// programUnit: the unit is the program's own (no unit consumes it)
	programUnit bool
	// oirNestName: the emitted name of each function the OIR wrote, by
	// which a nested function's name is formed (oirEmitNested)
	oirNestName map[*parse.FunctionDecl]string
	// variantLayouts maps a union variant's unqualified name (e.g. "Move",
	// "Quit") to its tagged struct layout. Each entry has a synthetic
	// `_tag : i64` slot at index 0 followed by the variant's declared
	// payload fields. Brief 49 / finding #40 — used by the variant
	// constructor path and by case-on-union tag-compare dispatch.
	variantLayouts map[string]variantLayout
	// derivedFuncs records compiler-generated `_eq` / `_lt` entries for
	// groups that derive Equatable / Comparable. Populated by
	// preregisterDerived, consumed by emitDerivedFuncs and by
	// lowerBinary's dispatch arms. Brief 46.
	derivedFuncs map[derivedKey]derivedEntry
	// unionEqFuncs records the per-union equality functions requested by
	// `==` / `<>` sites (union_eq.go), keyed by union name; emitted by
	// emitUnionEqFuncs after the body walk. unionEqOrder keeps request
	// order so the IR text is stable.
	unionEqFuncs map[string]*unionEqEntry
	unionEqOrder []string
	// nestedFns records the generated comparison functions of nested
	// collections (nested_eq.go, finding #1580), keyed by composition;
	// nestedFnOrder keeps request order so the IR text is stable.
	nestedFns     map[string]*nestedFnEntry
	nestedFnOrder []*nestedFnEntry
	// curEnsures / curFnName / curResult: the current function's checkable
	// `ensure` postconditions, checked at every normal return with
	// `f'result` bound to curResult (finding #426).
	curEnsures []parse.Expr
	// ensureFatal: a failed check in emitEnsureChecks ends the process
	// through brava_rt_fatal as a ForeignFault (an external's `ensure`,
	// R-16-EXT-2) in place of raising AssertError.
	ensureFatal bool
	curFnName   string
	curResult   *value
	curResults  []value // multi-value return: `f'result(n)` is curResults[n-1]
	// dslStack is the Query DSL element-binding context stack
	// (finding #47 M8a). Pushed by lowerQueryDSLCall before evaluating
	// a combinator predicate / projection argument; popped after. The
	// top frame's elemValue is what lowerIdent loads from when a bare
	// identifier in the predicate matches an element field name.
	dslStack []dslContext
	// errors collects compile-time diagnostics emitted during lowering.
	errors []string
	// targetTriple is the resolved build-target triple (e.g.
	// "x86_64-pc-windows-msvc"). Used to fold the Platform package's
	// compile-time constants (finding #123 M1 — see platform.go). Empty
	// for the no-target entry points, which fall back to a default shape.
	targetTriple string
	// externs is the set of imported (stdlib / dependency) packages this
	// program links against. Retained so baseTypeName can resolve the
	// nominal name of an IMPORTED group/class/union from the declaring
	// package's CheckResult: imported TypeInfo pointers are shared across
	// the loader, so ext.CR.SymbolForType(ti) recovers the name the
	// consumer cr cannot (finding #197 b/c — the field-read fast path).
	externs []ExternPkg
	// curExtern is the extern package whose overloaded function
	// registerExternDecl is registering (nil otherwise).
	curExtern *ExternPkg
	// externMangle caches, per extern package, the map from each of that
	// package's FunctionDecls to the exact LLVM symbol the package's OWN
	// lower emitted for it (replaying the per-package overload-suffix
	// disambiguation). Needed because a consumed OVERLOADED operator (e.g.
	// Concurrent's Duration `<` and Timestamp `<` both mangle to op_lt and
	// the stdlib disambiguates with `_ptr_ptr_ret_i1` suffixes) is not
	// recoverable from ir.Mangle alone (finding #262 sort facet). Keyed by
	// the extern's *parse.Package identity; lazily built by
	// externMangledFor.
	externMangle map[*parse.Package]map[*parse.FunctionDecl]string
}

// errorf emits a compile-time diagnostic to stderr so the failure is
// visible rather than silently producing zero/null IR.
func (l *lowerer) errorf(format string, args ...any) {
	msg := fmt.Sprintf(format, args...)
	if l.curFd != nil && l.curFd.Name.Name != "" {
		// Name the function being lowered: a lowering diagnostic has no
		// source position of its own (FX7).
		msg += fmt.Sprintf(" (in function %s)", l.curFd.Name.Name)
	}
	l.errors = append(l.errors, msg)
}

// mangledExists reports whether any registered function already uses
// the given mangled name.
func (l *lowerer) mangledExists(name string) bool {
	for _, e := range l.funcByDecl {
		if e.mangled == name {
			return true
		}
	}
	return false
}

// funcEntry records the LLVM mangled name and LLVM return type of one
// function known to the lowerer.
type funcEntry struct {
	mangled       string
	retType       string
	intrinsicName string // non-empty for intrinsic functions
	// gatewayIntrinsic marks a gateway `is intrinsic` binding (§16.9),
	// lowered by lowerGatewayIntrinsic with its metadata operands.
	gatewayIntrinsic bool
	intrinsicArgs    []string
	overloadDecl     *parse.FunctionDecl // the AST node, used for overload disambiguation
}

// lowerDecl dispatches on a top-level (or nested) declaration. The
// lowerer records the surrounding package name so `pkg` field lookups
// inside expressions (e.g. to mangle a recursive call) produce the
// right symbol name.
// manglePkg is the package component of the symbol of a function the unit
// defines under package pkg: `rt` for the language runtime's own package
// (Options.Runtime), so its functions link as `@brava_rt_<name>`, the
// prefix every unit's runtime calls name; pkg itself otherwise. A program
// package named `Runtime` mangles like any other (finding #904).
func (l *lowerer) manglePkg(pkg string) string {
	if l.runtime && pkg == l.runtimePkg {
		return "rt"
	}
	return pkg
}

// manglePackageName returns the package name under which a package's
// members are mangled. For a provider unit (`package X provides P`)
// the public functions fill P's `is separate` slots, so they mangle
// under the consumer name P — their definitions then satisfy the
// symbols the consumer's slots declared, and the linker resolves the
// binding (brief 80, §12.14).
func manglePackageName(d *parse.PackageDecl) string {
	if len(d.Provides) > 0 {
		return d.Provides[len(d.Provides)-1].Name
	}
	return d.Name[len(d.Name)-1].Name
}

func (l *lowerer) lowerDecl(n parse.Node, pkg string) {
	l.pkg = pkg
	switch d := n.(type) {
	case *parse.PackageDecl:
		inner := manglePackageName(d)
		for _, m := range d.Decls {
			l.lowerDecl(m, inner)
		}
		l.pkg = pkg
	case *parse.ClassDecl:
		saved := l.inClassDecl
		l.inClassDecl = true
		for _, m := range d.Public {
			l.lowerDecl(m, pkg)
		}
		for _, m := range d.Private {
			l.lowerDecl(m, pkg)
		}
		l.inClassDecl = saved
	case *parse.FunctionDecl:
		if l.erasedBodyUnused(d) {
			// every call of it calls an instance (instantiateCall): no
			// erased body is emitted, so no T travels as a word nobody
			// owns (docs/implement/rc_migration_plan.md 1.4); a call that reached it
			// would fail at link time, loudly
			return
		}
		l.lowerFunction(d, pkg)
	case *parse.GatewayDecl:
		l.lowerGateway(d)
	}
}

// emitRuntimeLinkData defines, in the runtime's module, the data the
// toolchain's contract and the function table name (D-RC-19, R11a: compiler
// output, no hand-written code):
//   - `_fltused`, the marker the Windows linker contract requires of an
//     image whose code uses floating point (llc references it);
//   - the function table's two markers, in the sections `.bravaft$a` and
//     `.bravaft$z`, between which the linker merges every unit's
//     `.bravaft$m` pairs (frame_table.go; brava.function_table).
func (l *lowerer) emitRuntimeLinkData() {
	if l.isLinux() {
		// ELF: no `_fltused`; the linker defines `__start_<s>` and
		// `__stop_<s>` around a section whose name is a C identifier, which
		// bounds the function table (frame_table.go), weak so an image
		// without one still links (the bounds are then null)
		for _, g := range []string{
			"@__start_bravaft = extern_weak hidden global i8",
			"@__stop_bravaft = extern_weak hidden global i8",
		} {
			l.b.Mod.AddGlobal(g)
		}
		l.emitLinuxStart()
		return
	}
	for _, g := range []string{
		"@_fltused = global i32 0, align 4",
		`@brava_ft_begin = constant { ptr, ptr } zeroinitializer, section ".bravaft$a", align 8`,
		`@brava_ft_end = constant { ptr, ptr } zeroinitializer, section ".bravaft$z", align 8`,
	} {
		l.b.Mod.AddGlobal(g)
	}
}

// emitRuntimeImageData gives the runtime's one-per-image data to the
// runtime's entry, which defines it, and declares it in the runtime's other
// units: each unit is a module of its own (docs/implement/runtime_units_plan.md)
// and the link would refuse a second definition.
func (l *lowerer) emitRuntimeImageData() {
	if l.runtimeEntry {
		l.emitRuntimeThreadLocals()
		l.emitRuntimeLinkData()
		l.defineStaticBlock()
		l.emitStackProbe()
		return
	}
	l.b.Mod.AddGlobal("@brava_sched_budget = external thread_local global i64, align 8")
	l.b.Mod.AddGlobal("@brava_store_thread = external thread_local global [40 x i64], align 8")
	if l.isLinux() {
		for _, g := range []string{
			"@__start_bravaft = extern_weak hidden global i8",
			"@__stop_bravaft = extern_weak hidden global i8",
		} {
			l.b.Mod.AddGlobal(g)
		}
		return
	}
	for _, g := range []string{
		"@brava_ft_begin = external constant { ptr, ptr }, align 8",
		"@brava_ft_end = external constant { ptr, ptr }, align 8",
	} {
		l.b.Mod.AddGlobal(g)
	}
}

// emitRuntimeThreadLocals defines, in the runtime's module, the
// preemption budget every program that starts tasks counts down on its
// loop back-edges (§13.10.1, concurrency.go; brava.preempt_budget), the
// thread's Store words (brava.store_thread: the release queue of
// Runtime/release.brava and the free blocks memory.brava keeps) and
// the image's TLS directory. The program links without a C runtime, so
// the runtime supplies the directory the CRT's tlssup normally does: the
// loader then gives every thread its own copy of the thread_local
// variables (the budget).
func (l *lowerer) emitRuntimeThreadLocals() {
	l.b.Mod.AddGlobal("@brava_sched_budget = thread_local global i64 1000, align 8")
	// Four release-queue words followed by a head and count for each of
	// the eight Store size classes and for each of the nine classes of
	// medium blocks the thread keeps (memory_l0.brava).
	l.b.Mod.AddGlobal("@brava_store_thread = thread_local global [40 x i64] zeroinitializer, align 8")
	if l.isLinux() {
		// ELF: no TLS directory; the start code builds the thread control
		// block from the image's PT_TLS segment (emitLinuxStart)
		return
	}
	for _, g := range []string{
		"@_tls_index = global i32 0, align 4",
		`@_tls_start = global i64 0, section ".tls", align 8`,
		`@_tls_end   = global i64 0, section ".tls$ZZZ", align 8`,
		`@__xl_z     = global ptr null, section ".CRT$XLZ", align 8`,
		`@_tls_used  = constant { ptr, ptr, ptr, ptr, i32, i32 } { ptr @_tls_start, ptr @_tls_end, ptr @_tls_index, ptr @__xl_z, i32 0, i32 0 }, section ".rdata$T", align 8`,
	} {
		l.b.Mod.AddGlobal(g)
	}
}

// emitStackProbe defines, in the runtime's entry unit, the routine every
// Windows function calls to probe a frame of a page or more (the attribute
// ir.ProbeStackAttr names it): the platform's `__chkstk`, written by the
// compiler, so that no image imports a C-runtime support routine from the
// operating system (#2700). The caller passes the frame's size in RAX and
// subtracts it from RSP itself; the routine touches every page between the
// thread's committed stack limit (TEB.StackLimit, gs:[0x10]) and the new
// stack pointer, one page at a time and downwards, so the guard page is
// hit in order, and clobbers only R10, R11 and the flags, as `__chkstk`
// does. It moves RSP not at all: a fault inside it unwinds like a leaf.
func (l *lowerer) emitStackProbe() {
	if l.isLinux() {
		return // (ELF: the kernel grows the stack on a fault)
	}
	l.b.Mod.AddGlobal("define void @" + ir.StackProbeSymbol + "() naked noinline " + pNoUnwind + " {\n" +
		"  call void asm sideeffect \"xor %r11d, %r11d\\0A\\09lea 8(%rsp), %r10\\0A\\09sub %rax, %r10\\0A\\09" +
		"cmovb %r11, %r10\\0A\\09mov %gs:16, %r11\\0A\\09cmp %r11, %r10\\0A\\09jae 2f\\0A\\09" +
		"and $$-4096, %r10\\0A1: lea -4096(%r11), %r11\\0A\\09movb $$0, (%r11)\\0A\\09" +
		"cmp %r11, %r10\\0A\\09jne 1b\\0A2: ret\", \"~{memory}\"()\n" +
		"  " + pUnreachNaked + "\n}")
}

// ensureStoreThreadAddr defines, once, the helper that gives the address of
// the running thread's Store words (brava.store_thread). Every call of it
// must compute the address afresh: a task's fiber continues on another worker
// thread after any call that blocks, and an address LLVM kept across such a
// call would be the previous thread's, so the Store's free lists of two
// threads would be updated by one (finding #2824). llvm.threadlocal.address is
// a pure value LLVM merges, so the call carries an operand bundle whose value
// is the result of an empty asm with side effects: no two calls have the same
// operands, the asm is ordered against every call that blocks, and nothing
// can hoist the lookup out of the code between two such calls. The helper is
// alwaysinline: since #2824 a noinline helper was a call of its own on every
// acquire, free and release of the Store, 16 % of AWFY Storage (finding
// #3011). linkonce_odr, as the naked helpers: every unit that calls it has a
// copy, which the link merges.
func (l *lowerer) ensureStoreThreadAddr() {
	if l.storeThreadAddr {
		return
	}
	l.storeThreadAddr = true
	l.ensureLLVMDecl("@llvm.threadlocal.address.p0", "ptr @llvm.threadlocal.address.p0(ptr)")
	l.b.Mod.AddGlobal("define linkonce_odr ptr @brava_store_thread_addr() alwaysinline " + pNoUnwind + " {\n" +
		"  %k = call i64 asm sideeffect \"\", \"=r\"()\n" +
		"  %a = call ptr @llvm.threadlocal.address.p0(ptr @brava_store_thread) [ \"brava.thread\"(i64 %k) ]\n" +
		"  ret ptr %a\n}")
}

// ensureNakedHelpers defines, once, the naked helpers the runtime's
// intrinsics call (brava.stack_switch, brava.clone_thread,
// brava.stack_capture, brava.call_code): text definitions, so a call of
// one needs no test (p6Quiet), and p6Infer checks they raise nothing.
// Each is linkonce_odr: every unit of the runtime that calls one has its
// own copy, which the link merges into one. Not internal: the optimiser may
// give an internal function another calling convention, and these read
// their arguments from the platform's registers.
func (l *lowerer) ensureNakedHelpers() {
	if l.nakedHelpers {
		return
	}
	l.nakedHelpers = true
	if !l.isLinux() {
		// (on Windows the stack switch alone: threads start by the system's
		// CreateThread, and the rest are the Linux platform's)
		l.ensureWindowsStackSwitch()
		return
	}
	// The stack switch and the thread start the platform file's fibers and
	// threads are made of (brava.stack_switch, brava.clone_thread): naked
	// functions, so each is entered by a call and returns by one.
	//   stack_capture(out rdi, max rsi): the return addresses up the chain of
	//   saved frame pointers from the caller's frame into out[0..], at most
	//   max; the count. A link that does not rise (by less than 16 MiB) ends
	//   the walk: a fiber's or thread's first frame has a zero pointer.
	l.b.Mod.AddGlobal("define linkonce_odr i64 @brava_stack_capture(ptr %out, i64 %max) naked noinline " + pNoUnwind + " {\n" +
		"  call void asm sideeffect \"mov %rbp, %rax\\0A\\09xor %ecx, %ecx\\0A\\09" +
		"1: test %rax, %rax\\0A\\09jz 2f\\0A\\09cmp %rsi, %rcx\\0A\\09jae 2f\\0A\\09" +
		"mov 8(%rax), %rdx\\0A\\09test %rdx, %rdx\\0A\\09jz 2f\\0A\\09" +
		"mov %rdx, (%rdi,%rcx,8)\\0A\\09inc %rcx\\0A\\09mov (%rax), %rdx\\0A\\09" +
		"cmp %rax, %rdx\\0A\\09jbe 2f\\0A\\09mov %rdx, %r8\\0A\\09sub %rax, %r8\\0A\\09" +
		"cmp $$16777216, %r8\\0A\\09jae 2f\\0A\\09mov %rdx, %rax\\0A\\09jmp 1b\\0A\\09" +
		"2: mov %rcx, %rax\\0A\\09ret\", \"~{memory}\"()\n" +
		"  " + pUnreachNaked + "\n}")
	//   call_code(f, a, b): f(a, b) by the C convention (brava.call_code).
	// A tail jump in a naked function: the IR holds no indirect call, which
	// the status ABI would take to raise.
	l.b.Mod.AddGlobal("define linkonce_odr void @brava_call_code(ptr %f, ptr %a, ptr %b) naked noinline " + pNoUnwind + " {\n" +
		"  call void asm sideeffect \"mov %rdi, %rax\\0A\\09mov %rsi, %rdi\\0A\\09mov %rdx, %rsi\\0A\\09jmp *%rax\", \"~{memory}\"()\n" +
		"  " + pUnreachNaked + "\n}")
	//   stack_switch(save rdi, to rsi, arg rdx): push the callee-saved
	//   registers, store the stack pointer at *save, take `to` as the stack
	//   pointer, pass `arg` in rdi, pop the registers saved there, return.
	l.b.Mod.AddGlobal("define linkonce_odr void @brava_stack_switch(ptr %save, ptr %to, ptr %arg) naked noinline " + pNoUnwind + " {\n" +
		"  call void asm sideeffect \"push %rbp\\0A\\09push %rbx\\0A\\09push %r12\\0A\\09push %r13\\0A\\09push %r14\\0A\\09push %r15\\0A\\09" +
		"mov %rsp, (%rdi)\\0A\\09mov %rsi, %rsp\\0A\\09mov %rdx, %rdi\\0A\\09" +
		"pop %r15\\0A\\09pop %r14\\0A\\09pop %r13\\0A\\09pop %r12\\0A\\09pop %rbx\\0A\\09pop %rbp\\0A\\09ret\", \"~{memory}\"()\n" +
		"  " + pUnreachNaked + "\n}")
	//   clone_thread(flags rdi, stack rsi, tls rdx, entry rcx, arg r8): the
	//   entry and its argument are left on the new stack, the clone system
	//   call made, and the new thread (rax 0) calls entry(arg) and then
	//   ends itself (exit); the caller gets the thread id.
	l.b.Mod.AddGlobal("define linkonce_odr i64 @brava_clone_thread(i64 %flags, ptr %stack, ptr %tls, ptr %entry, ptr %arg) naked noinline " + pNoUnwind + " {\n" +
		"  call void asm sideeffect \"sub $$16, %rsi\\0A\\09mov %rcx, 8(%rsi)\\0A\\09mov %r8, (%rsi)\\0A\\09" +
		"mov %rdx, %r8\\0A\\09xor %edx, %edx\\0A\\09xor %r10d, %r10d\\0A\\09mov $$56, %eax\\0A\\09syscall\\0A\\09" +
		"test %rax, %rax\\0A\\09jnz 1f\\0A\\09xor %ebp, %ebp\\0A\\09pop %rdi\\0A\\09pop %rax\\0A\\09call *%rax\\0A\\09" +
		"xor %edi, %edi\\0A\\09mov $$60, %eax\\0A\\09syscall\\0A\\09ud2\\0A1:\\09ret\", \"~{memory}\"()\n" +
		"  " + pUnreachNaked + "\n}")
	//   call_code_word(f, a, b): as call_code, with the callee's result: the
	// same tail jump, so the callee returns its rax to the caller.
	l.b.Mod.AddGlobal("define linkonce_odr i64 @brava_call_code_word(ptr %f, ptr %a, ptr %b) naked noinline " + pNoUnwind + " {\n" +
		"  call void asm sideeffect \"mov %rdi, %rax\\0A\\09mov %rsi, %rdi\\0A\\09mov %rdx, %rsi\\0A\\09jmp *%rax\", \"~{memory}\"()\n" +
		"  " + pUnreachNaked + "\n}")
}

// ensureWindowsStackSwitch defines the Windows x64 stack switch
// (brava.stack_switch, R-13-FIBER-1) that gives a task a stack of Brava's own
// where the system's fibers gave one of the system's:
//
//	stack_switch(save rcx, to rdx, arg r8)
//
// It pushes the registers the Windows x64 convention keeps across a call
// (rbx, rbp, rdi, rsi, r12 to r15 and xmm6 to xmm15) and the three words of
// the thread environment block that bound the stack that runs (StackBase
// gs:8, StackLimit gs:16, DeallocationStack gs:0x1478: the system's exception
// dispatch and RtlCaptureStackBackTrace, the stack probe and the lowerer's
// stack check read them), stores the stack pointer at *save, takes `to` as the
// stack pointer, puts `arg` in the first argument register, pops the same
// from there, writes the three words back and returns. The frame it leaves
// on a stack (from the resume point up): xmm6 to xmm15 (160 bytes), the three
// words (24), r15 r14 r13 r12 rsi rdi rbx rbp (64), the return address; the
// platform file prepares a new stack the same way (fiber_prepare,
// Runtime/RtPlatformL0Plat/kernel32.brava).
func (l *lowerer) ensureWindowsStackSwitch() {
	var asm strings.Builder
	line := func(s string) { asm.WriteString(s + `\0A\09`) }
	for _, r := range []string{"rbp", "rbx", "rdi", "rsi", "r12", "r13", "r14", "r15"} {
		line("push %" + r)
	}
	line("sub $$184, %rsp")
	for i := 6; i <= 15; i++ {
		line(fmt.Sprintf("movups %%xmm%d, %d(%%rsp)", i, (i-6)*16))
	}
	for i, off := range []int{8, 16, 0x1478} {
		line(fmt.Sprintf("mov %%gs:%d, %%rax", off))
		line(fmt.Sprintf("mov %%rax, %d(%%rsp)", 160+8*i))
	}
	line("mov %rsp, (%rcx)")
	line("mov %rdx, %rsp")
	line("mov %r8, %rcx")
	for i, off := range []int{8, 16, 0x1478} {
		line(fmt.Sprintf("mov %d(%%rsp), %%rax", 160+8*i))
		line(fmt.Sprintf("mov %%rax, %%gs:%d", off))
	}
	for i := 6; i <= 15; i++ {
		line(fmt.Sprintf("movups %d(%%rsp), %%xmm%d", (i-6)*16, i))
	}
	line("add $$184, %rsp")
	for _, r := range []string{"r15", "r14", "r13", "r12", "rsi", "rdi", "rbx", "rbp"} {
		line("pop %" + r)
	}
	asm.WriteString("ret")
	l.b.Mod.AddGlobal("define linkonce_odr void @brava_stack_switch(ptr %save, ptr %to, ptr %arg) naked noinline " + pNoUnwind + " {\n" +
		"  call void asm sideeffect \"" + asm.String() + "\", \"~{memory}\"()\n" +
		"  " + pUnreachNaked + "\n}")
}

// ensureFiberEntry defines, once per unit that takes its address, the first
// code of a task's fiber on Windows (brava.fiber_entry): the system starts
// a thread or a fiber inside a scope whose exception filter is the process's
// unhandled-exception filter, and a stack of Brava's own has no such
// frame, so an exception nothing handles (a foreign fault in a task,
// R-15-CAT-7) would end the process with the system's own exit code. This
// function is that scope, the one a foreign entry has (foreignEntry): it
// reads the fiber's start routine and its argument from the record the
// switch passes (FB_ENTRY at 24, FB_PARAM at 32; Runtime/RtSchedL0), calls it
// under a filter that is the runtime's fault filter, and never returns (the
// routine ends in a switch away from the fiber).
func (l *lowerer) ensureFiberEntry() {
	if l.fiberEntry {
		return
	}
	l.fiberEntry = true
	l.declareSEHBoundary()
	l.b.Mod.AddGlobal("define linkonce_odr void @brava_fiber_entry(ptr %f) " + ir.ForeignEntryAttr + " personality ptr @__C_specific_handler {\nentry:\n" +
		"  %ep = getelementptr i8, ptr %f, i64 24\n" +
		"  %pp = getelementptr i8, ptr %f, i64 32\n" +
		"  %e = load volatile ptr, ptr %ep, " + pAl8 + "\n" +
		"  %p = load ptr, ptr %pp, " + pAl8 + "\n" +
		"  invoke void %e(ptr %p)\n          to label %ok unwind label %dispatch\n" +
		"ok:\n  ret void\n" +
		"dispatch:\n  %cs = catchswitch within none [label %filter] unwind to caller\n" +
		"filter:\n  %cp = catchpad within %cs [ptr @brava_rt_fault_filter.nr]\n  catchret from %cp to label %caught\n" +
		"caught:\n  br label %caught\n}")
}

// declareSEHBoundary declares what a scope whose filter is the runtime's
// fault filter names: the system's unwinder entry and the filter's word-ABI
// body.
func (l *lowerer) declareSEHBoundary() {
	if l.declaredExterns["seh:boundary"] {
		return
	}
	l.declaredExterns["seh:boundary"] = true
	l.b.Mod.AddGlobal("declare i32 @__C_specific_handler(...)")
	// (the module that defines the filter, a runtime built whole, needs no
	// declaration of it)
	for _, fe := range l.knownFuncs {
		if fe.mangled == "@brava_rt_fault_filter" && fe.intrinsicName == "" {
			return
		}
	}
	l.b.Mod.AddGlobal("declare i64 @brava_rt_fault_filter.nr(ptr)")
}

// emitLinuxStart defines the ELF entry `_start` in the runtime's module
// (compiler output, no hand-written code): a naked function that clears
// the frame pointer, hands the initial stack pointer (argc, argv, envp,
// the auxiliary vector) to the runtime's `linux_start`
// (Runtime/linux.brava), which builds the thread control block, and then
// calls the program's `brava_main`, which ends the process itself.
func (l *lowerer) emitLinuxStart() {
	l.b.Mod.AddGlobal("define void @_start() naked noinline " + pNoUnwind + " {\n" +
		"  call void asm sideeffect \"xor %ebp, %ebp\\0A\\09mov %rsp, %rdi\\0A\\09and $$-16, %rsp\\0A\\09call brava_rt_linux_start.nr\\0A\\09call brava_main\\0A\\09ud2\", \"~{memory}\"()\n" +
		"  " + pUnreachNaked + "\n}")
	// _start is a frame of the call chain too (the entry into main): it has
	// a table entry, without a name, so a lookup does not take the function
	// before it.
	l.b.Mod.AddGlobal("@brava_ft.start = constant { ptr, ptr } { ptr @_start, ptr null }, section \"bravaft\", align 8")
	l.ensureNakedHelpers()
	// `ExitProcess`, the symbol the program's end calls on every target
	// (oir_emit.go TRet of main): on Linux the exit_group system call
	l.b.Mod.RemoveExtern("@ExitProcess")
	l.b.Mod.AddGlobal("define void @ExitProcess(i64 %code) " + pNoReturnForeign + " " + pNoUnwind + " {\n" +
		"  %r = call i64 asm sideeffect \"syscall\", \"={rax},{rax},{rdi},~{rcx},~{r11},~{memory}\"(i64 231, i64 %code)\n" +
		"  " + pUnreachExit + "\n}")
}

// emitLoadConfig gives a Windows program unit its PE32+
// IMAGE_LOAD_CONFIG_DIRECTORY64 prefix through DependentLoadFlags; lld
// writes that field at link time.
func (l *lowerer) emitLoadConfig() {
	if l.programUnit && !l.isLinux() && l.mangledExists("@brava_main") {
		l.b.Mod.AddGlobal("@_load_config_used = constant { i32, [76 x i8] } { i32 80, [76 x i8] zeroinitializer }, align 8")
	}
}
