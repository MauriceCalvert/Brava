package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/lower/ir"
	"bravac/parse"
)

// registerExternPkg pre-registers every Public function in one extern
// package. Only Public entries cross package boundaries; Internal and
// Private stdlib functions are not linkable from outside, and Internal
// helpers (e.g. Math's `llvm_sqrt` intrinsic wrappers) live inside the
// stdlib's own obj.
func (l *lowerer) registerExternPkg(ext ExternPkg) {
	if ext.Pkg == nil || ext.CR == nil || ext.Pkg.Name == "" {
		return
	}
	// Overloaded public functions (Parse's two `split`s / `replace_all`s,
	// finding #425) link under the suffixed symbol the package's own
	// preregister emits; count names so only overload sets pay for the
	// preregister replay.
	names := map[string]int{}
	for _, e := range ext.Pkg.Public {
		if fd, ok := e.Decl.(*parse.FunctionDecl); ok {
			names[fd.Name.Name]++
		}
	}
	// A class method of the package shares the overload set of a
	// same-named package function (Db's `execute(t: Transaction, …)` and
	// `execute(c: Connection, …)`, finding #708): count those too.
	for _, e := range ext.Pkg.Public {
		if cd, ok := e.Decl.(*parse.ClassDecl); ok {
			for _, m := range cd.Public {
				if fd, ok := m.(*parse.FunctionDecl); ok {
					names[fd.Name.Name]++
				}
			}
		}
	}
	for _, e := range ext.Pkg.Public {
		l.curExtern = nil
		if fd, ok := e.Decl.(*parse.FunctionDecl); ok && names[fd.Name.Name] > 1 {
			x := ext
			l.curExtern = &x
		}
		pkgName := ext.Pkg.Name
		if ext.IsRuntime {
			pkgName = "rt" // another runtime unit's: `@brava_rt_<name>`
		}
		l.registerExternDecl(e.Decl, pkgName, ext.CR)
		if gw, ok := e.Decl.(*parse.GatewayDecl); ok && len(gw.Provides) == 0 && len(gw.Name) > 0 {
			// a gateway declared in the package's public zone (the
			// runtime's Kernel32), registered as a file-level one is
			l.registerExternGateway(ext, gw)
		}
	}
	l.curExtern = nil
	// A unit that is an ordinary gateway (`use HwGw`): its bodied
	// functions link under the gateway's mangled names and are called as
	// `HwGw.f(...)` (GATEWAY-LEFTOVERS, #438). The gateway sits at file
	// level, outside the package zones.
	for _, f := range ext.Pkg.Files {
		for _, d := range f.Decls {
			if gw, ok := d.(*parse.GatewayDecl); ok && len(gw.Provides) == 0 && len(gw.Name) > 0 {
				l.registerExternGateway(ext, gw)
			}
		}
	}
}

// registerExternGateway registers a loaded gateway unit's bodied
// functions under `<Gw>_<name>`, linking the symbols its own lowering
// emits.
func (l *lowerer) registerExternGateway(ext ExternPkg, gw *parse.GatewayDecl) {
	gwName := gw.Name[len(gw.Name)-1].Name
	// Its `is external` bindings are called directly too
	// (`SqlServer.connect(...)` from package Db, finding #685): declare
	// each under the gateway's types and register it under the bare and
	// the gateway-qualified name, as a local gateway's are.
	if len(gw.Funcs) > 0 && ext.CR != nil {
		savedCR := l.cr
		l.cr = ext.CR
		if l.externGatewayCR == nil {
			l.externGatewayCR = map[*parse.ExternalFunction]*check.CheckResult{}
		}
		for _, fn := range gw.Funcs {
			l.externGatewayCR[fn] = ext.CR
			entry := funcEntry{mangled: l.gatewayCallee(fn), retType: ir.LLVMType(gatewayReturnType(l.cr, fn))}
			if fd := gatewayIntrinsicDecl(gw, fn.Name.Name); fd != nil {
				entry.intrinsicName = fd.IntrinsicName
				entry.gatewayIntrinsic = true
				entry.intrinsicArgs = fd.IntrinsicArgs
			} else {
				l.emitGatewayExtern(fn)
			}
			for _, key := range []string{gwName + "_" + fn.Name.Name, fn.Name.Name} {
				if _, exists := l.knownFuncs[key]; !exists {
					l.knownFuncs[key] = entry
				}
			}
		}
		l.cr = savedCR
	}
	for _, m := range gw.Decls {
		fd, ok := m.(*parse.FunctionDecl)
		if !ok || fd.Body == nil {
			continue
		}
		mangled := l.externMangledFor(ext, fd)
		if mangled == "" {
			mangled = ir.Mangle(gwName, fd.Name.Name)
		}
		retType := ir.LLVMType(returnType(ext.CR, fd))
		var paramTypes []string
		if sym := ext.CR.Symbols[fd]; sym != nil && sym.Type != nil {
			for _, pt := range sym.Type.Params {
				paramTypes = append(paramTypes, ir.LLVMType(pt))
			}
		}
		declare := !l.declaredExterns[mangled] && !l.mangledExists(mangled)
		entry := funcEntry{mangled: mangled, retType: retType, overloadDecl: fd}
		l.funcByDecl[fd] = entry
		key := gwName + "_" + fd.Name.Name
		if _, exists := l.knownFuncs[key]; !exists {
			l.knownFuncs[key] = entry
		}
		if declare {
			l.addExtern(retType + " " + mangled + "(" + strings.Join(paramTypes, ", ") + ")")
			l.declaredExterns[mangled] = true
		}
	}
}

// externMangledFor returns the exact LLVM symbol the extern package's
// OWN lower emits for fd, replaying that package's per-package preregister
// (including the overload-suffix disambiguation that ir.Mangle alone does
// not reproduce). Returns "" when fd is not a function of ext or the
// replay does not register it. Cached per extern package (finding #262
// sort facet — a consumed overloaded operator like Concurrent's Duration
// `<` links as @brava_Concurrent_op_lt_ptr_ptr_ret_i1, not the bare
// @brava_Concurrent_op_lt).
func (l *lowerer) externMangledFor(ext ExternPkg, fd *parse.FunctionDecl) string {
	if ext.Pkg == nil || ext.CR == nil || fd == nil {
		return ""
	}
	if l.externMangle == nil {
		l.externMangle = make(map[*parse.Package]map[*parse.FunctionDecl]string)
	}
	tab, ok := l.externMangle[ext.Pkg]
	if !ok {
		// Replay the extern package's preregister in a throwaway lowerer
		// seeded with the extern's own CheckResult. The AST FunctionDecl
		// pointers are shared with ext.Pkg, so the resulting funcByDecl is
		// keyed by the same fd pointers the consumer holds. A fresh module
		// builder absorbs any incidental layout/extern emission (discarded).
		sub := &lowerer{
			cr:              ext.CR,
			b:               ir.NewBuilder(ir.NewModule("extern_mangle_probe")),
			knownFuncs:      make(map[string]funcEntry),
			funcByDecl:      make(map[*parse.FunctionDecl]funcEntry),
			declaredExterns: make(map[string]bool),
			groupLayouts:    make(map[string]groupLayout),
			variantLayouts:  make(map[string]variantLayout),
			stringIdx:       make(map[string]int),
		}
		sub.walkPackage(ext.Pkg, (*lowerer).preregisterDecl)
		tab = make(map[*parse.FunctionDecl]string, len(sub.funcByDecl))
		for d, e := range sub.funcByDecl {
			tab[d] = e.mangled
		}
		l.externMangle[ext.Pkg] = tab
	}
	return tab[fd]
}

// isBuiltinDispatchedClass reports whether a class name is one of the
// universe container classes whose methods are special-dispatched by
// bare name + receiver type (the `obj.method()` form), NOT by a
// `<Class>_<method>` knownFuncs key. Registering a type-qualified key
// for these hijacks that dispatch (e.g. `table.is_empty()` would resolve
// to `Map_is_empty` instead of the bodied path), so registerExternClass-
// Methods skips them (finding #262).
func isBuiltinDispatchedClass(name string) bool {
	switch name {
	case "List", "Set", "Map", "Sender", "Receiver", "SharedSender", "SharedReceiver":
		return true
	}
	return false
}

// registerExternClassMethods registers a consumed stdlib CLASS's public
// static methods so a consumer call (e.g. `Concurrent.Duration.seconds`)
// links against the stdlib body instead of folding to vZero. A
// ClassDecl's methods are NEVER reached by registerExternPkg (which only
// walks package-level Public function members) — this is the missing
// twin of registerExternTypes's ClassDecl recursion for layouts (finding
// #262).
//
// Each bodied public method is mangled exactly as a package function
// (`ir.Mangle(pkgName, method)` — the stdlib emits no class-name
// component) and registered ONLY under the type-qualified key
// `<Class>_<method>` (the key the #263 `Type.func` static-call path in
// lowerCallOrdinary looks up). The bare key is deliberately left untaken:
// registering it clobbers universe / runtime dispatch (a class method
// named `merge`/`count`/`format` would displace collection / Formattable
// handling). Three guards keep the registration narrow:
//
//   - skip the universe container classes (isBuiltinDispatchedClass) —
//     their methods are special-dispatched by bare name + receiver type;
//   - register methods whose names overlap compiler-provided operations
//     by declaration only, keeping the compiler's fallback keys intact;
//   - skip a method whose mangled symbol is already known / declared, and
//     skip `is external` / `is intrinsic` / bodyless methods (no body to
//     bind).
//
// Provider packages (ext.IsProvider) are skipped wholesale: their class
// methods are compiled locally as definitions and/or declared by the
// floor-deliver fragment under the same consumer-mangled name, so a
// declare emitted here would collide (the FLOOR provider-collision
// blocker — see ExternPkg.IsProvider).
func (l *lowerer) registerExternClassMethods(ext ExternPkg) {
	if ext.Pkg == nil || ext.CR == nil || ext.Pkg.Name == "" {
		return
	}
	if ext.IsProvider {
		return
	}
	for _, e := range ext.Pkg.Public {
		cd, ok := e.Decl.(*parse.ClassDecl)
		if !ok {
			continue
		}
		if isBuiltinDispatchedClass(cd.Name.Name) {
			l.registerBuiltinClassBodies(cd, ext)
			continue
		}
		// Count how many public functions in the class share each name so
		// the registration can apply the same param-type mangle suffix the
		// defining package's preregister uses for an overload set. A
		// single-overload method keeps the bare `@brava_<Pkg>_<name>`
		// symbol; an overloaded one gains the `paramTypeSuffix` tail
		// (`_i64`, `_ptr`, …) per overload, matching the definition side
		// (#264: `Random.generator` has three overloads, so the consumer
		// must link the List(Byte) overload as `@brava_Random_generator_ptr`,
		// not the unsuffixed no-arg symbol).
		nameCount := map[string]int{}
		for _, m := range cd.Public {
			if fd, ok := m.(*parse.FunctionDecl); ok {
				nameCount[fd.Name.Name]++
			}
		}
		for _, m := range cd.Public {
			fd, ok := m.(*parse.FunctionDecl)
			if !ok {
				continue
			}
			x := ext
			l.curExtern = &x
			l.registerExternClassMethod(fd, cd.Name.Name, ext.Pkg.Name, ext.CR,
				nameCount[fd.Name.Name] > 1, ext.IsLibrary)
			l.curExtern = nil
		}
	}
}

// registerBuiltinClassBodies makes the Brava-bodied generic functions of a
// built-in collection class (List's sublist operations, §17.1.1: includes,
// find, split, replace, ... and their private helpers) callable: a call the
// checker bound to one of them gets its instance over the call's types,
// lowered in this module (foreignGenericCall). Only funcByDecl is set, per
// declaration: no `<Class>_<name>` or bare knownFuncs key, so the class's
// compiler-provided operations keep their own dispatch.
func (l *lowerer) registerBuiltinClassBodies(cd *parse.ClassDecl, ext ExternPkg) {
	for _, ms := range [][]parse.Node{cd.Public, cd.Private} {
		for _, m := range ms {
			fd, ok := m.(*parse.FunctionDecl)
			if !ok || fd.Body == nil || fd.IntrinsicName != "" || externSymName(fd) != "" || fd.Ctor != nil {
				continue
			}
			if _, done := l.funcByDecl[fd]; done {
				continue
			}
			sym := ext.CR.Symbols[fd]
			if sym == nil || sym.Type == nil || !mentionsTypeParamFn(sym.Type) {
				continue
			}
			l.funcByDecl[fd] = funcEntry{
				mangled:      ir.Mangle(ext.Pkg.Name, cd.Name.Name+"_"+fd.Name.Name),
				retType:      ir.LLVMType(returnType(ext.CR, fd)),
				overloadDecl: fd,
			}
		}
	}
}

// registerExternClassMethod registers one consumed class method under the
// type-qualified `<Class>_<method>` knownFuncs key, with the per-method
// guards described on registerExternClassMethods.
func (l *lowerer) registerExternClassMethod(fd *parse.FunctionDecl, className, pkgName string, cr *check.CheckResult, overloaded, library bool) {
	// No body to link against: `is external` / `is intrinsic` / bodyless.
	if fd.Body == nil || fd.IntrinsicName != "" || externSymName(fd) != "" {
		return
	}
	// Compiler-provided members (operators, query / collection primitives)
	// lower directly at the call site; a `<Class>_<method>` key hijacks
	// that dispatch.
	// Parse's Parser / Match functions are ordinary bodied Brava whose
	// names (`length`, `format`, ...) overlap compiler-provided ones; they
	// bind to their bodies (finding #425).
	// A class's own `to_string` is what f-string interpolation inserts
	// for its values (R-03-FSTR-2, finding #521), so it links too.
	// PriorityQueue's functions are ordinary bodied Brava too (§17.1.4,
	// finding #580), whose names (`count`, `peek`, `enqueue`, ...) overlap
	// the collection primitives.
	// A user package's class function always binds to its body.
	// Uuid's parse and format are ordinary bodied Brava of the class
	// (R-17-UUID-2, R-17-UUID-4) whose names overlap Discrete's parse and the
	// formatters.
	declarationOnly := library && check.IsCompilerProvidedName(fd.Name.Name) &&
		pkgName != "Parse" && pkgName != "Uuid" && className != "PriorityQueue" && fd.Name.Name != "to_string"
	// An overloaded method links under the param-type-suffixed symbol the
	// defining package's preregister emits (paramTypeSuffix), so the
	// consumer call to a non-first overload resolves to the right
	// definition rather than the unsuffixed (first/no-arg) symbol (#264).
	mangled := ir.Mangle(pkgName, fd.Name.Name)
	if overloaded {
		mangled += paramTypeSuffix(cr, fd)
	}
	// Class functions can overload package-wide (Parse's Parser.format and
	// Match.format, finding #425; Clock's Duration, SignedDuration and
	// Timestamp to_string, finding #521): link the exact symbol the
	// package's own preregister emits.
	if l.curExtern != nil {
		if m := l.externMangledFor(*l.curExtern, fd); m != "" {
			mangled = m
		}
	}
	// Skip a symbol already registered (a local decl, an earlier extern,
	// or a same-named package function) or already declared — emitting a
	// second declare / a clobbering key would collide. Keyed on the (now
	// per-overload) mangled name so distinct overloads are not collapsed.
	if l.mangledExists(mangled) || l.declaredExterns[mangled] {
		return
	}
	retType := ir.LLVMType(returnType(cr, fd))
	var paramTypes []string
	if sym := cr.Symbols[fd]; sym != nil && sym.Type != nil {
		for _, pt := range sym.Type.Params {
			paramTypes = append(paramTypes, ir.LLVMType(pt))
		}
	}
	entry := funcEntry{
		mangled:      mangled,
		retType:      retType,
		overloadDecl: fd,
	}
	// funcByDecl is the per-overload table cr.Overload[x] -> funcByDecl[fd]
	// consults at the call site, so it MUST carry every overload (the prior
	// `<Class>_<method>`-existence guard registered only the first, leaving
	// the rest to fold to vZero / "unknown function" — the #264 user-facing
	// crash). The shared `<Class>_<method>` knownFuncs key is the
	// non-overload-resolved fallback; keep it pointing at the first overload.
	l.funcByDecl[fd] = entry
	if !declarationOnly {
		qualified := className + "_" + fd.Name.Name
		if _, exists := l.knownFuncs[qualified]; !exists {
			l.knownFuncs[qualified] = entry
		}
		// Per-arity key for overloaded class functions reached in method form
		// (`digit().char("-")` picks char(p, c), not char(c); finding #425).
		arityKey := fmt.Sprintf("%s#%d", qualified, len(fd.Params))
		if _, exists := l.knownFuncs[arityKey]; !exists {
			l.knownFuncs[arityKey] = entry
		}
	}
	sig := retType + " " + mangled + "(" + strings.Join(paramTypes, ", ") + ")"
	l.addExtern(sig)
	l.declaredExterns[mangled] = true
}

// registerExternTypes registers struct/variant layouts for the public
// group, class, and union types of one extern package, building them
// from the extern's own AST + CheckResult (finding #197 b/c/d). The
// consumer lowerer's preregister walk only sees the local file's decls,
// so without this pass a cross-package construction / field read /
// case-dispatch of an IMPORTED aggregate falls to the fragile runtime-
// hashtable / missing-variant-layout path: the hashtable round-trips a
// String field through ptrtoint/inttoptr and corrupts it (Index_out_of_
// range on read — facets b/c), and a missing variantLayout makes an
// imported-union case-dispatch GEP into an unregistered struct (segfault
// — facet d, folded from #195).
//
// The extern AST supplies the GroupDecl.Default expressions (the
// CheckResult TypeInfo strips them — see preregisterGroup), so imported
// group layouts carry their declared field defaults exactly as local
// ones do; an omitted defaulted slot is filled correctly on the fast
// path. The extern CheckResult supplies the resolved TypeInfo from which
// field/variant LLVM types are read.
//
// Runs AFTER the local preregister walk and registerBuiltinLayouts so a
// locally-declared type of the same unqualified name wins; the presence
// guard then both preserves that precedence and prevents a duplicate
// `%Name = type {...}` line (AddTypeDecl does not dedupe).
// externLayoutKnown reports whether an imported group or class needs
// no layout of its own: its TypeInfo is registered already, or its name
// is taken by a built-in or local layout of no recorded owner. A
// same-named type of another package (Html.ParseResult beside
// Json.ParseResult) is not known: registerLayout gives it its own
// LLVM name.
func (l *lowerer) externLayoutKnown(name string, sym *check.Symbol) bool {
	if sym != nil && sym.Type != nil {
		if _, ok := l.layoutByType[sym.Type]; ok {
			return true
		}
	}
	if _, exists := l.groupLayouts[name]; !exists {
		return false
	}
	owner, owned := l.layoutOwner[name]
	if !owned || sym == nil || sym.Type == nil {
		return true
	}
	return owner == sym.Type
}

func (l *lowerer) registerExternTypes(ext ExternPkg) {
	if ext.Pkg == nil || ext.CR == nil {
		return
	}
	constInits := packageConstInits(ext.Pkg)
	// the package's public declarations, and those of a gateway it
	// declares (a gateway compiled as its own unit publishes its types,
	// §16.1 R-16-DEF-2)
	// (the gateway sits at file level, outside the package zones, as
	// registerExternGateway reads it)
	var decls []parse.Node
	for _, e := range ext.Pkg.Public {
		decls = append(decls, e.Decl)
	}
	// its internal and private groups too: a generic of the package,
	// instantiated in this unit, may build or read one (a public class's
	// private field, Parse's BuiltParser holding its Linked table)
	for _, zone := range [][]parse.PackageEntry{ext.Pkg.Internal, ext.Pkg.Private} {
		for _, e := range zone {
			if _, ok := e.Decl.(*parse.GroupDecl); ok {
				decls = append(decls, e.Decl)
			}
		}
	}
	for _, f := range ext.Pkg.Files {
		for _, d := range f.Decls {
			if gw, ok := d.(*parse.GatewayDecl); ok && len(gw.Provides) == 0 && len(gw.Name) > 0 {
				decls = append(decls, gw.Decls...)
			}
		}
	}
	for _, decl := range decls {
		switch d := decl.(type) {
		case *parse.GroupDecl:
			if l.externLayoutKnown(d.Name.Name, ext.CR.Symbols[d]) {
				continue
			}
			l.preregisterGroup(d, ext.CR, constInits)
		case *parse.ClassDecl:
			// the groups declared inside the class (a generic class's
			// node, `Tree(T)`'s Node): its instances, lowered in this
			// unit, build and read them
			for _, ms := range [][]parse.Node{d.Public, d.Private} {
				for _, m := range ms {
					if gd, ok := m.(*parse.GroupDecl); ok && !l.externLayoutKnown(gd.Name.Name, ext.CR.Symbols[gd]) {
						l.preregisterGroup(gd, ext.CR, constInits)
					}
				}
			}
			if l.externLayoutKnown(d.Name.Name, ext.CR.Symbols[d]) {
				continue
			}
			l.preregisterClass(d, ext.CR)
		case *parse.TypeDecl:
			ub, ok := d.Body.(*parse.UnionTypeBody)
			if !ok || len(ub.Members) == 0 {
				continue
			}
			// A union of a name another package's union took gets its own
			// layouts (finding #535); preregisterUnion skips a union whose
			// TypeInfo is registered already.
			if sym := ext.CR.Symbols[d]; sym == nil || sym.Type == nil || sym.Type.Kind != check.TkUnion {
				qkey := d.Name.Name + "." + ub.Members[0].Name.Name
				if _, exists := l.variantLayouts[qkey]; exists {
					continue
				}
			}
			l.preregisterUnion(d, ub, ext.CR)
		}
	}
}

// registerExternDecl handles one top-level decl from a stdlib package.
// Only FunctionDecls register linkage; non-intrinsic, non-external
// functions land in the user's funcByDecl + knownFuncs tables under
// the qualified key `<Pkg>_<name>` and gain a `declare` line on the
// user module. The bare-name slot in knownFuncs is left untouched so
// extern registrations cannot clobber the universe stubs or user
// overrides (e.g. an extern named "count" must not displace the
// universe seq_length dispatch).
func (l *lowerer) registerExternDecl(n parse.Node, pkgName string, cr *check.CheckResult) {
	fd, ok := n.(*parse.FunctionDecl)
	if !ok {
		return
	}
	if fd.IntrinsicName != "" {
		// Stdlib intrinsics (e.g. Bits.bit_or -> "brava.bit_or") need a
		// funcByDecl entry so cr.Overload[x] -> funcByDecl[fd] in
		// lowerCall finds them, but they emit no link line - the
		// matching arm in lowerIntrinsicCall inlines the LLVM opcode.
		// retType is left empty; lowerCall fills it from the call-
		// site cr.TypeOf so generic T: Discrete returns resolve to the
		// concrete instantiation type at each site.
		entry := funcEntry{
			intrinsicName: fd.IntrinsicName,
			intrinsicArgs: fd.IntrinsicArgs,
			overloadDecl:  fd,
		}
		l.funcByDecl[fd] = entry
		// Register both the qualified key (PkgName) and the bare key
		// so MemberExpr calls (Bits.bit_or) and use-imported bare
		// calls (bit_or) both resolve via knownFuncs when the
		// overload-aware path doesn't fire. Skip the bare key when
		// already taken - universe stubs and user overrides win.
		qualified := pkgName + "_" + fd.Name.Name
		if _, exists := l.knownFuncs[qualified]; !exists {
			l.knownFuncs[qualified] = entry
		}
		if _, exists := l.knownFuncs[fd.Name.Name]; !exists {
			l.knownFuncs[fd.Name.Name] = entry
		}
		return
	}
	if sym := externSymName(fd); sym != "" {
		// `is external "lib" "sym"` stdlib decl — link the user-side
		// call site directly against the named runtime symbol. The
		// stdlib's own lower already emits a `declare @<sym>(...)`
		// line into its own .ll (decl.go::lowerFunction lines 34-44);
		// the user IR needs the same declare so call sites resolve at
		// link time. Without this, the body-less filter below would
		// skip the decl and the qualified key would never land in
		// knownFuncs — finding #48 §a sub-fix A (brief 56). The fix is
		// dual-keyed (qualified `PkgName` + bare `name`) for parity
		// with the intrinsic and bodied paths above and below.
		extName := "@" + sym
		retType := ir.LLVMType(returnType(cr, fd))
		var paramTypes []string
		if symT := cr.Symbols[fd]; symT != nil && symT.Type != nil {
			for _, pt := range symT.Type.Params {
				paramTypes = append(paramTypes, ir.LLVMType(pt))
			}
		}
		entry := funcEntry{
			mangled:      extName,
			retType:      retType,
			overloadDecl: fd,
		}
		l.funcByDecl[fd] = entry
		qualified := pkgName + "_" + fd.Name.Name
		if _, exists := l.knownFuncs[qualified]; !exists {
			l.knownFuncs[qualified] = entry
		}
		if _, exists := l.knownFuncs[fd.Name.Name]; !exists {
			l.knownFuncs[fd.Name.Name] = entry
		}
		if !l.declaredExterns[extName] {
			sig := retType + " " + extName + "(" + strings.Join(paramTypes, ", ") + ")"
			l.addExtern(sig)
			l.declaredExterns[extName] = true
		}
		l.noteForeign(extName)
		return
	}
	// Body-less stdlib decls (no `is` clause at all — pure signature)
	// have no linkable LLVM definition: the stdlib's own lower emits a
	// "function has no body" panic stub whose parameter types default
	// to `ptr` because generic resolution defaults the unresolved
	// TypeInfo to BadType. Declaring those in the user module forces
	// a type-mismatched call (i64 vs ptr) at every user call site that
	// previously fell through to the legacy elision path. Finding #46
	// owned the `is external` → `is intrinsic` promotion for Bits;
	// finding #48 §a owns the residual StringOps body-less subset.
	// Until each surface is promoted (intrinsic / is external / real
	// body), the legacy silent-elision path stays in effect.
	// A separate slot (`is separate`, brief 80, §12.14) has no body here
	// but DOES have a real definition supplied by the bound provider at
	// link, under this same consumer-mangled name. Register it as a
	// callable extern (the path below) so a user call lowers to a direct
	// `call @brava_<consumer>_<name>` rather than the silent-elision
	// vZero. Other bodyless decls (bare signatures awaiting promotion)
	// keep the legacy elision.
	// A declaration read from an interface file (fd.Interface) is a bodied
	// Brava function whose body is in its unit's object.
	if fd.Body == nil && !fd.IsSeparate && !fd.Interface && !runtimeForwarded(fd) {
		return
	}
	mangled := ir.Mangle(pkgName, fd.Name.Name)
	if l.curExtern != nil {
		if m := l.externMangledFor(*l.curExtern, fd); m != "" {
			mangled = m
		}
	}
	retType := ir.LLVMType(returnType(cr, fd))
	var paramTypes []string
	if sym := cr.Symbols[fd]; sym != nil && sym.Type != nil {
		for _, pt := range sym.Type.Params {
			paramTypes = append(paramTypes, ir.LLVMType(pt))
		}
	}
	entry := funcEntry{
		mangled:      mangled,
		retType:      retType,
		overloadDecl: fd,
	}
	l.funcByDecl[fd] = entry
	qualified := pkgName + "_" + fd.Name.Name
	if _, exists := l.knownFuncs[qualified]; !exists {
		l.knownFuncs[qualified] = entry
	}
	sig := retType + " " + mangled + "(" + strings.Join(paramTypes, ", ") + ")"
	l.addExtern(sig)
	l.declaredExterns[mangled] = true
}

// runtimeExterns maps `@name` to the full declare signature for every
// runtime function the lowerer may reference. Declarations are added
// to the module on demand by ensureExtern — never eagerly.
var runtimeExterns = map[string]string{
	// The OS-backed stdlib surface over kernel32 (Runtime/os.brava,
	// findings #707, #720), bound by Environment's and File's short
	// forms: File.OsName and its Environment / File operations.
	"@brava_rt_os_read_all":            `ptr @brava_rt_os_read_all(ptr)`,
	"@brava_rt_os_name_from_string":    `ptr @brava_rt_os_name_from_string(ptr)`,
	"@brava_rt_os_name_decode":         `ptr @brava_rt_os_name_decode(ptr, i1)`,
	"@brava_rt_os_name_file_name":      `ptr @brava_rt_os_name_file_name(ptr)`,
	"@brava_rt_os_name_directory_name": `ptr @brava_rt_os_name_directory_name(ptr)`,
	"@brava_rt_os_name_extension":      `ptr @brava_rt_os_name_extension(ptr)`,
	"@brava_rt_os_name_join":           `ptr @brava_rt_os_name_join(ptr)`,
	"@brava_rt_os_env":                 `ptr @brava_rt_os_env(ptr)`,
	"@brava_rt_os_env_all":             `ptr @brava_rt_os_env_all()`,
	"@brava_rt_native_locale":          `ptr @brava_rt_native_locale()`,
	// The File family (Runtime/os.brava policy over the platform's
	// plat_* primitives, finding #1833). The i64 results are error
	// classes (0: success) or the value asked for.
	"@brava_rt_os_file_write_bytes":   `i64 @brava_rt_os_file_write_bytes(ptr, ptr, i1)`,
	"@brava_rt_os_file_write_text":    `i64 @brava_rt_os_file_write_text(ptr, ptr, i1)`,
	"@brava_rt_os_file_kind":          `i64 @brava_rt_os_file_kind(ptr)`,
	"@brava_rt_os_file_stat_code":     `i64 @brava_rt_os_file_stat_code(ptr)`,
	"@brava_rt_os_file_size":          `i64 @brava_rt_os_file_size(ptr)`,
	"@brava_rt_os_utf8_length":        `i64 @brava_rt_os_utf8_length(ptr)`,
	"@brava_rt_os_list_length":        `i64 @brava_rt_os_list_length(ptr)`,
	"@brava_rt_os_file_mkdir":         `i64 @brava_rt_os_file_mkdir(ptr)`,
	"@brava_rt_os_file_delete":        `i64 @brava_rt_os_file_delete(ptr)`,
	"@brava_rt_os_file_delete_tree":   `ptr @brava_rt_os_file_delete_tree(ptr, ptr)`,
	"@brava_rt_os_file_rmdir":         `i64 @brava_rt_os_file_rmdir(ptr)`,
	"@brava_rt_os_file_rename":        `i64 @brava_rt_os_file_rename(ptr, ptr)`,
	"@brava_rt_os_file_rename_backup": `ptr @brava_rt_os_file_rename_backup(ptr, ptr)`,
	"@brava_rt_os_file_staged_rename": `i64 @brava_rt_os_file_staged_rename(ptr, ptr, ptr)`,
	"@brava_rt_os_file_copy":          `i64 @brava_rt_os_file_copy(ptr, ptr)`,
	"@brava_rt_os_file_list":          `ptr @brava_rt_os_file_list(ptr, ptr)`,
	"@brava_rt_os_file_list_code":     `i64 @brava_rt_os_file_list_code(ptr)`,
	"@brava_rt_os_text_of_bytes":      `ptr @brava_rt_os_text_of_bytes(ptr)`,
	"@brava_rt_os_lines_of_bytes":     `ptr @brava_rt_os_lines_of_bytes(ptr)`,
	// Open regular-file stream handles and operate on one chunk at a time.
	"@brava_rt_os_stream_file_open":  `i64 @brava_rt_os_stream_file_open(ptr, i64)`,
	"@brava_rt_os_stream_file_read":  `ptr @brava_rt_os_stream_file_read(i64, i64)`,
	"@brava_rt_os_stream_file_write": `i64 @brava_rt_os_stream_file_write(i64, ptr)`,
	"@brava_rt_os_stream_file_seek":  `i64 @brava_rt_os_stream_file_seek(i64, i64, i1)`,
	"@brava_rt_os_stream_file_close": `void @brava_rt_os_stream_file_close(i64)`,
	// Dos.run / Dos.run_shell (Runtime/dos.brava, finding #718).
	"@brava_rt_dos_command_line":       `ptr @brava_rt_dos_command_line(ptr)`,
	"@brava_rt_dos_shell_command_line": `ptr @brava_rt_dos_shell_command_line(ptr)`,
	"@brava_rt_dos_exec":               `ptr @brava_rt_dos_exec(ptr, ptr, i64, i1, ptr, ptr)`,

	"@brava_rt_dos_stream_spawn":      `i64 @brava_rt_dos_stream_spawn(ptr, ptr, ptr, i64, i64, i64, i1, i1, i64)`,
	"@brava_rt_dos_stream_take":       `i64 @brava_rt_dos_stream_take(i64, i64)`,
	"@brava_rt_dos_stream_poll":       `i64 @brava_rt_dos_stream_poll(i64)`,
	"@brava_rt_dos_stream_terminate":  `i1 @brava_rt_dos_stream_terminate(i64)`,
	"@brava_rt_dos_stream_release":    `void @brava_rt_dos_stream_release(i64, i64)`,
	"@brava_rt_dos_stream_close_pipe": `void @brava_rt_dos_stream_close_pipe(i64)`,
	"@brava_rt_dos_stream_read":       `ptr @brava_rt_dos_stream_read(i64, i64, i64)`,
	"@brava_rt_dos_stream_write":      `i64 @brava_rt_dos_stream_write(i64, ptr, i64)`,
	"@brava_rt_dos_stream_pause":      `void @brava_rt_dos_stream_pause()`,
	"@brava_rt_dos_stream_now":        `i64 @brava_rt_dos_stream_now()`,
	"@brava_rt_panic":                 `void @brava_rt_panic(ptr, i64)`,
	"@brava_rt_fatal":                 `void @brava_rt_fatal(i64, ptr)`,
	// The program's first act (Runtime/fatal.brava): the unhandled-exception
	// filter that ends a platform exception as a ForeignFault (R-15-CAT-7).
	"@brava_rt_program_start": `void @brava_rt_program_start()`,
	// The memory freeze of the fixed mode (Runtime/freeze.brava,
	// R-14-NOALLOC-10): `main` brackets its call of the steady-state function.
	"@brava_rt_freeze_enter": `void @brava_rt_freeze_enter()`,
	"@brava_rt_freeze_leave": `void @brava_rt_freeze_leave()`,
	// Finding #43 M2: re-raise an in-progress panic without re-snapshotting
	// the sink stack. Emitted by WithStmt's release-on-unwind path after
	// the user `when panic(e)` handler (if any) and the reverse-order
	// release dispatches have run.
	"@brava_rt_panic_resume": `void @brava_rt_panic_resume()`,
	// propagation by return (oir_p6.go, D-RC-14)
	"@brava_rt_panic_unwound": `void @brava_rt_panic_unwound()`,
	// Finding #43 M6: bracket the panic-unwind release loop so a
	// release-time panic cannot corrupt the original panic's payload
	// + snapshot. Save/restore writes a buffer of panicStateSize bytes
	// (panic_state.brava's layout).
	"@brava_rt_panic_save_state": `void @brava_rt_panic_save_state(ptr)`,
	// #1066: a recovered panic's payload released (panic_state.brava)
	"@brava_rt_panic_release_state": `void @brava_rt_panic_release_state(ptr)`,
	// #1135: a released Releasable's storage given back by its header
	"@brava_rt_store_release":       `void @brava_rt_store_release(ptr)`,
	"@brava_rt_panic_restore_state": `void @brava_rt_panic_restore_state(ptr)`,
	// Finding #43 M6b: record a release-time panic into the saved
	// panic's PanicInfo.suppressed list. Called from WithStmt's
	// per-release caught arm before brava_rt_panic_restore_state
	// runs (while @brava_panic_info still carries the release-
	// time pointer). brava_rt_panic_suppressed_count exposes the
	// list length to user code via Panic.suppressed_count(info).
	"@brava_rt_panic_record_suppressed": `void @brava_rt_panic_record_suppressed(ptr)`,
	"@brava_rt_panic_suppressed_count":  `i64 @brava_rt_panic_suppressed_count(ptr)`,
	"@brava_rt_alloc":                   `ptr @brava_rt_alloc(i64)`,
	// (noalias: fresh storage no other pointer reaches, as malloc's)
	"@brava_rt_acquire": `noalias ptr @brava_rt_acquire(i64, i64)`,
	// (a cell on a boundary above 16 bytes, value-representation design 3.2)
	"@brava_rt_acquire_aligned": `noalias ptr @brava_rt_acquire_aligned(i64, i64, i64)`,
	"@brava_rt_free":            `void @brava_rt_free(ptr)`,
	// the release queue (Runtime/release.brava, R-00-PERF-4): a holder's
	// last drop queues it; the program's end drains the queue
	"@brava_rt_release_described_object": `void @brava_rt_release_described_object(ptr, ptr, i1)`,
	"@brava_rt_release_object":           `void @brava_rt_release_object(ptr, ptr)`,
	"@brava_rt_release_object_now":       `void @brava_rt_release_object_now(ptr, ptr)`,
	"@brava_rt_release_drain_all":        `void @brava_rt_release_drain_all()`,
	"@brava_rt_store_check":              `void @brava_rt_store_check(ptr)`,
	"@brava_rt_store_tally":              `void @brava_rt_store_tally(i64)`,
	// Finding #442: `digits ** digits` (runtime/realpow.brava).
	"@brava_rt_real_pow": `double @brava_rt_real_pow(double, double)`,
	// Finding #617: correctly rounded binary32 maths (runtime/realmath32.brava).
	"@brava_rt_real_pow32":    `double @brava_rt_real_pow32(double, double)`,
	"@brava_rt_real_exp32":    `double @brava_rt_real_exp32(double)`,
	"@brava_rt_real_ln32":     `double @brava_rt_real_ln32(double)`,
	"@brava_rt_real_log2_32":  `double @brava_rt_real_log2_32(double)`,
	"@brava_rt_real_log10_32": `double @brava_rt_real_log10_32(double)`,
	"@brava_rt_real_cbrt32":   `double @brava_rt_real_cbrt32(double)`,
	"@brava_rt_real_sin32":    `double @brava_rt_real_sin32(double)`,
	"@brava_rt_real_cos32":    `double @brava_rt_real_cos32(double)`,
	"@brava_rt_real_tan32":    `double @brava_rt_real_tan32(double)`,
	"@brava_rt_real_asin32":   `double @brava_rt_real_asin32(double)`,
	"@brava_rt_real_acos32":   `double @brava_rt_real_acos32(double)`,
	"@brava_rt_real_atan32":   `double @brava_rt_real_atan32(double)`,
	"@brava_rt_real_atan2_32": `double @brava_rt_real_atan2_32(double, double)`,
	// A String is a List(CodePoint) (R-03-STRING-4): the runtime's text
	// entry points are the boundary's (Runtime/strings.brava): the
	// one-element String of a code point (String.from_code_point,
	// finding #54; RangeOverflow past 0x10FFFF), the String of ASCII
	// bytes a number formatter wrote, the UTF-8 decoding of bytes and the
	// bytes of an encoding.
	"@brava_rt_code_point_text":  `ptr @brava_rt_code_point_text(i64)`,
	"@brava_rt_text_of_ascii":    `ptr @brava_rt_text_of_ascii(ptr, i64)`,
	"@brava_rt_text_from_utf8":   `ptr @brava_rt_text_from_utf8(ptr, i64)`,
	"@brava_rt_utf8_byte_length": `i64 @brava_rt_utf8_byte_length(ptr)`,
	"@brava_rt_string_to_bytes":  `ptr @brava_rt_string_to_bytes(ptr)`,
	// a List of Lists (List(String) among them): element-wise by seq_eq
	"@brava_rt_seq_eq_nested":       `i1 @brava_rt_seq_eq_nested(ptr, ptr)`,
	"@brava_rt_seq_index_of_nested": `i64 @brava_rt_seq_index_of_nested(ptr, ptr)`,
	"@brava_rt_seq_append2":         `void @brava_rt_seq_append2(ptr, i64, i64)`,
	"@brava_rt_seq_seq_new":         `ptr @brava_rt_seq_seq_new()`,
	"@brava_rt_seq_extend":          `void @brava_rt_seq_extend(ptr, ptr)`,
	"@brava_rt_seq_append_ascii":    `void @brava_rt_seq_append_ascii(ptr, ptr, i64)`,
	"@brava_rt_seq_append_int":      `void @brava_rt_seq_append_int(ptr, i64)`,
	"@brava_rt_int_text_length":     `i64 @brava_rt_int_text_length(i64)`,
	"@brava_rt_seq_widen":           `ptr @brava_rt_seq_widen(ptr, i64, i64)`,
	// Finding #534: Discrete.parse / try_parse of an integer range.
	"@brava_rt_string_parse_decimal": `i64 @brava_rt_string_parse_decimal(ptr, i64, i64, ptr)`,
	"@brava_rt_print":                `void @brava_rt_print(ptr)`,
	"@brava_rt_print_line":           `void @brava_rt_print_line(ptr)`,
	"@brava_rt_read_line":            `ptr @brava_rt_read_line()`,
	"@brava_rt_read_bytes":           `ptr @brava_rt_read_bytes(i64)`,
	"@brava_rt_int_to_string":        `ptr @brava_rt_int_to_string(i64)`,
	"@brava_rt_hex_to_string":        `ptr @brava_rt_hex_to_string(i64)`,
	"@brava_rt_real_to_string":       `ptr @brava_rt_real_to_string(double)`,
	"@brava_rt_real32_to_string":     `ptr @brava_rt_real32_to_string(double)`,
	"@brava_rt_real_write":           `i64 @brava_rt_real_write(double, ptr)`,
	"@brava_rt_task_slot_get":        `ptr @brava_rt_task_slot_get(i64)`,
	"@brava_rt_task_slot_set":        `void @brava_rt_task_slot_set(i64, ptr)`,
	"@brava_rt_task_slots_end":       `void @brava_rt_task_slots_end()`,
	"@brava_rt_heap_exit_report":     `void @brava_rt_heap_exit_report()`,
	"@brava_rt_task_keep_box":        `void @brava_rt_task_keep_box(ptr)`,
	"@brava_rt_real32_write":         `i64 @brava_rt_real32_write(double, ptr)`,
	"@brava_rt_bool_to_string":       `ptr @brava_rt_bool_to_string(i1)`,
	"@brava_rt_int_power":            `i64 @brava_rt_int_power(i64, i64)`,
	"@brava_rt_seq_new_raw":          `ptr @brava_rt_seq_new_raw()`,
	"@brava_rt_seq_new_desc":         `ptr @brava_rt_seq_new_desc(i64)`,
	"@brava_rt_seq_new_cap":          `ptr @brava_rt_seq_new_cap(i64, i64)`,
	"@brava_rt_seq_new_cap_tag":      `ptr @brava_rt_seq_new_cap_tag(i64, i64, i64)`,
	"@brava_rt_seq_new_raw_tag":      `ptr @brava_rt_seq_new_raw_tag(i64)`,
	"@brava_rt_seq_new_tagged":       `ptr @brava_rt_seq_new_tagged(i64, i64)`,
	"@brava_rt_seq_new_like":         `ptr @brava_rt_seq_new_like(ptr)`,
	// Layouts (§16.11, finding #570): runtime/layout.brava.
	"@brava_rt_layout_fail":         `void @brava_rt_layout_fail(ptr, i64, ptr, i64, i64)`,
	"@brava_rt_layout_read":         `i64 @brava_rt_layout_read(ptr, ptr, i64, i64, ptr, i64)`,
	"@brava_rt_layout_write":        `void @brava_rt_layout_write(ptr, ptr, i64, i64, i64)`,
	"@brava_rt_layout_read_varint":  `i64 @brava_rt_layout_read_varint(ptr, ptr, i64, ptr, i64)`,
	"@brava_rt_layout_write_varint": `void @brava_rt_layout_write_varint(ptr, ptr, i64, i64)`,
	"@brava_rt_layout_align_read":   `void @brava_rt_layout_align_read(ptr, ptr, i64, i64, ptr, i64)`,
	"@brava_rt_layout_align_write":  `void @brava_rt_layout_align_write(ptr, ptr, i64, i64)`,
	"@brava_rt_layout_finish":       `void @brava_rt_layout_finish(ptr, ptr, i64, ptr, i64)`,
	"@brava_rt_layout_read_string":  `ptr @brava_rt_layout_read_string(ptr, ptr, i64, i64, i64, ptr, i64)`,
	"@brava_rt_layout_write_string": `void @brava_rt_layout_write_string(ptr, ptr, ptr, i64, i64)`,
	"@brava_rt_layout_string_bytes": `i64 @brava_rt_layout_string_bytes(ptr)`,
	"@brava_rt_layout_clamp_string": `ptr @brava_rt_layout_clamp_string(ptr, i64)`,
	// Hardware.Raw (R-17-HW-14, finding #572).
	"@brava_rt_layout_raw_new":         `ptr @brava_rt_layout_raw_new(ptr, i64)`,
	"@brava_rt_layout_raw_from_memory": `ptr @brava_rt_layout_raw_from_memory(ptr, i64)`,
	"@brava_rt_layout_raw_bytes":       `ptr @brava_rt_layout_raw_bytes(ptr)`,
	"@brava_rt_layout_raw_bits":        `i64 @brava_rt_layout_raw_bits(ptr)`,
	"@brava_rt_layout_raw_finish":      `void @brava_rt_layout_raw_finish(ptr, ptr, i64)`,
	"@brava_rt_seq_append":             `void @brava_rt_seq_append(ptr, i64)`,
	"@brava_rt_seq_reserve":            `void @brava_rt_seq_reserve(ptr, i64)`,
	// Finding #289 cluster A4 — List(T).fill(n, v): fresh seq of n
	// copies of the i64-slot value v.
	"@brava_rt_seq_fill_desc": `ptr @brava_rt_seq_fill_desc(i64, i64, i64)`,
	"@brava_rt_seq_dup_all":   `void @brava_rt_seq_dup_all(ptr)`,
	// Finding #141 — persistent append. seq_clone shared with
	// findings #142 (insert) / #143 (put) once they land.
	"@brava_rt_seq_clone":             `ptr @brava_rt_seq_clone(ptr)`,
	"@brava_rt_seq_free":              `void @brava_rt_seq_free(ptr)`,
	"@brava_rt_seq_dup_last":          `void @brava_rt_seq_dup_last(ptr)`,
	"@brava_rt_seq_drop_slot":         `void @brava_rt_seq_drop_slot(ptr, i64, i64)`,
	"@brava_rt_seq_dup_slot":          `void @brava_rt_seq_dup_slot(ptr, i64, i64)`,
	"@brava_rt_seq_append_persistent": `ptr @brava_rt_seq_append_persistent(ptr, i64)`,
	// Finding #149 — List merge (concatenation): fresh List of a's
	// elements followed by b's. Both operands and the result are ptr.
	"@brava_rt_seq_concat": `ptr @brava_rt_seq_concat(ptr, ptr)`,
	// Finding #269 — §14.2 / §17.13 Args. The runtime parses the process
	// command line (GetCommandLineW) on each call; argv is no longer
	// faked. arg_count returns the user-argument count (programme name
	// excluded); arg(i) returns the i-th user argument as an OsName,
	// panicking IndexOutOfRange past the end; program_name returns
	// token 0; os_args returns a List(OsName) of every user argument.
	"@brava_rt_arg_count":    `i64 @brava_rt_arg_count()`,
	"@brava_rt_arg":          `ptr @brava_rt_arg(i64)`,
	"@brava_rt_program_name": `ptr @brava_rt_program_name()`,
	"@brava_rt_os_args":      `ptr @brava_rt_os_args(ptr)`,
	// Finding #234 — element-wise List equality. seq_eq compares the
	// i64 slots (scalar/Count/Byte/enum/range elements); seq_eq_str
	// loads each slot as a String pointer and compares byte content
	// (the #154 element case). Both return i1 so the `==` site lowers
	// directly to a Boolean without a truthiness coerce.
	"@brava_rt_seq_eq": `i1 @brava_rt_seq_eq(ptr, ptr)`,
	// Finding #319 — Set/Map structural equality (R-17-SET-5 /
	// R-17-MAP-6): order-insensitive same-elements / same-pairs.
	"@brava_rt_set_eq":      `i1 @brava_rt_set_eq(ptr, ptr)`,
	"@brava_rt_set_eq_seq":  `i1 @brava_rt_set_eq_seq(ptr, ptr)`,
	"@brava_rt_coll_eq":     `i1 @brava_rt_coll_eq(ptr, ptr)`,
	"@brava_rt_coll_eq_seq": `i1 @brava_rt_coll_eq_seq(ptr, ptr)`,
	// Finding #407: kind-aware Map equality (String values by content).
	"@brava_rt_coll_eq_kinds": `i1 @brava_rt_coll_eq_kinds(ptr, ptr, i64, i64)`,
	// Finding #233 — lexicographic List ordering (`<`). seq_lt compares
	// i64 slots (signed); seq_lt_str compares String elements by byte
	// content; seq_lt_nested compares nested-List elements via inner
	// seq_lt. The lowerer derives `>`/`<=`/`>=` by operand swap +
	// negation, so only the `<` primitive per element kind is needed.
	"@brava_rt_seq_lt":        `i1 @brava_rt_seq_lt(ptr, ptr)`,
	"@brava_rt_seq_lt_nested": `i1 @brava_rt_seq_lt_nested(ptr, ptr)`,
	"@brava_rt_seq_lt_word":   `i1 @brava_rt_seq_lt_word(ptr, ptr)`,
	"@brava_rt_seq_lt_box":    `i1 @brava_rt_seq_lt_box(ptr, ptr)`,
	"@brava_rt_seq_length":    `i64 @brava_rt_seq_length(ptr)`,
	"@brava_rt_seq_at":        `i64 @brava_rt_seq_at(ptr, i64)`,
	"@brava_rt_seq_set":       `void @brava_rt_seq_set(ptr, i64, i64)`,
	"@brava_rt_seq_clear":     `void @brava_rt_seq_clear(ptr)`, // finding #159
	"@brava_rt_seq_first":     `i64 @brava_rt_seq_first(ptr)`,
	"@brava_rt_seq_last":      `i64 @brava_rt_seq_last(ptr)`,
	"@brava_rt_seq_remove":    `i64 @brava_rt_seq_remove(ptr, i64)`,
	// §13 task runtime (Runtime/sched.brava, channels.brava, tasks.brava; finding #586).
	"@brava_rt_chan_new":             `ptr @brava_rt_chan_new(i64, i64, i64)`,
	"@brava_rt_chan_send":            `void @brava_rt_chan_send(ptr, i64)`,
	"@brava_rt_chan_retain":          `void @brava_rt_chan_retain(ptr, i64)`,
	"@brava_rt_chan_release":         `void @brava_rt_chan_release(ptr, i64)`,
	"@brava_rt_chan_receive":         `i64 @brava_rt_chan_receive(ptr)`,
	"@brava_rt_chan_try_send":        `i1 @brava_rt_chan_try_send(ptr, i64)`,
	"@brava_rt_chan_try_receive":     `i1 @brava_rt_chan_try_receive(ptr, ptr)`,
	"@brava_rt_chan_send_seq":        `void @brava_rt_chan_send_seq(ptr, ptr)`,
	"@brava_rt_chan_try_send_seq":    `i1 @brava_rt_chan_try_send_seq(ptr, ptr)`,
	"@brava_rt_chan_receive_seq":     `void @brava_rt_chan_receive_seq(ptr, ptr)`,
	"@brava_rt_chan_try_receive_seq": `i1 @brava_rt_chan_try_receive_seq(ptr, ptr)`,
	"@brava_rt_chan_len":             `i64 @brava_rt_chan_len(ptr)`,
	"@brava_rt_task_go":              `void @brava_rt_task_go(ptr)`,
	"@brava_rt_task_token":           `ptr @brava_rt_task_token(ptr)`,
	"@brava_rt_task_retain":          `void @brava_rt_task_retain(ptr)`,
	"@brava_rt_task_release":         `void @brava_rt_task_release(ptr)`,
	"@brava_rt_task_keep_result":     `void @brava_rt_task_keep_result(ptr)`,
	"@brava_rt_sched_select_wait":    `void @brava_rt_sched_select_wait(ptr, i64)`,
	"@brava_rt_remote_link_ready":    `i1 @brava_rt_remote_link_ready(i64)`,
	"@brava_rt_sched_select_arm":     `void @brava_rt_sched_select_arm(ptr, i64)`,
	"@brava_rt_sched_select_disarm":  `i1 @brava_rt_sched_select_disarm()`,
	"@brava_rt_sched_preempt":        `void @brava_rt_sched_preempt()`,
	"@brava_rt_task_start":           `ptr @brava_rt_task_start(ptr, ptr, ptr, ptr)`,
	"@brava_rt_task_join":            `i64 @brava_rt_task_join(ptr)`,
	"@brava_rt_task_is_complete":     `i1 @brava_rt_task_is_complete(ptr)`,
	"@brava_rt_task_kill":            `void @brava_rt_task_kill(ptr)`,
	"@brava_rt_scope_new":            `ptr @brava_rt_scope_new()`,
	"@brava_rt_scope_release":        `void @brava_rt_scope_release(ptr)`,
	// §16.4 callbacks (Runtime/callbacks.brava, finding #600).
	"@brava_rt_cb_new":                `ptr @brava_rt_cb_new(i64, i64, i64, i64, ptr)`,
	"@brava_rt_cb_put":                `void @brava_rt_cb_put(ptr, ptr)`,
	"@brava_rt_cb_get":                `i64 @brava_rt_cb_get(ptr)`,
	"@brava_rt_cb_request":            `i64 @brava_rt_cb_request(ptr, ptr)`,
	"@brava_rt_cb_receive":            `i64 @brava_rt_cb_receive(ptr)`,
	"@brava_rt_cb_try_receive":        `i1 @brava_rt_cb_try_receive(ptr, ptr)`,
	"@brava_rt_cb_send":               `void @brava_rt_cb_send(ptr, i64)`,
	"@brava_rt_cb_try_send":           `i1 @brava_rt_cb_try_send(ptr, i64)`,
	"@brava_rt_cb_respond":            `void @brava_rt_cb_respond(ptr, i64)`,
	"@brava_rt_cb_count":              `i64 @brava_rt_cb_count(ptr)`,
	"@brava_rt_cb_own":                `void @brava_rt_cb_own(ptr, ptr)`,
	"@brava_rt_cb_obj":                `ptr @brava_rt_cb_obj(ptr)`,
	"@brava_rt_cb_teardown":           `void @brava_rt_cb_teardown()`,
	"@brava_rt_seq_remove_persistent": `ptr @brava_rt_seq_remove_persistent(ptr, i64)`, // finding #258
	"@brava_rt_seq_index_of":          `i64 @brava_rt_seq_index_of(ptr, i64)`,          // finding #258
	"@brava_rt_seq_reverse":           `ptr @brava_rt_seq_reverse(ptr)`,
	"@brava_rt_seq_sort":              `void @brava_rt_seq_sort(ptr, i64)`,                 // brief 85 — List.sort
	"@brava_rt_seq_sort_minrun":       `void @brava_rt_seq_sort_minrun(ptr, i64, i64)`,     // brief 85 — minrun knob
	"@brava_rt_seq_sort_keyed":        `void @brava_rt_seq_sort_keyed(ptr, ptr, i64, i64)`, // brief 85 — order_by; #249 trailing i64 = descending
	// Finding #239 — comparator kernel: the trailing ptr is the element
	// type's `<` passed as a function pointer (the kernel calls it
	// indirectly per comparison).
	"@brava_rt_seq_sort_cmp": `void @brava_rt_seq_sort_cmp(ptr, ptr)`, // #239 — List.sort by group/class `<`
	// Finding #246 item 2 — keyed comparator kernel: sort payload by a
	// parallel keys array, ordering keys through the trailing `<` function
	// pointer. The order_by sibling of seq_sort_cmp.
	"@brava_rt_seq_sort_keyed_cmp": `void @brava_rt_seq_sort_keyed_cmp(ptr, ptr, ptr, i64)`, // #246 — order_by by group/class `<`; #249 trailing i64 = descending
	// Finding #142 — persistent List.insert returns a fresh @Byte.
	// seq_clone is declared above (finding #141), shared by every
	// persistent-form runtime entry (Map is seq-backed so coll_*_persistent
	// also routes through it).
	"@brava_rt_seq_insert_persistent": `ptr @brava_rt_seq_insert_persistent(ptr, i64, i64)`,
	"@brava_rt_seq_insert_inplace":    `void @brava_rt_seq_insert_inplace(ptr, i64, i64)`, // finding #238
	"@brava_rt_seq_prepend_inplace":   `void @brava_rt_seq_prepend_inplace(ptr, i64)`,     // finding #160
	"@brava_rt_seq_slice":             `ptr @brava_rt_seq_slice(ptr, i64, i64)`,
	"@brava_rt_seq_slice_inplace":     `void @brava_rt_seq_slice_inplace(ptr, i64, i64)`, // finding #2272
	"@brava_rt_seq_gather":            `ptr @brava_rt_seq_gather(ptr, ptr)`,
	"@brava_rt_seq_take":              `ptr @brava_rt_seq_take(ptr, i64)`,
	"@brava_rt_seq_iterator":          `ptr @brava_rt_seq_iterator(ptr)`,
	"@brava_rt_seq_iter_next":         `i64 @brava_rt_seq_iter_next(ptr)`,
	"@brava_rt_seq_iter_has_next":     `i1 @brava_rt_seq_iter_has_next(ptr)`,
	// a slot read with no check (the index is in range by construction: a
	// pack's walk, lower/store.go)
	"@brava_rt_seq_slot":         `i64 @brava_rt_seq_slot(ptr, i64)`,
	"@brava_rt_exact_format_int": `ptr @brava_rt_exact_format_int(i64, i64)`,
	// Decimal/i128 M2 (finding #52): scaled-integer delta-to-string.
	// The helper takes the scaled value (i128 narrowed to i64 by the
	// lowerer — values outside i64 range are not yet supported), the
	// type's natural K, and the requested K (which may differ from the
	// natural one when the f-string `:.N` form shortens or zero-extends
	// the fraction). Implementation in runtime/convert.brava via the
	// existing exact_format_int — see decimal_to_string.
	"@brava_rt_decimal_to_string": `ptr @brava_rt_decimal_to_string(i64, i64, i64)`,
	// Finding #463 — Format.fixed (R-17-FORMAT-1), runtime/fixed.brava:
	// decimal_fixed(w3, w2, w1, w0, negative, natural_k, places, mode) for delta and integer
	// values, real_fixed(value, places, mode) for digits values; mode is
	// the Math.Rounding ordinal.
	"@brava_rt_decimal_fixed": `ptr @brava_rt_decimal_fixed(i64, i64, i64, i64, i64, i64, i64, i64)`,
	"@brava_rt_real_fixed":    `ptr @brava_rt_real_fixed(double, i64, i64)`,
	// Finding #468 — Math.round with a mode on delta values.
	"@brava_rt_decimal_round_up": `i64 @brava_rt_decimal_round_up(i64, i64, i64, i64)`,
	"@brava_rt_coll_put":         `void @brava_rt_coll_put(ptr, ptr, i64)`,
	"@brava_rt_coll_sort_ord":    `void @brava_rt_coll_sort_ord(ptr)`, // an ordered Map settled and merge sorted
	"@brava_rt_coll_settle":      `void @brava_rt_coll_settle(ptr)`,   // pending run merged: the Map is one ascending run
	// finding #2091: an ordered reader's view of a Map, no shared value written
	"@brava_rt_coll_ordered":       `ptr @brava_rt_coll_ordered(ptr)`,
	"@brava_rt_coll_ordered_done":  `void @brava_rt_coll_ordered_done(ptr, ptr)`,
	"@brava_rt_coll_ordered_owned": `ptr @brava_rt_coll_ordered_owned(ptr)`,
	"@brava_rt_coll_get":           `i64 @brava_rt_coll_get(ptr, ptr)`,
	"@brava_rt_coll_get_seq":       `i64 @brava_rt_coll_get_seq(ptr, ptr)`,
	// Finding #423: Map-literal computed keys must be distinct.
	"@brava_rt_coll_put_unique":     `void @brava_rt_coll_put_unique(ptr, ptr, i64)`,
	"@brava_rt_coll_put_unique_seq": `void @brava_rt_coll_put_unique_seq(ptr, ptr, i64)`,
	"@brava_rt_coll_gather":         `ptr @brava_rt_coll_gather(ptr, ptr)`,
	"@brava_rt_coll_gather_seq":     `ptr @brava_rt_coll_gather_seq(ptr, ptr)`,
	"@brava_rt_coll_gather_eq":      `ptr @brava_rt_coll_gather_eq(ptr, ptr, ptr)`,
	// Finding #101 — Set / Map merge primitives. set_* operate on
	// seq-backed Sets; coll_merge[/_str] operate on coll-backed Maps
	// with the _str variant for TkString keys.
	"@brava_rt_set_merge":      `ptr @brava_rt_set_merge(ptr, ptr)`,
	"@brava_rt_set_intersect":  `ptr @brava_rt_set_intersect(ptr, ptr)`,
	"@brava_rt_set_difference": `ptr @brava_rt_set_difference(ptr, ptr)`,
	// Finding #116 — Set.add persistent shape; element passed as i64.
	"@brava_rt_set_add": `ptr @brava_rt_set_add(ptr, i64)`,
	// Finding #138 — Set.add mutable shape; void return, in-place append.
	"@brava_rt_set_add_inplace": `void @brava_rt_set_add_inplace(ptr, i64)`,
	// Finding #117 — Set / Map remove (persistent shapes). No-op when
	// the element / key is absent (no panic, no count change).
	"@brava_rt_set_remove":      `ptr @brava_rt_set_remove(ptr, i64)`,
	"@brava_rt_coll_remove":     `ptr @brava_rt_coll_remove(ptr, ptr)`,
	"@brava_rt_coll_remove_seq": `ptr @brava_rt_coll_remove_seq(ptr, ptr)`,
	// Finding #140 — Set / Map remove (mutable in-place shapes).
	"@brava_rt_set_remove_inplace":      `void @brava_rt_set_remove_inplace(ptr, i64)`,
	"@brava_rt_coll_remove_inplace":     `void @brava_rt_coll_remove_inplace(ptr, ptr)`,
	"@brava_rt_coll_remove_inplace_seq": `void @brava_rt_coll_remove_inplace_seq(ptr, ptr)`,
	// Finding #143 — Map.put persistent (returns a fresh Map; original
	// coll unchanged). _str variant for TkString keys.
	"@brava_rt_coll_put_persistent":     `ptr @brava_rt_coll_put_persistent(ptr, ptr, i64)`,
	"@brava_rt_coll_put_persistent_seq": `ptr @brava_rt_coll_put_persistent_seq(ptr, ptr, i64)`,
	// #401 — group / class keys and elements compare by the type's `==`
	// (passed as a function pointer, the seq_sort_cmp channel).
	"@brava_rt_coll_get_eq":            `i64 @brava_rt_coll_get_eq(ptr, ptr, ptr)`,
	"@brava_rt_coll_contains_eq":       `i1 @brava_rt_coll_contains_eq(ptr, ptr, ptr)`,
	"@brava_rt_coll_put_eq":            `void @brava_rt_coll_put_eq(ptr, ptr, i64, ptr)`,
	"@brava_rt_coll_put_unique_eq":     `void @brava_rt_coll_put_unique_eq(ptr, ptr, i64, ptr)`,
	"@brava_rt_coll_put_persistent_eq": `ptr @brava_rt_coll_put_persistent_eq(ptr, ptr, i64, ptr)`,
	"@brava_rt_coll_remove_eq":         `ptr @brava_rt_coll_remove_eq(ptr, ptr, ptr)`,
	"@brava_rt_coll_remove_inplace_eq": `void @brava_rt_coll_remove_inplace_eq(ptr, ptr, ptr)`,
	"@brava_rt_coll_merge_eq":          `ptr @brava_rt_coll_merge_eq(ptr, ptr, ptr)`,
	"@brava_rt_set_add_eq":             `ptr @brava_rt_set_add_eq(ptr, i64, ptr)`,
	"@brava_rt_set_add_inplace_eq":     `void @brava_rt_set_add_inplace_eq(ptr, i64, ptr)`,
	"@brava_rt_set_remove_eq":          `ptr @brava_rt_set_remove_eq(ptr, i64, ptr)`,
	"@brava_rt_set_remove_inplace_eq":  `void @brava_rt_set_remove_inplace_eq(ptr, i64, ptr)`,
	"@brava_rt_set_merge_eq":           `ptr @brava_rt_set_merge_eq(ptr, ptr, ptr)`,
	"@brava_rt_set_intersect_eq":       `ptr @brava_rt_set_intersect_eq(ptr, ptr, ptr)`,
	"@brava_rt_set_difference_eq":      `ptr @brava_rt_set_difference_eq(ptr, ptr, ptr)`,
	// the in-place Set algebra and Map merge (finding #2271)
	"@brava_rt_set_merge_inplace":  `void @brava_rt_set_merge_inplace(ptr, ptr, i64, ptr)`,
	"@brava_rt_set_filter_inplace": `void @brava_rt_set_filter_inplace(ptr, ptr, i64, i64, ptr)`,
	"@brava_rt_coll_merge_inplace": `void @brava_rt_coll_merge_inplace(ptr, ptr, i64, ptr)`,
	"@brava_rt_coll_put_seq":       `void @brava_rt_coll_put_seq(ptr, ptr, i64)`, // #408 — mutable put, String key
	"@brava_rt_coll_sort":          `void @brava_rt_coll_sort(ptr, i64)`,         // #408 — Map pairs ascending by key
	"@brava_rt_coll_sort_cmp":      `void @brava_rt_coll_sort_cmp(ptr, ptr)`,     // #408 — by group/class `<`
	"@brava_rt_coll_merge":         `ptr @brava_rt_coll_merge(ptr, ptr)`,
	"@brava_rt_coll_merge_seq":     `ptr @brava_rt_coll_merge_seq(ptr, ptr)`,
	// Finding #104 — Map contains primitives. i1 return so the
	// Brava call site lowers directly to a branch without an
	// explicit truthiness coerce.
	"@brava_rt_coll_contains":     `i1 @brava_rt_coll_contains(ptr, ptr)`,
	"@brava_rt_coll_contains_seq": `i1 @brava_rt_coll_contains_seq(ptr, ptr)`,
	// Finding #156 — Map.keys() / Map.values() view materialisation.
	"@brava_rt_coll_keys":   `ptr @brava_rt_coll_keys(ptr)`,
	"@brava_rt_coll_values": `ptr @brava_rt_coll_values(ptr)`,
	// Finding #148 — Set.contains membership query; element passed as
	// i64 (matches set_add / set_remove). i1 return so the call site
	// lowers directly to a branch.
	"@brava_rt_set_contains": `i1 @brava_rt_set_contains(ptr, i64)`,
	// Finding #154 — Set(String) byte-content membership / add / remove.
	// Element passed as ptr (Brava String); comparison via string_eq.
	"@brava_rt_set_contains_seq":       `i1 @brava_rt_set_contains_seq(ptr, ptr)`,
	"@brava_rt_set_add_seq":            `ptr @brava_rt_set_add_seq(ptr, ptr)`,
	"@brava_rt_set_add_inplace_seq":    `void @brava_rt_set_add_inplace_seq(ptr, ptr)`,
	"@brava_rt_set_remove_seq":         `ptr @brava_rt_set_remove_seq(ptr, ptr)`,
	"@brava_rt_set_remove_inplace_seq": `void @brava_rt_set_remove_inplace_seq(ptr, ptr)`,
	// Finding #111 — Comparable-key range slice for Set / Map.
	// Distinct from seq_slice (position-based, finding #100).
	"@brava_rt_set_range_slice":  `ptr @brava_rt_set_range_slice(ptr, i64, i64)`,
	"@brava_rt_coll_range_slice": `ptr @brava_rt_coll_range_slice(ptr, i64, i64)`,
	// Finding #464: String keys / elements compare by string_lt.
	"@brava_rt_set_range_slice_seq":  `ptr @brava_rt_set_range_slice_seq(ptr, ptr, ptr)`,
	"@brava_rt_coll_range_slice_seq": `ptr @brava_rt_coll_range_slice_seq(ptr, ptr, ptr)`,
	"@brava_rt_set_range_slice_cmp":  `ptr @brava_rt_set_range_slice_cmp(ptr, i64, i64, ptr)`, // #1312 by group/class `<`
	"@brava_rt_coll_range_slice_cmp": `ptr @brava_rt_coll_range_slice_cmp(ptr, i64, i64, ptr)`,
	"@brava_rt_field_get":            `i64 @brava_rt_field_get(ptr, ptr)`,
	"@brava_rt_field_set":            `void @brava_rt_field_set(ptr, ptr, i64)`,
	"@brava_rt_obj_new":              `ptr @brava_rt_obj_new(i64)`,
	"@brava_rt_with_release":         `void @brava_rt_with_release(ptr)`,
	"@brava_rt_read_char":            `i64 @brava_rt_read_char()`,
	"@brava_rt_has_input":            `i1 @brava_rt_has_input()`, // R-17-IO-5 (finding #1126)
	"@brava_rt_print_error":          `void @brava_rt_print_error(ptr)`,
	"@brava_rt_print_error_line":     `void @brava_rt_print_error_line(ptr)`,
	"@ExitProcess":                   `void @ExitProcess(i64)`,
	// Stage 3 (06a) — typed panic payload + PanicInfo delivery.
	// brava_rt_panic_value is the entry the lowerer emits for
	// `panic GroupValue(...)`; brava_rt_panic_info_new returns a
	// fresh zero-initialised PanicInfo group (40 bytes, five ptr/i64
	// slots). The get_* accessors are read by the TryStmt handler
	// path to bind PanicVar and (optional) InfoVar.
	"@brava_rt_panic_value": `void @brava_rt_panic_value(ptr, ptr)`,
	// Handler dispatch on the payload's type (R-15-TRY-2/3/4/9):
	// panic_typed / panic_user record the payload's type name; a
	// handler `case e is` tests the state saved at handler entry with
	// panic_state_is (`when X`) and panic_state_catchable (`when others`).
	"@brava_rt_panic_typed":             `void @brava_rt_panic_typed(ptr, ptr, ptr, ptr, i64)`,
	"@brava_rt_panic_user":              `void @brava_rt_panic_user(ptr, i64)`,
	"@brava_rt_panic_state_is":          `i1 @brava_rt_panic_state_is(ptr, ptr)`,
	"@brava_rt_panic_state_catchable":   `i1 @brava_rt_panic_state_catchable(ptr)`,
	"@brava_rt_panic_info_new":          `ptr @brava_rt_panic_info_new()`,
	"@brava_rt_panic_site":              `void @brava_rt_panic_site(ptr, i64, ptr)`,
	"@brava_rt_panic_head":              `void @brava_rt_panic_head(ptr)`,
	"@brava_rt_panic_merge_annotations": `void @brava_rt_panic_merge_annotations(ptr, ptr)`,
	"@brava_rt_panic_get_value":         `ptr @brava_rt_panic_get_value()`,
	"@brava_rt_panic_get_info":          `ptr @brava_rt_panic_get_info()`,
	"@brava_rt_panic_info_copy":         `ptr @brava_rt_panic_info_copy(ptr, ptr)`,
	"@brava_rt_panic_info_clone":        `ptr @brava_rt_panic_info_clone()`,
	// Stage 4 (06a) — three more catalogue panic helpers. Each writes
	// the catalogue type name to stderr and unwinds (or exits 134)
	// like brava_rt_panic.
	"@brava_rt_panic_empty_collection":   `void @brava_rt_panic_empty_collection()`,
	"@brava_rt_panic_step_zero":          `void @brava_rt_panic_step_zero()`,
	"@brava_rt_panic_allocation_failure": `void @brava_rt_panic_allocation_failure()`,
	"@brava_rt_panic_index_out_of_range": `void @brava_rt_panic_index_out_of_range()`,
	// Stage 3 (06b) — sink machinery. brava_rt_panic_register_impl is
	// the runtime entry the privileged Panic.register intrinsic emits
	// at each call site, taking the sink instance, its deliver function
	// pointer (captured at compile time via method_address), the
	// priority, the wall-clock budget in milliseconds and the owned flag (the
	// instance word is a counted reference the registry gives back). The release
	// entry removes a registered sink by slot+generation. The opaque
	// function-pointer extern signature is set generously to ptr; LLVM
	// permits calling through any compatible signature so the runtime
	// can invoke deliver(instance, record) at panic time.
	"@brava_rt_panic_register_impl":  `ptr @brava_rt_panic_register_impl(ptr, ptr, i64, i64, i64)`,
	"@brava_rt_panic_release_handle": `void @brava_rt_panic_release_handle(ptr)`,
	// Stage 5 (06b) — exit-code accessors. set_exit_code is callable
	// from a sink's deliver body to override the default 134; the
	// floor sink calls get to read the slot just before ExitProcess.
	"@brava_rt_panic_set_exit_code": `void @brava_rt_panic_set_exit_code(i64)`,
	"@brava_rt_panic_get_exit_code": `i64 @brava_rt_panic_get_exit_code()`,
	// Overflow intrinsics (no declare needed — LLVM recognises them).
	"@llvm.sadd.with.overflow.i64": `{i64, i1} @llvm.sadd.with.overflow.i64(i64, i64)`,
	"@llvm.ssub.with.overflow.i64": `{i64, i1} @llvm.ssub.with.overflow.i64(i64, i64)`,
	"@llvm.smul.with.overflow.i64": `{i64, i1} @llvm.smul.with.overflow.i64(i64, i64)`,
	// Finding #453: exact 128-bit integer intermediates.
	"@llvm.sadd.with.overflow.i128": `{i128, i1} @llvm.sadd.with.overflow.i128(i128, i128)`,
	"@llvm.ssub.with.overflow.i128": `{i128, i1} @llvm.ssub.with.overflow.i128(i128, i128)`,
	"@llvm.smul.with.overflow.i128": `{i128, i1} @llvm.smul.with.overflow.i128(i128, i128)`,
	// Math intrinsics — single x86 instructions via SSE/AVX/FMA.
	"@llvm.sqrt.f64":   `double @llvm.sqrt.f64(double)`,
	"@llvm.fabs.f64":   `double @llvm.fabs.f64(double)`,
	"@llvm.floor.f64":  `double @llvm.floor.f64(double)`,
	"@llvm.ceil.f64":   `double @llvm.ceil.f64(double)`,
	"@llvm.trunc.f64":  `double @llvm.trunc.f64(double)`,
	"@llvm.round.f64":  `double @llvm.round.f64(double)`,
	"@llvm.fma.f64":    `double @llvm.fma.f64(double, double, double)`,
	"@llvm.minnum.f64": `double @llvm.minnum.f64(double, double)`,
	"@llvm.maxnum.f64": `double @llvm.maxnum.f64(double, double)`,
	// Gateway brava.mem.copy / brava.mem.fill (R-16-INTR-15, finding #751).
	"@llvm.memmove.p0.p0.i64": `void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)`,
	"@llvm.memset.p0.i64":     `void @llvm.memset.p0.i64(ptr, i8, i64, i1)`,
}

// ensureExtern adds a `declare` for the given @name to the module if
// it has not already been declared or defined. This is the only path
// through which runtime externs enter the module — no eager bulk
// declaration.
func (l *lowerer) ensureExtern(name string) {
	if l.declaredExterns[name] {
		return
	}
	l.declaredExterns[name] = true
	// If this name was pre-registered as a function that will be
	// defined in this module (not an intrinsic), skip the declare.
	for _, fe := range l.knownFuncs {
		if fe.mangled == name && fe.intrinsicName == "" {
			return
		}
	}
	if sig, ok := runtimeExterns[name]; ok {
		l.addExtern(sig)
	}
}

// externParamTypes extracts the LLVM parameter types from a runtime
// extern signature like "@brava_rt_seq_append". Returns nil if the
// extern is unknown or has no parameters.
func externParamTypes(mangled string) []string {
	sig, ok := runtimeExterns[mangled]
	if !ok {
		return nil
	}
	open := strings.IndexByte(sig, '(')
	close := strings.IndexByte(sig, ')')
	if open < 0 || close <= open+1 {
		return nil
	}
	inner := sig[open+1 : close]
	parts := strings.Split(inner, ",")
	var types []string
	for _, p := range parts {
		p = strings.TrimSpace(p)
		if p != "" {
			types = append(types, p)
		}
	}
	return types
}

// emitRTCall emits a call to a runtime function and ensures the
// extern is declared. `sig` is the full call instruction minus the
// leading assignment (e.g. "void @brava_rt_panic(ptr null, i64 0)").
// For calls with a return value, use emitRTCallV.
func (l *lowerer) emitRTCall(format string, args ...any) {
	line := fmt.Sprintf(format, args...)
	mustNotCallAccessor(line)
	// Extract @name from the line to ensure the extern.
	if i := strings.Index(line, "@"); i >= 0 {
		end := strings.IndexAny(line[i:], "(")
		if end > 0 {
			l.ensureExtern(line[i : i+end])
		}
	}
	l.b.Emit("call %s", line)
}

// emitRaise emits a call the emitter makes as a raise: a runtime raise
// entry (C5) whose status is 1, after which the site continues to its
// panic edge (p6RaiseMark; p6Infer checks the callee's C5).
func (l *lowerer) emitRaise(format string, args ...any) {
	l.emitRaiseHead(fmt.Sprintf(format, args...))
	l.emitRTCall(format+" "+p6RaiseMark, args...)
}

// emitRTCallAssign emits `%reg = call <sig>` and ensures the extern.
func (l *lowerer) emitRTCallAssign(reg, format string, args ...any) {
	line := fmt.Sprintf(format, args...)
	mustNotCallAccessor(line)
	if i := strings.Index(line, "@"); i >= 0 {
		end := strings.IndexAny(line[i:], "(")
		if end > 0 {
			l.ensureExtern(line[i : i+end])
		}
	}
	l.b.Emit("%s = call %s", reg, line)
}

// The checker's R-16-CIF-10 test (a short-form `is external` in user code
// names a runtime function) reads the runtime symbol table above.
func init() {
	check.RuntimeProvides = func(sym string) bool {
		_, ok := runtimeExterns["@"+sym]
		return ok
	}
}

// runtimeForwarded reports whether fd is a short-form `is external`
// package function whose runtime function exists: the package defines it
// as a forwarder to `brava_rt_<name>` (decl.go, finding #707).
func runtimeForwarded(fd *parse.FunctionDecl) bool {
	if fd == nil || fd.Body != nil || !fd.IsExternal || externSymName(fd) != "" {
		return false
	}
	_, ok := runtimeExterns["@brava_rt_"+fd.Name.Name]
	return ok
}
