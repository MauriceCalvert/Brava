package main

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"bravac/check"
	"bravac/core"
	"bravac/diag"
	"bravac/lower"
	"bravac/parse"
)

// bindProviders implements the link-time half of `is separate` binding
// (brief 80, §12.14, R-14-MANIFEST-11). Binding is linking: for every
// consumer package the build compiled that declares `is separate` slots,
// the manifest must name a provider; the provider's object is compiled
// (its public functions mangle under the consumer name, so they define
// the symbols the slots declared) and joins the link set, where the
// linker resolves each slot. A reached separate slot with no bound
// provider is E_SEPARATE_UNBOUND. Runs on a --link build, and on a
// --check-only build through checkBoundProviders.
func bindProviders(ctx *compileContext) error {
	return bindProvidersMode(ctx, false)
}

// checkBoundProviders is the --check-only half of bindProviders: every
// provider the manifest binds to a consumer this build compiled is
// resolved and checked, so -check-only reports the same checker
// diagnostics as a full build (a provider's body is reached only through
// the binding, never through a `use`). An unbound consumer is skipped:
// whether its slots are reached is decided on the emitted IR, which a
// check-only build does not produce.
func checkBoundProviders(ctx *compileContext) error {
	return bindProvidersMode(ctx, true)
}

func bindProvidersMode(ctx *compileContext, checkOnly bool) error {
	bound := map[string]string{}
	if ctx.Manifest != nil {
		for _, pb := range ctx.Manifest.Providers {
			bound[pb.Consumer] = pb.Provider
		}
	}
	// Bind in rounds: compiling a provider compiles the packages it uses,
	// and those may be consumers too (a Display host that uses Net needs
	// NetSystem's provider), so each round snapshots the consumers not
	// yet bound (ctx.compiledFiles must not be iterated live) until a
	// round finds none.
	seen := map[string]bool{}
	for {
		var consumers []string
		for _, cf := range ctx.compiledFiles {
			if cf != nil && cf.pkg != nil && packageHasSeparateSlot(cf.pkg) && !seen[cf.pkg.Name] {
				seen[cf.pkg.Name] = true
				consumers = append(consumers, cf.pkg.Name)
			}
		}
		if len(consumers) == 0 {
			return nil
		}
		if err := bindConsumers(ctx, consumers, bound, checkOnly); err != nil {
			return err
		}
	}
}

// bindConsumers compiles the provider bound to each consumer, or checks
// that an unbound consumer's slots are not reached (R-12-IMPL-6).
func bindConsumers(ctx *compileContext, consumers []string, bound map[string]string, checkOnly bool) error {
	for _, consumer := range consumers {
		provider, ok := bound[consumer]
		if !ok && checkOnly {
			continue
		}
		if !ok {
			// Finding #335: R-12-IMPL-6 scopes the unbound error to an
			// `is separate` slot REACHED in the final build. A program
			// that uses only the consumer's pure, fully-bodied surface
			// (Clock's date arithmetic) reaches no slot from main and
			// links without a provider — lld-link strips the consumer's
			// unreached slot-calling bodies, verified empirically. A
			// slot counts as reached when its mangled symbol is
			// transitively callable from the program entry over the
			// emitted modules' call graph.
			if !separateSlotReached(ctx, consumer) {
				if err := stubUnreachedSlots(ctx, consumer); err != nil {
					return err
				}
				continue
			}
			return fmt.Errorf(
				"E_SEPARATE_UNBOUND: package %q has `is separate` slots reached by "+
					"this build but the build manifest binds no provider for it (§12.14); "+
					"add a ProviderBinding(consumer = %q, provider = ...) to the manifest",
				consumer, consumer)
		}
		if err := compileProvider(provider, consumer, ctx); err != nil {
			return err
		}
	}
	return nil
}

// separateSlotReached reports whether one of the consumer's
// `is separate` slot symbols is transitively reachable from the
// program entry (`@brava_main`) over the call graph of the emitted
// `.ll` modules. Slot symbols share the consumer's mangling prefix
// (`@brava_<Consumer>_<name>`, ir.Mangle); prefix-matching keeps
// overload suffixes covered. The text walk is define-granular: a
// `define @f` line opens f's node and every `@g(` reference inside
// the body adds an edge f→g. Part of finding #335 — a pure-only use
// of a separate-body package must not demand a provider.
func separateSlotReached(ctx *compileContext, consumer string) bool {
	var slotSyms []string
	for _, cf := range ctx.compiledFiles {
		if cf != nil && cf.pkg != nil && cf.pkg.Name == consumer {
			for _, e := range slotZones(cf.pkg) {
				if fd, ok := e.Decl.(*parse.FunctionDecl); ok && fd.IsSeparate {
					slotSyms = append(slotSyms, "brava_"+consumer+"_"+fd.Name.Name)
				}
			}
		}
	}
	if len(slotSyms) == 0 {
		return false
	}
	// Build the call graph from every compiled module's .ll text (the
	// .ll sits next to the .obj).
	edges := map[string][]string{}
	defined := map[string]bool{}
	for _, cf := range ctx.compiledFiles {
		if cf == nil || cf.bcPath == "" {
			continue
		}
		llPath := sealedModuleOf(cf.bcPath)
		data, err := os.ReadFile(llPath)
		if err != nil {
			continue
		}
		current := ""
		for _, line := range strings.Split(string(data), "\n") {
			t := strings.TrimSpace(line)
			if strings.HasPrefix(t, "define ") {
				current = symbolAfterAt(t)
				defined[current] = true
				continue
			}
			if t == "}" {
				current = ""
				continue
			}
			if current == "" || strings.HasPrefix(t, ";") {
				continue
			}
			for _, ref := range symbolRefs(t) {
				edges[current] = append(edges[current], ref)
			}
		}
	}
	// Walk from the entry symbol.
	visited := map[string]bool{}
	stack := []string{"brava_main"}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if visited[cur] {
			continue
		}
		visited[cur] = true
		// A slot symbol is declared, never defined, in the consumer's
		// module; the defined check keeps a bodied function whose name
		// extends a slot's (Clock's `date_day_number` after the `date`
		// slot) from counting as the slot (finding #512).
		for _, slot := range slotSyms {
			if (cur == slot || strings.HasPrefix(cur, slot+"_")) && !defined[cur] {
				return true
			}
		}
		stack = append(stack, edges[cur]...)
	}
	return false
}

// stubUnreachedSlots defines the consumer's unbound slot symbols for a
// build that reaches none of them (R-12-IMPL-6, finding #335). The
// consumer's module holds every function of the package, so the link
// resolves the slot calls of unreached functions too (Clock's `elapsed`
// calls `monotonic_count` whether or not the program measures time). Each
// stub ends the process through the runtime's slot_unbound (a fatal end,
// Runtime/fatal.brava): the reachability walk says no path calls it, and a
// body the whole-program optimiser could take for unreachable would turn a
// mistake of that walk into undefined behaviour (docs/spec/design/llvm_facts_design.md 6.5).
// The stubs are one sealed module beside the consumer's, with its target
// and datalayout, through the same pre-link pipeline as every unit.
func stubUnreachedSlots(ctx *compileContext, consumer string) error {
	var slots []string
	outDir := ""
	consumerLL := ""
	for _, cf := range ctx.compiledFiles {
		if cf == nil || cf.pkg == nil || cf.pkg.Name != consumer {
			continue
		}
		for _, e := range slotZones(cf.pkg) {
			if fd, ok := e.Decl.(*parse.FunctionDecl); ok && fd.IsSeparate {
				slots = append(slots, "brava_"+consumer+"_"+fd.Name.Name)
			}
		}
		if cf.bcPath != "" {
			outDir = filepath.Dir(cf.bcPath)
			consumerLL = sealedModuleOf(cf.bcPath)
		}
	}
	if len(slots) == 0 || outDir == "" {
		return nil
	}
	defined := map[string]bool{}
	declares := map[string]string{} // symbol -> declare line
	for _, cf := range ctx.compiledFiles {
		if cf == nil || cf.bcPath == "" {
			continue
		}
		data, err := os.ReadFile(sealedModuleOf(cf.bcPath))
		if err != nil {
			continue
		}
		for _, line := range strings.Split(string(data), "\n") {
			t := strings.TrimSpace(line)
			switch {
			case strings.HasPrefix(t, "define "):
				defined[symbolAfterAt(t)] = true
			case strings.HasPrefix(t, "declare "):
				sym := symbolAfterAt(t)
				for _, slot := range slots {
					if sym == slot || strings.HasPrefix(sym, slot+"_") {
						declares[sym] = t
					}
				}
			}
		}
	}
	var syms []string
	for sym := range declares {
		if !defined[sym] {
			syms = append(syms, sym)
		}
	}
	if len(syms) == 0 {
		return nil
	}
	sort.Strings(syms)
	var b strings.Builder
	// the consumer's target and datalayout: the link merges modules of one
	// layout only
	if data, err := os.ReadFile(consumerLL); err == nil {
		for _, line := range strings.Split(string(data), "\n") {
			t := strings.TrimSpace(line)
			if strings.HasPrefix(t, "target triple") || strings.HasPrefix(t, "target datalayout") {
				b.WriteString(t + "\n")
			}
		}
		b.WriteString("\n")
	} else if ctx.Manifest != nil && ctx.Manifest.TargetTriple != "" {
		fmt.Fprintf(&b, "target triple = %q\n\n", ctx.Manifest.TargetTriple)
	}
	fmt.Fprintf(&b, "declare void @%s() noreturn nounwind\n\n", slotUnboundSymbol)
	for _, sym := range syms {
		b.WriteString("define" + strings.TrimPrefix(declares[sym], "declare") + " {\n")
		fmt.Fprintf(&b, "  call void @%s()\n  unreachable\n}\n", slotUnboundSymbol)
	}
	llPath := filepath.Join(outDir, consumer+"_unbound_slots.ll")
	bcPath := filepath.Join(outDir, consumer+"_unbound_slots.bc")
	if err := os.WriteFile(llPath, []byte(lower.SealModule(b.String())), 0o644); err != nil {
		return err
	}
	f := ctx.flags
	if err := f.runner(f.optPath, f.preLinkPasses(), f.targetRecord().Mattr(), "-o", bcPath, llPath); err != nil {
		return fmt.Errorf("opt failed on %s: %w", llPath, err)
	}
	ctx.extraBCs = append(ctx.extraBCs, bcPath)
	return nil
}

// slotUnboundSymbol is the runtime's slot_unbound (Runtime/fatal.brava), a
// fatal end that raises nothing: the runtime defines it under its
// no-raise name.
const slotUnboundSymbol = "brava_rt_slot_unbound.nr"

// symbolAfterAt extracts the first `@symbol` name on an IR line
// (without the `@`), or "".
func symbolAfterAt(line string) string {
	i := strings.IndexByte(line, '@')
	if i < 0 {
		return ""
	}
	j := i + 1
	for j < len(line) && (isSymByte(line[j])) {
		j++
	}
	return line[i+1 : j]
}

// symbolRefs returns every `@symbol` name referenced on an IR body
// line (calls, function-pointer takes, global reads).
func symbolRefs(line string) []string {
	var out []string
	for i := 0; i < len(line); i++ {
		if line[i] != '@' {
			continue
		}
		j := i + 1
		for j < len(line) && isSymByte(line[j]) {
			j++
		}
		if j > i+1 {
			out = append(out, line[i+1:j])
		}
		i = j
	}
	return out
}

func isSymByte(b byte) bool {
	return b == '_' || b == '.' || b == '$' ||
		(b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9')
}

// slotZones returns the package entries that may hold `is separate`
// slots: the public zone and the internal zone. An internal slot is a
// provider primitive application code cannot call (Clock's
// `monotonic_count` and `wait_until`, §17.14); the provider still
// supplies it as a public function (R-12-IMPL-2).
func slotZones(pkg *parse.Package) []parse.PackageEntry {
	out := make([]parse.PackageEntry, 0, len(pkg.Public)+len(pkg.Internal))
	out = append(out, pkg.Public...)
	return append(out, pkg.Internal...)
}

// packageHasSeparateSlot reports whether pkg declares any public or
// internal `is separate` function.
func packageHasSeparateSlot(pkg *parse.Package) bool {
	for _, e := range slotZones(pkg) {
		if fd, ok := e.Decl.(*parse.FunctionDecl); ok && fd.IsSeparate {
			return true
		}
	}
	return false
}

// compileProvider locates the provider package by name on the build's
// search roots and compiles it as a stdlib object (isStdlib=true) so its
// definitions join the link set. The provider is reached here, not via a
// `use` clause, so E_SEPARATE_IMPORT does not apply.
func compileProvider(name, consumer string, ctx *compileContext) error {
	// R-12-DISK-9: the provider comes from the one root that supplies
	// its name, held there as the directory `Name/` (R-12-HIER-4).
	path := strings.Split(name, ".")
	rs := ctx.rootSet()
	if rs.err != nil {
		return rs.err
	}
	if root, _, _ := rs.supplier(path[0]); root != nil {
		dir := root.names[path[0]]
		for _, seg := range path[1:] {
			next, _ := exactChild(dir, seg)
			if next == "" {
				dir = ""
				break
			}
			dir = next
		}
		if dir != "" {
			provider, err := compilePackageDirAs(dir, ctx, true, name, underscoreFlatten(path))
			if err != nil {
				return fmt.Errorf("provider %q failed to compile: %v", name, err)
			}
			if ctx.flags.emitCore {
				registerCoreProvider(ctx, name, consumer, provider)
			}
			return nil
		}
	}
	return fmt.Errorf(
		"E_SEPARATE_UNBOUND: provider %q named in the manifest was not found on "+
			"any search root", name)
}

// checkProviderConformance verifies that a provider unit
// (`package X provides P`) supplies exactly the consumer P's
// `is separate` slot set (brief 80, §12.14, R-12-IMPL-2/3):
//
//   - every `is separate` function in P has a matching public function
//     in the provider — matched on name + parameter types + return
//     types. A surface clash — a slot the provider does not supply, a
//     signature difference, or an extra provider function — is
//     E_SEPARATE_MISMATCH (the provider surface must be exactly P's
//     separate set, no more and no less). E_SEPARATE_UNBOUND is reserved
//     for the link-time "no resolved body" case (bindProviders); a
//     compile-time surface clash is always MISMATCH (brief 80
//     correction 3, R-12-IMPL-2/3/6).
//
// Conformance is a property of the provider+consumer pair, checkable
// whenever both are loadable, independently of which build binds the
// provider. It is invoked at provider compile time: the consumer named
// in `implements` is loaded through the same package loader and its
// parsed form inspected. The check is additive — it runs only for a
// package whose header carries `implements`, so non-provider packages
// are untouched.
//
// This first cut handles package-form providers (`package X implements
// P`). Gateway-form providers (`gateway X provides P`) carry their
// bodies in a GatewayDecl and are conformance-checked alongside the
// bodied-gateway lowering work.
func checkProviderConformance(providerPkg *parse.Package, providerCR *check.CheckResult, ctx *compileContext) []diag.Diagnostic {
	implements := providerProvides(providerPkg)
	if providerPkg == nil || implements == nil {
		return nil
	}
	consumerName := implements[len(implements)-1].Name

	// Load the consumer so its parsed package is in the cache, then
	// retrieve it. The consumer is an ordinary (importable) package, so
	// LoadPackage is the right channel; a provider never implements
	// another provider, so this cannot recurse into a cycle.
	loader := &driverLoader{ctx: ctx}
	path := make([]string, len(implements))
	for i, seg := range implements {
		path[i] = seg.Name
	}
	if _, err := loader.LoadPackage(path); err != nil {
		// The consumer failed to load (missing, cyclic, or did not
		// compile). Surface as E_SEPARATE_MISMATCH: the provider's
		// surface cannot be reconciled against a consumer that is not a
		// loadable separate-slot package.
		return []diag.Diagnostic{{
			Span:     providerSpan(providerPkg),
			Severity: diag.Error,
			Code:     "E_SEPARATE_MISMATCH",
			Message: fmt.Sprintf(
				"provider provides %s, but that consumer package could not be loaded: %v",
				consumerName, err),
		}}
	}
	consumerPkg := findCompiledPackage(ctx, consumerName)
	if consumerPkg == nil {
		return []diag.Diagnostic{{
			Span:     providerSpan(providerPkg),
			Severity: diag.Error,
			Code:     "E_SEPARATE_MISMATCH",
			Message: fmt.Sprintf(
				"provider provides %s, but that consumer package could not be located",
				consumerName),
		}}
	}

	// Collect the consumer's public `is separate` slots, keyed by
	// name+param-types. Collect the provider's public functions the
	// same way.
	slots := separateSlots(consumerPkg)
	impls := providerImpls(providerPkg)
	var consumerCR *check.CheckResult
	if cf := findCompiledFile(ctx, consumerPkg); cf != nil {
		consumerCR = cf.cr
	}

	var diags []diag.Diagnostic
	matched := make(map[string]bool, len(impls))
	for key, slot := range slots {
		impl, ok := impls[key]
		if !ok {
			diags = append(diags, diag.Diagnostic{
				Span:     providerSpan(providerPkg),
				Severity: diag.Error,
				Code:     "E_SEPARATE_MISMATCH",
				Message: fmt.Sprintf(
					"provider %q does not supply the `is separate` slot %s of consumer %s "+
						"(its surface must be exactly the consumer's separate set)",
					providerPkg.Name, slotDisplay(slot), consumerName),
			})
			continue
		}
		matched[key] = true
		diags = append(diags, slotContractDiags(slot, impl, consumerCR, providerCR, consumerName)...)
		// R-12-IMPL-7: the provider may raise only a subset of the slot's
		// declared `panics` clause; the consumer relies on the clause alone.
		allowed := map[string]bool{}
		for _, n := range check.SlotPanicTypes(slot) {
			allowed[n] = true
		}
		for _, raised := range check.ProviderPanicNames(providerCR, impl) {
			leaf := raised
			if i := strings.LastIndex(leaf, "."); i >= 0 {
				leaf = leaf[i+1:]
			}
			if allowed[leaf] {
				continue
			}
			clause := "panics none"
			if len(allowed) > 0 {
				clause = "panics " + strings.Join(check.SlotPanicTypes(slot), " | ")
			}
			what := raised
			if raised == "String" {
				what = "a string-form panic"
			}
			diags = append(diags, diag.Diagnostic{
				Span:     impl.Span,
				Severity: diag.Error,
				Code:     "E_SEPARATE_MISMATCH",
				Message: fmt.Sprintf(
					"provider function %s may raise %s, outside its `is separate` slot's `%s` in %s; "+
						"a provider may raise only a subset of the slot's panics clause (R-12-IMPL-7)",
					funcDisplay(impl), what, clause, consumerName),
			})
		}
		if returnsKey(slot.Returns) != returnsKey(impl.Returns) {
			diags = append(diags, diag.Diagnostic{
				Span:     impl.Span,
				Severity: diag.Error,
				Code:     "E_SEPARATE_MISMATCH",
				Message: fmt.Sprintf(
					"provider function %s returns %s but the `is separate` slot in %s returns %s",
					funcDisplay(impl), returnsDisplay(impl.Returns),
					consumerName, returnsDisplay(slot.Returns)),
			})
		}
	}
	for key, impl := range impls {
		if matched[key] {
			continue
		}
		diags = append(diags, diag.Diagnostic{
			Span:     impl.Span,
			Severity: diag.Error,
			Code:     "E_SEPARATE_MISMATCH",
			Message: fmt.Sprintf(
				"provider function %s corresponds to no `is separate` slot in consumer %s; "+
					"a provider's public surface must be exactly the consumer's separate set",
				funcDisplay(impl), consumerName),
		})
	}
	return diags
}

// separateSlots returns the consumer's public and internal
// `is separate` functions keyed by name+param-types.
func separateSlots(pkg *parse.Package) map[string]*parse.FunctionDecl {
	out := map[string]*parse.FunctionDecl{}
	for _, e := range slotZones(pkg) {
		if fd, ok := e.Decl.(*parse.FunctionDecl); ok && fd.IsSeparate {
			out[signatureKey(fd)] = fd
		}
	}
	return out
}

// providerImpls returns the provider's public functions that supply a
// body or binding (the candidate slot fillers) keyed by name+param-
// types. A function that is itself `is separate` is not an
// implementation and is excluded. For a gateway-form provider
// (`gateway X provides P`, finding #210) the bodied functions live in
// the provider GatewayDecl's Decls rather than the package Public zone.
func providerImpls(pkg *parse.Package) map[string]*parse.FunctionDecl {
	out := map[string]*parse.FunctionDecl{}
	for _, e := range pkg.Public {
		if fd, ok := e.Decl.(*parse.FunctionDecl); ok && !fd.IsSeparate {
			out[signatureKey(fd)] = fd
		}
	}
	if gw := findProviderGateway(pkg); gw != nil {
		for _, m := range gw.Decls {
			if fd, ok := m.(*parse.FunctionDecl); ok && fd.Body != nil {
				out[signatureKey(fd)] = fd
			}
		}
	}
	return out
}

// registerCoreProvider receives the exact provider checked for a manifest
// binding. Core can execute pure package bodies and supported scalar
// gateway bodies. Other slots keep their oracle boundary.
func registerCoreProvider(ctx *compileContext, name, consumerName string, provider *compiledFile) {
	consumer := findCompiledPackage(ctx, consumerName)
	if consumer == nil || consumer.Name != consumerName || provider == nil {
		return
	}
	gw := findProviderGateway(provider.pkg)
	pkg := provider.pkg
	packageForm := gw == nil && pkg.Name == name && len(pkg.Provides) == 1 && pkg.Provides[0].Name == consumerName
	gatewayForm := gw != nil && len(gw.Name) == 1 && gw.Name[0].Name == name &&
		len(gw.Provides) == 1 && gw.Provides[0].Name == consumerName
	if !packageForm && !gatewayForm {
		return
	}
	if ctx.coreProviderSlots == nil {
		ctx.coreProviderSlots = make(map[*parse.FunctionDecl]core.ProviderBody)
	}
	impls := providerImpls(pkg)
	for key, slot := range separateSlots(consumer) {
		impl := impls[key]
		if impl == nil {
			continue
		}
		if packageForm && provider.cr.PurityOf[impl] && coreProviderSignature(provider.cr, impl, corePureProviderType) {
			ctx.coreProviderSlots[slot] = core.ProviderBody{Decl: impl, PurePackage: true}
		}
		if gatewayForm && coreProviderSignature(provider.cr, impl, coreProviderScalarType) {
			ctx.coreProviderSlots[slot] = core.ProviderBody{Decl: impl}
		}
	}
}

func corePureProviderType(ty *check.TypeInfo) bool {
	if coreProviderScalarType(ty) || check.IsText(ty) {
		return true
	}
	if ty == nil || (ty.Kind != check.TkSequence && ty.Kind != check.TkRef) {
		return false
	}
	elem := ty.Elem
	if elem == nil && len(ty.Params) == 1 {
		elem = ty.Params[0]
	}
	return coreProviderScalarType(elem)
}

func coreProviderSignature(cr *check.CheckResult, impl *parse.FunctionDecl, accepts func(*check.TypeInfo) bool) bool {
	if impl.Body == nil {
		return false
	}
	sym := cr.Symbols[impl]
	if sym == nil || sym.Type == nil || sym.Type.Kind != check.TkFunc ||
		len(sym.Type.Params) != len(impl.Params) || len(sym.Type.Returns) != 1 ||
		!accepts(sym.Type.Returns[0]) {
		return false
	}
	for i, ty := range sym.Type.Params {
		if impl.Params[i].Mutable || !accepts(ty) {
			return false
		}
	}
	return true
}
func coreProviderScalarType(ty *check.TypeInfo) bool {
	// Pointer and Size have no fixed width in the checker.
	if ty == nil || (ty.HardwareName != "" && ty.HwBits == 0) {
		return false
	}
	switch ty.Kind {
	case check.TkByte, check.TkIntegral, check.TkBoolean:
		return true
	case check.TkRange:
		return ty.Named && !ty.BoundsUnresolved()
	default:
		return false
	}
}

// findProviderGateway returns the package's provider gateway
// (`gateway X provides P`), or nil. A provider gateway is a top-level
// GatewayDecl carrying an `implements` clause (finding #210).
func findProviderGateway(pkg *parse.Package) *parse.GatewayDecl {
	if pkg == nil {
		return nil
	}
	for _, f := range pkg.Files {
		for _, d := range f.Decls {
			if gw, ok := d.(*parse.GatewayDecl); ok && len(gw.Provides) > 0 {
				return gw
			}
		}
	}
	return nil
}

// providerProvides returns the consumer the package provides for,
// whether it is a package-form provider (`package X provides P` →
// pkg.Provides) or a gateway-form provider (a provider GatewayDecl).
// nil when the package is not a provider (finding #210).
func providerProvides(pkg *parse.Package) []parse.Ident {
	if pkg == nil {
		return nil
	}
	if pkg.Provides != nil {
		return pkg.Provides
	}
	if gw := findProviderGateway(pkg); gw != nil {
		return gw.Provides
	}
	return nil
}

// signatureKey is the name+parameter-type fingerprint used to pair a
// provider function with a separate slot. Return types are compared
// separately so a return-type difference reports E_SEPARATE_MISMATCH
// rather than failing to pair (which would misreport as UNBOUND).
func signatureKey(fd *parse.FunctionDecl) string {
	parts := make([]string, len(fd.Params))
	for i, p := range fd.Params {
		parts[i] = renderSeparateType(p.Typ)
	}
	return fd.Name.Name + "(" + strings.Join(parts, ", ") + ")"
}

func returnsKey(rs []parse.TypeExpr) string {
	parts := make([]string, len(rs))
	for i, r := range rs {
		parts[i] = renderSeparateType(r)
	}
	return strings.Join(parts, ", ")
}

func returnsDisplay(rs []parse.TypeExpr) string {
	if len(rs) == 0 {
		return "(no value)"
	}
	return returnsKey(rs)
}

func slotDisplay(fd *parse.FunctionDecl) string { return signatureKey(fd) }
func funcDisplay(fd *parse.FunctionDecl) string { return signatureKey(fd) }

// renderSeparateType renders a TypeExpr to a canonical string for
// structural signature comparison across the provider and consumer
// (which compile in separate CheckResults, so resolved-type pointers
// are not comparable). Both units name the same types — they `use` the
// consumer for its public types — so the rendered leaf names line up.
func renderSeparateType(te parse.TypeExpr) string {
	switch x := te.(type) {
	case *parse.NamedType:
		if len(x.Name) == 0 {
			return "?"
		}
		return x.Name[len(x.Name)-1].Name
	case *parse.RefType:
		return "@" + renderSeparateType(x.Elem)
	case *parse.ParamType:
		args := make([]string, len(x.Args))
		for i, a := range x.Args {
			args[i] = renderSeparateType(a)
		}
		return renderSeparateType(x.Base) + "(" + strings.Join(args, ", ") + ")" + renderSeparateEffects(x.Impure, x.Panics)
	case *parse.FuncType:
		ps := make([]string, len(x.Params))
		for i, p := range x.Params {
			ps[i] = renderSeparateType(p)
		}
		s := "function(" + strings.Join(ps, ", ") + ")"
		if len(x.Returns) > 0 {
			s += " return " + returnsKey(x.Returns)
		}
		s += renderSeparateEffects(x.Impure, x.Panics)
		return s
	case nil:
		return "?"
	}
	return "?"
}

// providerSpan returns a representative span for a provider package for
// package-level (UNBOUND) diagnostics — the first public decl, else a
// zero span.
func providerSpan(pkg *parse.Package) diag.Span {
	if len(pkg.Public) > 0 {
		return parse.NodeSpan(pkg.Public[0].Decl)
	}
	return diag.Span{}
}

// findCompiledPackage returns the cached *parse.Package whose leaf name
// matches name (case-insensitive), or nil. Used to retrieve a
// consumer after LoadPackage has compiled it.
func findCompiledPackage(ctx *compileContext, name string) *parse.Package {
	for _, cf := range ctx.compiledFiles {
		if cf != nil && cf.pkg != nil && strings.EqualFold(cf.pkg.Name, name) {
			return cf.pkg
		}
	}
	return nil
}

// renderSeparateEffects renders the effects a function type or an
// Iterable/Iterator type states (R-11-FNTYPE-1, R-06-ITER-EFFECT-1) in the
// comparison key of an `is separate` slot and its implementation.
func renderSeparateEffects(impure bool, pc *parse.PanicsClause) string {
	s := ""
	if impure {
		s += " impure"
	}
	if pc != nil && pc.Present {
		switch {
		case pc.None:
			s += " panics none"
		case pc.Any:
			s += " panics any"
		default:
			ts := make([]string, len(pc.Types))
			for i, t := range pc.Types {
				ts[i] = renderSeparateType(t)
			}
			sort.Strings(ts)
			s += " panics " + strings.Join(ts, " | ")
		}
	}
	return s
}
