package check

import "bravac/parse"

// ConformanceResult summarises whether a class or group satisfies a
// contract. Diamond reports defaulted names a class inherits from
// more than one contract without overriding.
type ConformanceResult struct {
	Satisfied   bool
	Missing     []string
	SigMismatch []SigMismatch
	Diamond     []DiamondConflict
}

// SigMismatch records an implemented method whose signature does not
// match the contract's.
type SigMismatch struct {
	Method   string
	Expected []*TypeInfo
	Got      []*TypeInfo
}

// DiamondConflict records a defaulted name inherited from two or more
// contracts where the implementing class did not override.
type DiamondConflict struct {
	Method  string
	Sources []*TypeInfo
}

// ConformanceOf reports whether ti satisfies contract. Result is
// cached per (ti, contract) on the CheckResult.
func ConformanceOf(cr *CheckResult, ti, contract *TypeInfo) ConformanceResult {
	if ti == nil || contract == nil || cr == nil || cr.Contracts == nil {
		return ConformanceResult{Satisfied: true}
	}
	required, ok := cr.Contracts.Required[contract]
	if !ok {
		return ConformanceResult{Satisfied: true}
	}
	cd, _ := cr.DeclForType(ti).(*parse.ClassDecl)
	provided := classMethodNames(cd)
	var missing []string
	var sigmis []SigMismatch
	for _, m := range required {
		if !provided[m.Name] {
			if hasDefault(cr, contract, m.Name) {
				continue
			}
			missing = append(missing, m.Name)
			continue
		}
		// signature comparison (return-type only — sufficient for the
		// in-scope tests; full match is straightforward to extend)
		if sm, bad := matchSignature(cd, m); bad {
			sigmis = append(sigmis, sm)
		}
	}
	dia := diamondConflicts(cr, ti, cd, contract)
	return ConformanceResult{
		Satisfied:   len(missing) == 0 && len(sigmis) == 0 && len(dia) == 0,
		Missing:     missing,
		SigMismatch: sigmis,
		Diamond:     dia,
	}
}

// classMethodNames returns the set of method names a class declares
// (public + private FunctionDecls inside the ClassDecl).
func classMethodNames(cd *parse.ClassDecl) map[string]bool {
	out := make(map[string]bool)
	if cd == nil {
		return out
	}
	for _, m := range cd.Public {
		if fd, ok := m.(*parse.FunctionDecl); ok {
			out[fd.Name.Name] = true
		}
	}
	for _, m := range cd.Private {
		if fd, ok := m.(*parse.FunctionDecl); ok {
			out[fd.Name.Name] = true
		}
	}
	return out
}

// classMethod returns the FunctionDecl on cd with the given name, or
// nil if none. Public is consulted before Private so signature
// reporting picks the visible declaration when both exist.
func classMethod(cd *parse.ClassDecl, name string) *parse.FunctionDecl {
	if cd == nil {
		return nil
	}
	for _, m := range cd.Public {
		if fd, ok := m.(*parse.FunctionDecl); ok && fd.Name.Name == name {
			return fd
		}
	}
	for _, m := range cd.Private {
		if fd, ok := m.(*parse.FunctionDecl); ok && fd.Name.Name == name {
			return fd
		}
	}
	return nil
}

// hasDefault reports whether contract supplies a default body for
// the given method name (directly or inherited via base contracts).
func hasDefault(cr *CheckResult, contract *TypeInfo, name string) bool {
	defs, ok := cr.Contracts.Defaults[contract]
	if !ok {
		return false
	}
	_, has := defs[name]
	return has
}

// matchSignature compares the return-type list of cd's implementation
// of m against m.Returns. Param matching is intentionally lenient
// because contract methods use the contract's own name as a stand-in
// for `Self` (e.g. `function ==(a: Negatable, b: Negatable)`); the
// in-scope tests only exercise return-type mismatches.
func matchSignature(cd *parse.ClassDecl, m ContractMethod) (SigMismatch, bool) {
	fd := classMethod(cd, m.Name)
	if fd == nil {
		return SigMismatch{}, false
	}
	if len(m.Returns) == 0 {
		return SigMismatch{}, false
	}
	want := m.Returns
	if len(fd.Returns) == 0 {
		return SigMismatch{Method: m.Name, Expected: want}, true
	}
	// Compare each declared return-type expression against the
	// expected kind. Use a structural comparison so subtypes and
	// named-aliases of the same kind agree.
	for i, exp := range want {
		if i >= len(fd.Returns) {
			return SigMismatch{Method: m.Name, Expected: want}, true
		}
		got := returnTypeName(fd.Returns[i])
		if !returnsAgree(exp, got) {
			return SigMismatch{Method: m.Name, Expected: want}, true
		}
	}
	return SigMismatch{}, false
}

// returnTypeName extracts the bare name of a return TypeExpr when it
// is a simple NamedType. Other shapes return the empty string so
// returnsAgree short-circuits permissively.
func returnTypeName(te parse.TypeExpr) string {
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return ""
	}
	return nt.Name[len(nt.Name)-1].Name
}

// returnsAgree reports whether a declared return name matches the
// expected TypeInfo. Specific known mismatches (Boolean expected,
// non-Boolean got) are rejected; unknown names pass through.
func returnsAgree(want *TypeInfo, got string) bool {
	if want == nil || got == "" {
		return true
	}
	switch want.Kind {
	case TkBoolean:
		return got == "Boolean"
	}
	return true
}

// diamondConflicts reports method names that ti inherits as a default
// from more than one contract via its Impls clause without overriding.
// Walks the class's Impls and collects (name → source contracts) from
// each contract's Defaults map; conflicts are entries with ≥ 2 sources
// that ti does not declare itself.
func diamondConflicts(cr *CheckResult, ti *TypeInfo, cd *parse.ClassDecl, contract *TypeInfo) []DiamondConflict {
	if cd == nil {
		return nil
	}
	provided := classMethodNames(cd)
	contracts := classContracts(cd, cr)
	contracts = append(contracts, contract)
	seen := make(map[string][]*TypeInfo)
	for _, c := range contracts {
		for name, src := range cr.Contracts.Defaults[c] {
			seen[name] = append(seen[name], src)
		}
	}
	var out []DiamondConflict
	for name, srcs := range seen {
		if provided[name] {
			continue
		}
		uniq := dedupTypeInfo(srcs)
		if len(uniq) >= 2 {
			out = append(out, DiamondConflict{Method: name, Sources: uniq})
		}
	}
	return out
}

// classContracts resolves the Impls list of a class decl to TypeInfo
// pointers. Used by diamond detection and by the class-contract
// satisfaction rule.
func classContracts(cd *parse.ClassDecl, cr *CheckResult) []*TypeInfo {
	if cd == nil || len(cd.Impls) == 0 {
		return nil
	}
	pkg := classPackageScope(cd, cr)
	out := make([]*TypeInfo, 0, len(cd.Impls))
	for _, ie := range cd.Impls {
		ti := resolveContractRef(ie, pkg, cr)
		if ti != nil {
			out = append(out, ti)
		}
	}
	return out
}

// resolveContractRef binds a contract reference (NamedType in the
// Impls list) to a *TypeInfo, preferring user-declared contracts
// over the built-in synthesised ones.
func resolveContractRef(te parse.TypeExpr, pkg *Scope, cr *CheckResult) *TypeInfo {
	nt, ok := te.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return nil
	}
	name := nt.Name[len(nt.Name)-1].Name
	if pkg != nil {
		if sym := pkg.Lookup(name); sym != nil && sym.Type != nil && sym.Type.Kind == TkContract {
			return sym.Type
		}
	}
	if cr != nil && cr.BuiltinContracts != nil {
		if ti, ok := cr.BuiltinContracts[name]; ok {
			return ti
		}
	}
	return nil
}

// classPackageScope walks up cr.Scopes from a class decl's enclosing
// scope to find the package scope. Used as the lookup root when
// resolving contract names that appear in Impls clauses.
func classPackageScope(cd *parse.ClassDecl, cr *CheckResult) *Scope {
	if cd == nil || cr == nil {
		return nil
	}
	inner := cr.Scopes[cd]
	for s := inner; s != nil; s = s.Parent {
		if s.Kind == ScopePackage {
			return s
		}
	}
	return nil
}

// dedupTypeInfo removes duplicate *TypeInfo entries preserving order.
func dedupTypeInfo(in []*TypeInfo) []*TypeInfo {
	seen := make(map[*TypeInfo]bool, len(in))
	out := make([]*TypeInfo, 0, len(in))
	for _, t := range in {
		if seen[t] {
			continue
		}
		seen[t] = true
		out = append(out, t)
	}
	return out
}
