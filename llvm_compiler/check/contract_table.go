package check

import "bravac/parse"

// ContractMethod is one required signature in a contract: a function
// name, the parameter types, and the return types. The Decl pointer
// (if non-nil) carries the default body — a contract function with a
// nil Decl is a bare signature requiring an implementation.
type ContractMethod struct {
	Name    string
	Params  []*TypeInfo
	Returns []*TypeInfo
	Decl    *parse.FunctionDecl // non-nil when the contract supplies a default
}

// ContractTable indexes per-contract satisfaction facts. Required is
// the flattened list of methods (including inherited from Bases);
// Defaults captures which contract a defaulted name came from so
// diamond detection can report both sources; Bases lists the
// composed-from contracts in source order.
type ContractTable struct {
	Required map[*TypeInfo][]ContractMethod
	Defaults map[*TypeInfo]map[string]*TypeInfo
	Bases    map[*TypeInfo][]*TypeInfo
}

// NewContractTable returns an empty table with maps allocated.
func NewContractTable() *ContractTable {
	return &ContractTable{
		Required: make(map[*TypeInfo][]ContractMethod),
		Defaults: make(map[*TypeInfo]map[string]*TypeInfo),
		Bases:    make(map[*TypeInfo][]*TypeInfo),
	}
}

// BuildContractTable walks the file and populates cr.Contracts with
// one entry per ContractDecl plus the four built-in contracts that
// the corpus references but no source file declares (Equatable,
// Comparable, Iterable, Hashable).
func BuildContractTable(f *parse.File, pkg *Scope, cr *CheckResult) {
	if cr.Contracts == nil {
		cr.Contracts = NewContractTable()
	}
	installBuiltinContracts(pkg, cr)
	for _, d := range f.Decls {
		collectContract(d, pkg, cr)
	}
}

// collectContract recurses into containers and registers each
// ContractDecl with its required methods.
func collectContract(n parse.Node, pkg *Scope, cr *CheckResult) {
	switch d := n.(type) {
	case *parse.ContractDecl:
		registerContract(d, pkg, cr)
	case *parse.PackageDecl:
		for _, m := range d.Decls {
			collectContract(m, pkg, cr)
		}
	}
}

// registerContract resolves d's contract symbol and records its own
// functions plus the methods folded in from each base contract.
func registerContract(d *parse.ContractDecl, pkg *Scope, cr *CheckResult) {
	sym := cr.Symbols[d]
	if sym == nil || sym.Type == nil {
		return
	}
	ti := sym.Type
	own := contractOwnMethods(d, cr)
	defaults := make(map[string]*TypeInfo)
	for _, m := range own {
		if m.Decl != nil && m.Decl.Body != nil {
			defaults[m.Name] = ti
		}
	}
	bases := contractBases(d, pkg)
	required := append([]ContractMethod{}, own...)
	for _, b := range bases {
		for _, bm := range cr.Contracts.Required[b] {
			required = append(required, bm)
		}
		for name, src := range cr.Contracts.Defaults[b] {
			if _, exists := defaults[name]; !exists {
				defaults[name] = src
			}
		}
	}
	cr.Contracts.Required[ti] = required
	cr.Contracts.Defaults[ti] = defaults
	cr.Contracts.Bases[ti] = bases
}

// contractOwnMethods extracts the ContractMethod records declared
// directly inside the contract body.
func contractOwnMethods(d *parse.ContractDecl, cr *CheckResult) []ContractMethod {
	out := make([]ContractMethod, 0, len(d.Funcs))
	for _, fn := range d.Funcs {
		m := ContractMethod{Name: fn.Name.Name, Decl: fn}
		fnSym := cr.Symbols[fn]
		if fnSym != nil && fnSym.Type != nil {
			m.Params = fnSym.Type.Params
			m.Returns = fnSym.Type.Returns
		}
		out = append(out, m)
	}
	return out
}

// contractBases resolves each base TypeExpr to a *TypeInfo via the
// package scope. Unresolved bases are skipped silently — the contract
// declaration site will flag the problem with a different diagnostic.
func contractBases(d *parse.ContractDecl, pkg *Scope) []*TypeInfo {
	if len(d.Bases) == 0 || pkg == nil {
		return nil
	}
	out := make([]*TypeInfo, 0, len(d.Bases))
	for _, be := range d.Bases {
		nt, ok := be.(*parse.NamedType)
		if !ok || len(nt.Name) == 0 {
			continue
		}
		sym := pkg.Lookup(nt.Name[len(nt.Name)-1].Name)
		if sym == nil || sym.Type == nil {
			continue
		}
		out = append(out, sym.Type)
	}
	return out
}

// installBuiltinContracts registers each built-in contract's
// required-method list against the TypeInfo the universe scope
// already owns. Reusing the universe pointer keeps `pkg.Lookup` and
// `cr.Contracts.Required` keyed by the same value, so the
// conformance engine resolves built-in references without a name
// fallback.
func installBuiltinContracts(pkg *Scope, cr *CheckResult) {
	if cr.BuiltinContracts == nil {
		cr.BuiltinContracts = make(map[string]*TypeInfo)
	}
	for name, methods := range builtinContractMethods() {
		ti := universeContractType(pkg, name)
		if ti == nil {
			ti = &TypeInfo{Kind: TkContract}
		}
		cr.Contracts.Required[ti] = methods
		cr.Contracts.Defaults[ti] = make(map[string]*TypeInfo)
		cr.BuiltinContracts[name] = ti
	}
}

// universeContractType walks pkg's parent chain to find the universe
// scope's TypeInfo for a built-in contract name.
func universeContractType(pkg *Scope, name string) *TypeInfo {
	for s := pkg; s != nil; s = s.Parent {
		if syms, ok := s.Symbols[name]; ok && len(syms) > 0 && syms[0].Type != nil {
			return syms[0].Type
		}
	}
	return nil
}

// builtinContractMethods returns the synthesised method lists for the
// built-in contracts. Only methods the user must provide on a class
// body are listed: a class's `==` and `<` are the ones the parser
// derives from its equality_key / order_key (§6.4.2), so a class
// lacking the key projection lacks them; `<>`, `>`, `<=` and `>=`
// derive from those two. A
// Formattable class provides `to_string(value) return String` (§17.5,
// R-07-CONTRACT-1, R-03-FSTR-2); a group derives it (R-04-CONTRACT-8).
func builtinContractMethods() map[string][]ContractMethod {
	return map[string][]ContractMethod{
		"Equatable": {
			{Name: "==", Params: nil, Returns: []*TypeInfo{typeBoolean}},
		},
		"Comparable": {
			{Name: "<", Params: nil, Returns: []*TypeInfo{typeBoolean}},
		},
		"Iterable":   nil,
		"Hashable":   {{Name: "hash_fields", Params: nil, Returns: nil}},
		"Releasable": nil,
		"Formattable": {
			{Name: "to_string", Params: nil, Returns: []*TypeInfo{typeString}},
		},
	}
}
