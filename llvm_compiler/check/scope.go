package check

import "bravac/parse"

// SymbolKind classifies a symbol entry. Exact meaning is spec-defined in
// llvm_compiler/05_name_resolution.md §2.1.
type SymbolKind uint8

const (
	SymVariable SymbolKind = iota
	SymConstant
	SymFunction
	SymType
	SymPackage
	SymGateway
	SymParameter
	SymField
	SymTypeParam
	SymContract
	SymBuiltin
	// SymUnit is a unit or a scale (§2.14): a type-category name in the
	// namespace of types (R-02-UNIT-1, R-02-SCALE-1), and not a type.
	// Decl is the *parse.UnitDecl or *parse.ScaleDecl.
	SymUnit
)

// Visibility is one of Public, Internal, Private. Only Public symbols
// cross package boundaries via .bravai files.
type Visibility uint8

const (
	Public Visibility = iota
	Internal
	Private
)

// Symbol is the name-resolution record for a declared name. The Type
// field is populated during Pass 4 (Resolve); during Pass 3 (Collect)
// it is nil.
type Symbol struct {
	Name       string
	Kind       SymbolKind
	Type       *TypeInfo
	// Sigs are the parameter lists of a built-in function the universe binds
	// without a declaration (universe_sigs.go), one per receiver kind: the
	// types its arguments enter.
	Sigs       []*TypeInfo
	Decl       parse.Node
	Scope      *Scope
	Visibility Visibility
	Mutable    bool
	// File is the source file in which Decl was declared. Populated
	// for top-level package members during the collect pass (brief-17
	// stage 3) so the resolver can fire E_VISIBILITY_PRIVATE_CROSS_FILE
	// when a reference crosses files within the same package. Local
	// symbols (parameters, locals, fields) leave File nil; nothing
	// downstream consults File for non-top-level symbols.
	File *parse.File
	// Members is the inner Scope of a SymPackage symbol — populated for
	// every package binding so that qualified access (`Pkg.member`)
	// resolves structurally rather than going through the Imports
	// flattening path. Same-file package declarations point at the
	// PackageDecl's inner scope; loaded packages point at the scope
	// the loader built; the compiler-built packages (Core, and Memory,
	// Hardware, Panic once imported) point at the scope BuildUniverse
	// constructs in buildPreludeUniverse. Nil for non-package symbols.
	Members *Scope
	// Imported marks the SymPackage binding a `use` clause makes in the
	// importing scope. A package's imports are its own: they are never
	// part of the names it publishes to its consumers (R-12-USE-1,
	// finding #733).
	Imported bool
	// Provided marks a package's export that is the universe binding of
	// its name (R-12-PROVIDED-1, BindCompilerProvided): it serves the
	// qualified `P.name`, and the bare name resolves to the universe
	// binding itself.
	Provided bool
	// Overloads accumulates additional function symbols sharing this
	// name. Non-function symbols always have a nil Overloads slice.
	Overloads []*Symbol
	// Home is the scope the symbol was declared in, set by the first
	// Define. Unlike Scope, which an importing package's copy of the
	// symbol rebinds to its own view of the package, Home stays the
	// declaring scope: a unit's definition and a named number's
	// initialiser are evaluated in it (unit_decl.go).
	Home *Scope
	// unit is a unit's or scale's evaluated meaning (unit_decl.go),
	// shared by every copy of the symbol: evaluated once per declaration.
	unit *unitSlot
	// unitInit is a named number's initialiser as written, before unit
	// erasure removed its unit operands (unit_erase.go); nil when it had
	// none. A named quantity's unit and value are read from it
	// (R-02-NAMEDNUM-6).
	unitInit parse.Expr
}

// ScopeKind distinguishes the lexical scope categories.
type ScopeKind uint8

const (
	ScopeUniverse ScopeKind = iota
	ScopePackage
	ScopeClass
	ScopeFunction
	ScopeBlock
)

// Scope is a lexical environment linking a map of symbols to its
// enclosing scope. The universe scope has a nil Parent. Package scopes
// link back to the universe.
type Scope struct {
	Kind    ScopeKind
	Parent  *Scope
	Owner   parse.Node // the declaration this scope belongs to (nil for universe)
	Symbols map[string][]*Symbol
	Imports []*Scope // scopes brought in via `use` clauses
	// Packages holds, on the universe scope only, the compiler-built
	// packages that are not implicit (Memory, Panic, Hardware). Their
	// SymPackage symbols are reachable only through a `use` clause
	// (R-12-PRELUDE-1/3/5); Lookup never consults this map.
	Packages map[string]*Symbol
}

// NewScope builds an empty scope of the given kind with the given
// parent.
func NewScope(kind ScopeKind, parent *Scope, owner parse.Node) *Scope {
	return &Scope{
		Kind:    kind,
		Parent:  parent,
		Owner:   owner,
		Symbols: make(map[string][]*Symbol),
	}
}

// Define adds sym to the scope. It returns the previously defined
// symbol (if any) whose name collides with the new one, so the caller
// can emit a duplicate-declaration diagnostic when appropriate.
//
// For function symbols, Define appends to the existing overload list
// instead of reporting a conflict: Brava allows name-overloaded
// functions that the type checker resolves at call sites.
func (s *Scope) Define(sym *Symbol) *Symbol {
	sym.Scope = s
	if sym.Home == nil {
		sym.Home = s
	}
	existing := s.Symbols[sym.Name]
	if len(existing) == 0 {
		s.Symbols[sym.Name] = []*Symbol{sym}
		return nil
	}
	if sym.Kind == SymFunction && existing[0].Kind == SymFunction {
		s.Symbols[sym.Name] = append(existing, sym)
		return nil
	}
	return existing[0]
}

// Lookup searches the scope chain for a symbol with the given name.
// The search starts in this scope, walks the Parent chain, and then
// consults each imported scope's public symbols. A nil return means
// the name is undefined or hidden (Internal/Private) on an imported
// scope; use LookupHiddenInImports to recover the hidden symbol when
// emitting a typed visibility diagnostic (BRIEF 11.B.1).
func (s *Scope) Lookup(name string) *Symbol {
	for cur := s; cur != nil; cur = cur.Parent {
		if syms, ok := cur.Symbols[name]; ok && len(syms) > 0 {
			return syms[0]
		}
		for _, imp := range cur.Imports {
			if syms, ok := imp.Symbols[name]; ok && len(syms) > 0 {
				for _, sym := range syms {
					if sym != nil && sym.Visibility == Public {
						return sym
					}
				}
			}
		}
	}
	return nil
}

// LookupHiddenInImports returns the first Internal or Private symbol
// named `name` reachable through this scope's imports (any depth in
// the parent chain). Used by the resolver to convert "unresolved
// name" failures into typed E_VISIBILITY_INTERNAL / E_VISIBILITY_PRIVATE
// diagnostics. Returns nil if no hidden symbol matches.
func (s *Scope) LookupHiddenInImports(name string) *Symbol {
	for cur := s; cur != nil; cur = cur.Parent {
		for _, imp := range cur.Imports {
			if syms, ok := imp.Symbols[name]; ok {
				for _, sym := range syms {
					if sym != nil && sym.Visibility != Public {
						return sym
					}
				}
			}
		}
	}
	return nil
}

// LookupAll returns every symbol visible under `name` in this scope
// chain (useful for function overload resolution). The list is in
// lookup order: innermost-first. Imported scopes contribute only
// Public symbols, matching Lookup's filter.
func (s *Scope) LookupAll(name string) []*Symbol {
	var out []*Symbol
	for cur := s; cur != nil; cur = cur.Parent {
		if syms, ok := cur.Symbols[name]; ok {
			out = append(out, syms...)
		}
		for _, imp := range cur.Imports {
			if syms, ok := imp.Symbols[name]; ok {
				for _, sym := range syms {
					if sym != nil && sym.Visibility == Public {
						out = append(out, sym)
					}
				}
			}
		}
	}
	return out
}
