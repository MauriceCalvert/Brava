package check

import "bravac/parse"

// CheckResult is the accumulating output of passes 3–5: name resolution,
// type checking, purity tracking, and panic inference. Each pass reads
// the result of prior passes through this struct and writes its own
// contribution. The AST itself is never mutated.
//
// Pointer keys are used throughout so each field is essentially a
// side-table keyed by node identity.
// NarrowRegion is one narrowing a `x?` guard makes: the variable, the T it
// is narrowed to, and the source range where that holds. When ToBlockEnd is
// set the range runs from Start to the end of the block that holds Start.
type NarrowRegion struct {
	Sym        *Symbol
	Type       *TypeInfo
	Start, End int
	ToBlockEnd bool
}

type CheckResult struct {
	// TargetTriple selects the host-interface policy for a concrete build.
	TargetTriple string

	// Pass 3+4: scopes and symbols.
	Scopes  map[parse.Node]*Scope
	Refs    map[*parse.IdentExpr]*Symbol
	Symbols map[parse.Node]*Symbol
	// TypeRefs: the declaration each type name in a type expression
	// resolved to (`m: Match`, `@Match`, `Parser(Match)`), written by
	// resolveTypeExpr. Read by the language server (hover, definition,
	// references); the lowerer ignores it. Type positions that resolve
	// without a lookup (`Position(xs)`, the spec builtins, bounded
	// types) stay unrecorded.
	TypeRefs map[*parse.NamedType]*Symbol

	// UnitFactors: for each expression that unit erasure left in place of
	// one with unit operands (`2.0 * Metre` → `2.0`, `q / Metre` → `q`),
	// the unit the operands multiplied it by and the span of the written
	// expression (unit_erase.go, R-02-UNIT-5). The checker reads the unit
	// (unit_expr.go); the lowerer and the prover see only the erased
	// program. nil when the unit has no unit operand.
	UnitFactors map[parse.Expr]*UnitFactor
	// ExprUnits: the unit of each numeric expression the unit checks
	// judged (unit_expr.go); nil for the unit one is never stored, an
	// absent entry is the unit one or not known. Read by later items
	// (formatting, R-17-FORMAT-6).
	ExprUnits map[parse.Expr]*Unit
	// ModularOps: each operation of the erased program that wraps or
	// measures a circle (`n * S`, `p + d`, `ahead`, `nearest`, `within`,
	// `p to S` between circles), keyed by the node standing for it; the
	// prover and the lowerer read it (unit_modular.go, #2635). The
	// lowerer refuses a unit that has an entry until items 3 and 4 land.
	ModularOps map[parse.Node]*ModularOp
	// UnitConversions: each conversion `x to U` of the erased program,
	// keyed by the node unit erasure wrote for it (unit_convert.go,
	// R-02-UNIT-9, R-02-UNIT-10); consumers read ExactConversionOf.
	UnitConversions map[parse.Expr]*UnitConversion

	// staticConsts memoises StaticConst (static_const.go).
	staticConsts *staticConstMemo

	// cteFolded holds, for each package constant the compile-time
	// evaluator folded, its exact value (foldConstInits, R-12-CONST-6);
	// StaticConst converts it to static data (finding #1090). cteFolding
	// marks the constants being folded, against a cycle.
	cteFolded  map[*parse.ConstDecl]cteValue
	// cteFailed holds, for each package constant the evaluator could not
	// evaluate, the failure (E_CTE_UNSUPPORTED, R-12-CONST-11).
	cteFailed map[*parse.ConstDecl]*cteError
	cteFolding map[*parse.ConstDecl]bool

	// ReassignedLocals records, keyed by the variable's declaration node
	// (the *parse.TypedVarDecl / *parse.MutableVarDecl that the symbol's
	// Decl points at), whether that local is the target of any assignment
	// after its declaration. Populated by ruleImmutableTarget during the
	// rule walk. The lowerer consults it so a reassigned *initialised*
	// TypedVarDecl gets a stack slot instead of an SSA binding — without a
	// slot the store is silently dropped (R-00-IMMUT-2 / finding #241).
	ReassignedLocals map[parse.Node]bool
	// ParserBuilds marks each compile-time-evaluable Parser expression
	// bound to a BuiltParser parameter (R-17-PARSE-24, finding #490): the
	// checker has checked it, the lowerer converts it with Parse's
	// prebuilt.
	ParserBuilds map[parse.Expr]bool
	// ParserBuildTypes is, for each ParserBuilds expression, the
	// BuiltParser(T) instance it is converted to: the type of its slot
	// over the parser's own type argument (the ownership IR types the
	// conversion's result by it).
	ParserBuildTypes map[parse.Expr]*TypeInfo
	// BoundedChecks records each counterpart operation on a bounded
	// collection (append on a BoundedList, `&` on a BoundedString, …):
	// its bounded result type, whose capacity the lowerer checks the
	// result against (R-17-BOUNDED-3, finding #530).
	BoundedChecks map[parse.Expr]*TypeInfo
	// SelectNarrow records each `select` step in method form whose
	// projection is the Integral courier and whose stream binds to a
	// collection of an integer type: that element type, which the lowerer
	// range-checks each projected value against (RangeOverflow,
	// R-02-SUBTYPE_ASSIGN-4, finding #1217).
	SelectNarrow map[*parse.CallExpr]*TypeInfo
	// RangeElemChecks records each range expression bound to a List or
	// Set whose element type its bounds must be checked against: the
	// lowerer checks them where it materialises the range (RangeOverflow,
	// R-02-ARITH-4, finding #1217's survey).
	RangeElemChecks map[parse.Expr]*TypeInfo
	// CollectBinds records each value bound at a storing binding — a
	// declaration, an assignment, a return, a collection literal's
	// element, a group or class field — to a List, a Set or an
	// Iterable(T) slot that collects it rather than holds it: a range
	// value, an object of a class implementing Iterable, a Map or a String
	// at an Iterable(T). The lowerer materialises the List of its elements
	// there (R-09-IDX-8, R-09-RANGE-2, finding #1232).
	CollectBinds map[parse.Expr]*TypeInfo
	// PromoteChecks records each value of a non-optional type bound to a
	// slot that wraps it — an `@T` slot (R-08-PROMOTE-1) or a union of
	// existing types (R-05-INJECT-1) — mapped to the bounded type T (or
	// the member) it is bound to. The lowerer range-checks the value
	// against T before wrapping it (R-02-ARITH-4, finding #771).
	PromoteChecks map[parse.Expr]*TypeInfo
	// RangeBindChecks records each range value bound to a `Range(T)` slot
	// whose element type is wider than T (an Integral range `1..n`, a
	// `Range(Position(xs))`), mapped to the slot's `Range(T)`: the lowerer
	// checks a non-empty range's bounds against T where it is bound
	// (R-02-ARITH-4, finding #1075).
	RangeBindChecks map[parse.Expr]*TypeInfo
	// ApproxResults records each call of a Math function typed by its
	// argument's declared digits type T (R-17-MATH-1, finding #597) whose
	// T has declared bounds: the lowerer checks the result against T's
	// range and for NaN, as for an arithmetic result of T.
	ApproxResults map[*parse.CallExpr]*TypeInfo
	// PositionList records, for a call of a universe position operation
	// next(p) / previous(p) (R-02-POS-4), an identifier naming the list
	// p is a position of (resolved in Refs, typed in TypeOf): the
	// lowerer reads that list's count for the NONE at either end.
	PositionList map[*parse.CallExpr]*parse.IdentExpr
	// IteratorNext records each `next(mutable it)` call that advances an
	// `Iterator(T)` value with no user `next` (ListIterator, SetIterator,
	// an Iterable's iterator; §6.4.1, R-06-ITER-1): the element type T.
	// The lowerer advances the compiler-provided iterator in place.
	IteratorNext map[*parse.CallExpr]*TypeInfo
	// LiteralColls records, for a List, Set or Map literal whose own type
	// names no element type (`List()`, `Map()` typed by its slot), or that
	// is bound to a slot of optional elements (`List(0, NONE)` as a
	// `List(@Small)`, finding #1005), the
	// collection type of the slot it is bound to: a declaration, an
	// assignment, a return, an argument or a field. The lowerer gives the
	// new collection that type's descriptor (phase P3, D-RC-2); typing is
	// unchanged.
	LiteralColls map[parse.Expr]*TypeInfo

	// Pass 5a: the type of every typed node (expressions, declarations).
	TypeOf map[parse.Node]*TypeInfo

	// ExprTypes: the last type the checker computed for each expression it
	// typed, recorded also where TypeOf stays empty (an operand typed
	// inside a conversion or a contract clause). Read by the ownership IR
	// (llvm_compiler/oir) only; the lowerer keeps reading TypeOf, so the
	// emitted code does not depend on it (docs/implement/rc_migration_plan.md P4).
	ExprTypes map[parse.Expr]*TypeInfo

	// IteratorContract is the universe's Iterator contract this unit was
	// resolved against: its instances (ListIterator(T), SetIterator(T),
	// CollectionIterator(K, V), Iterator(T)) are the compiler-provided
	// iterator cells (lower/iterator.go).
	IteratorContract *TypeInfo

	// InstTypes: a generic call or field read the checker types by its
	// declaration's type parameter (or leaves untyped), with those
	// parameters bound by the receiver's and arguments' types
	// (`items.min_by(it)` of a List(Score) is a Score, `Bits.bit_or(a, b)`
	// of two Masks a Mask, `p.first` of a Pair(Small) a Small). Read by the
	// ownership IR (oir) only; TypeOf is unchanged (oir_types.go).
	InstTypes map[parse.Expr]*TypeInfo

	// ForeignMethods: a method-form call `v.f(args)` whose callee is a
	// function of a used package taking v first (`p.capture("a")` of a
	// Parse Parser), which resolveMethodCall leaves to the lowerer's
	// dispatch by name: the function, for the ownership IR (oir) only.
	ForeignMethods map[*parse.CallExpr]*Symbol

	// PreludeCalls: a call whose name resolved to a package's member that
	// its first argument does not fit, so the callee is the prelude's own
	// form (`append(tokens, t)` of a List beside StringOps'
	// `append(b: StringBuilder, s: String)`). Read by the ownership IR's
	// emitter, which routes the call as the prelude operation.
	PreludeCalls map[*parse.CallExpr]bool

	// UnionInjections: for a value bound to a slot typed by a union of
	// existing types (R-05-INJECT-1, R-05-COMPOSE-3), the unique path
	// through which it enters, outermost union first. The lowerer tags
	// the value once per step.
	UnionInjections map[parse.Expr][]InjectStep

	// DeltaFold: a static named-number expression bound to a `delta`
	// type (finding #418, R-02-NAMEDNUM-4), proven exact by the checker,
	// mapped to its i128 scaled value in decimal text. The lowerer emits
	// the constant directly; the expression's own lowering would produce
	// a double, which cannot be coerced to the i128 representation.
	DeltaFold map[parse.Expr]string
	// DeltaFoldType: the delta type each DeltaFold expression is bound to
	// (the expression itself is typed by the named number's kind)
	DeltaFoldType map[parse.Expr]*TypeInfo

	// SingleLits: a literal or literal arithmetic whose context gives it
	// binary32 precision (R-02-FLOAT-1, finding #606).
	SingleLits map[parse.Expr]bool

	// SingleFolds: the result of literal-only arithmetic rounded once to
	// binary32 (R-02-NAMEDNUM-5).
	SingleFolds map[parse.Expr]float64

	// RoundFolds: `round(S, to = T, mode = m)` of a digits type T and a
	// static S, rounded once from S's exact value (finding #2925): the
	// float the call is, in the type's format.
	RoundFolds map[*parse.CallExpr]float64

	// WideBinds: an integer value bound to a slot whose storage differs
	// from its own across the 128-bit boundary (finding #514) — a value
	// stored in 64 bits bound to a wide range, or a wide value bound to a
	// narrower integer — mapped to the slot's type. The lowerer brings the
	// value to the slot's storage (widening it by its own reading, or
	// range-checking and narrowing it) where it is lowered.
	WideBinds map[parse.Expr]*TypeInfo

	// CodePointText: a List of a CodePoint subset bound to a String slot
	// (R-02-SUBSET-3: a List(Digit) is a String, finding #568). The two
	// representations differ — a List holds one code point per element,
	// a String its UTF-8 bytes — so the lowerer converts the value where
	// it is lowered.
	CodePointText map[parse.Expr]bool

	// SubsetWidens: a List of a glyph subset of CodePoint bound to a List
	// of a wider subset whose slots differ in width (R-02-SUBSET-3; an
	// Ascii's one-byte slots, a wider subset's two) — mapped to the slot's
	// List type. The value is converted where it is lowered, as a
	// CodePointText one is: a binding never shares a narrow List under a
	// type whose values need more bits (R-17-LIST-15). A String slot is
	// CodePointText's.
	SubsetWidens map[parse.Expr]*TypeInfo

	// TextCodePoints: a String bound to a List-of-CodePoint slot, the
	// converse of CodePointText (§17.3: a String is the List of its code
	// points; finding #1175): the lowerer builds the List of its code
	// points where the value is lowered.
	TextCodePoints map[parse.Expr]bool
	// MapEntries: a Map read as the sequence of its entries — a Query
	// source (querySourceView) or an `Iterable(T)` argument — with the
	// KeyValue(K, V) type of an entry (R-17-MAP-9, finding #1026): the
	// lowering materialises the List of its entries there.
	MapEntries map[parse.Expr]*TypeInfo

	// RefFile records, for a name that resolved to a function whose
	// overload family holds a private function of some file, the file
	// the reference is written in: overload resolution leaves out the
	// private functions of the other files (R-12-MULTIFILE-11, #2595).
	RefFile map[*parse.IdentExpr]*parse.File

	// Resolved overload: for every CallExpr whose callee is a function
	// name with multiple overloads, stores the symbol the type checker
	// picked. The lowering pass consults this map so it can mangle to
	// the exact overload.
	Overload map[*parse.CallExpr]*Symbol

	// MethodOverload: for a method-style call `v.f(args)` of a user
	// function whose first parameter is the receiver `v`, the overload
	// the checker picked (finding #499). Kept apart from Overload, whose
	// targets the lowerer calls with call.Args alone; here the receiver
	// is parameter 1. call.Args is already in parameter order 2.. (#498).
	MethodOverload map[*parse.CallExpr]*Symbol

	// CoreMethodOverload: for a method-style call `v.f(args)` of a
	// declared Core function, the overload the checker picked by arity
	// and argument types, the receiver being parameter 1 (finding
	// #1160). Kept apart from MethodOverload, whose targets the lowerer
	// calls as user functions; the lowerer consults it where it rewrites
	// the method form to the free form.
	CoreMethodOverload map[*parse.CallExpr]*Symbol

	// References: for each function and package constant the unit declares,
	// the functions and constants it references (R-12-MULTIFILE-13;
	// computeReferences). A nested function's belong to its enclosing
	// function.
	References map[parse.Node][]Ref

	// Pass 5b: purity — true if the function is known pure.
	PurityOf map[*parse.FunctionDecl]bool

	// Pass 5c: panic inference — the set of panic variants each function
	// can raise. A nil entry means "not analysed yet"; an empty slice
	// means "provably pure with respect to panics".
	PanicOf map[*parse.FunctionDecl][]*TypeInfo

	// Pass 5d: allocation inference — true when the function (or
	// anything it transitively calls, used packages included) performs an
	// operation that may allocate (R-14-NOALLOC-3; computeAlloc, alloc.go).
	// Consumed by the PanicSink floor-sink invariant check
	// (R-15-FLOOR-3, finding #63 M6).
	AllocOf map[*parse.FunctionDecl]bool
	// Effects holds the allocation / indirect-call / cycle summaries of
	// this package's functions and, when the driver shares one table
	// across an invocation, of every used package's (R-12-MULTIFILE-9,
	// R-14-NOALLOC-3; alloc.go).
	Effects *EffectTable

	// ProofPure: for a function read from an interface file
	// (parse.FunctionDecl.Interface), whether its interface records it in
	// the proof layer's pure set (`proof_pure`, R-12-MULTIFILE-9): the
	// proof reads this in place of the body it does not have. Nil outside
	// a package reconstructed from its interface.
	ProofPure map[*parse.FunctionDecl]bool

	// Generic type-instantiation cache: base type → argument key → instance.
	// The key is a canonical string form of the argument list.
	Instances map[*TypeInfo]map[string]*TypeInfo

	// Contract conformance facts (Pass 4.5). Populated by
	// BuildContractTable between resolve and check.
	Contracts *ContractTable

	// BuiltinContracts maps built-in contract names (Equatable,
	// Comparable, ...) to the synthesised TypeInfo registered in
	// the contract table.
	BuiltinContracts map[string]*TypeInfo

	// StandardLibrary permits trusted Brava runtime bindings in shipped units.
	StandardLibrary bool

	// RuntimeUnit marks a compiler-private unit: the language runtime the
	// driver builds with --runtime-unit (rt.bat, rt_debug.bat), and the
	// typed-collection package the lowerer instantiates, loaded from the
	// shipped standard library root. The checker's runtime carve-outs
	// (inRuntimeUnit: bare Count slots, the raw-memory and
	// runtime-only intrinsics of R-16-INTR-15/16, ...) follow this flag, set
	// by the driver before the check, never the package's name (finding #904):
	// a program package named `Runtime` is an ordinary package.
	RuntimeUnit bool

	// MutableLoanRulesChecked records that this unit passed the mutable loan
	// rules used to justify aliasing promises in the lowerer.
	MutableLoanRulesChecked bool

	// ListOps is the scope of List's operations (Collections' `class
	// List(T)`, §17.1.1) every unit has, String's operations wherever
	// String is (R-03-STRING-1): one Core overload family with a same-named
	// function of the unit or of an import (Parse's split beside List's).
	// nil for Collections itself and the runtime units.
	ListOps *Scope

	// CTEStepLimit is the compile-time-evaluation step budget used when
	// folding package-constant initialisers (§12.9.1 R-12-CONST-5/-7).
	// Zero means "use defaultCTEStepLimit" (the 10M spec recommendation);
	// the bravac `--cte-step-limit` flag (R-12-CONST-7 clause b) sets a
	// non-zero override so a fixture can trip / clear the limit cheaply
	// without driving 10M operations. Finding #193.
	CTEStepLimit int64
	// PlatformFact gives the value of a `Platform` member for the build
	// target, which the compile-time evaluator reads for a constant
	// computed from one (finding #1474); nil when the target is not known.
	PlatformFact func(member string) (PlatformValue, bool)
	// CTEAllocationLimit is the allocation-unit budget for one constant's
	// compile-time evaluation (R-12-CONST-10): one unit per collection
	// element, string code point and group value created. Zero means the
	// default 2^26; the manifest's cte_allocation_limit sets it.
	CTEAllocationLimit int64
	// SteadyStateFunction names the steady-state function of the
	// certified no-allocation profile (manifest memory_discipline =
	// Static(...), §14.5); empty when the profile is not selected.
	SteadyStateFunction string
	// LibraryAxiomsRefused: the manifest's library_axioms is
	// LibraryAxioms.Refused (§14.6, R-14-NOAXIOM-1): no function of the
	// program may rest on a library axiom (R-14-NOAXIOM-2).
	LibraryAxiomsRefused bool

	// ReleasableMoves marks each reference that moves a `with` binding
	// (R-15-WITH-4): into a Releasable constructor or collection, by
	// `return`, or by `release(x)`. The lowerer clears the binding's
	// ownership flag there so its `with` releases only what it still
	// owns (R-15-WITH-20). Nil until the first move is recorded.
	ReleasableMoves map[*parse.IdentExpr]bool

	// NarrowedRegions: for the operand of a `x?` guard that narrows a `@T`
	// variable, where the narrowing holds: the guarded block, or from the
	// end of an early-exit `if` / `exit when` to the end of the enclosing
	// block (ToBlockEnd). Read by the language server (inlay hints); the
	// lowerer ignores it.
	NarrowedRegions map[parse.Expr]NarrowRegion

	// NarrowedReads: each read of a `@T` variable inside the scope a `?`
	// guard narrows it to T (R-08-CHECK-2..-6), mapped to T. TypeOf of
	// such a read is T, and the lowerer reads the payload of the `@T`
	// storage there, so every consumer sees a plain T value. Nil until
	// the first narrowed read is recorded.
	NarrowedReads map[*parse.IdentExpr]*TypeInfo

	// NarrowedMembers: each `@T` field path (`v.a`) that a `?` guard
	// narrows and that is bound to a plain T slot or used as an operand
	// (R-08-CHECK-2..-6, finding #585), mapped to T. TypeOf keeps the
	// field's `@T`; the lowerer reads the payload of the field there, as
	// it does for NarrowedReads. Nil until the first one is recorded.
	NarrowedMembers map[*parse.MemberExpr]*TypeInfo
	// RecordFieldAddress: a field of a runtime record, reached through
	// its raw address and given where a call takes an `@Byte` — an atomic
	// intrinsic, a platform function (R-16-INTR-17): the argument is the
	// field's address, which exists only inside that call.
	RecordFieldAddress map[parse.Expr]*TypeInfo // the `@Byte` it is given as
	// LocalTypes is the declared type of an immutable local declaration
	// in a body (`lowest: @Position(xs) = ...`), which has no entry in
	// Symbols; read by the OIR builder.
	LocalTypes map[parse.Node]*TypeInfo
}

// NewCheckResult returns a zero CheckResult with all maps allocated.
func NewCheckResult() *CheckResult {
	return &CheckResult{
		Scopes:             make(map[parse.Node]*Scope),
		Refs:               make(map[*parse.IdentExpr]*Symbol),
		Symbols:            make(map[parse.Node]*Symbol),
		TypeRefs:           make(map[*parse.NamedType]*Symbol),
		ReassignedLocals:   make(map[parse.Node]bool),
		PositionList:       make(map[*parse.CallExpr]*parse.IdentExpr),
		IteratorNext:       make(map[*parse.CallExpr]*TypeInfo),
		TypeOf:             make(map[parse.Node]*TypeInfo),
		DeltaFold:          make(map[parse.Expr]string),
		DeltaFoldType:      make(map[parse.Expr]*TypeInfo),
		SingleLits:         make(map[parse.Expr]bool),
		Overload:           make(map[*parse.CallExpr]*Symbol),
		MethodOverload:     make(map[*parse.CallExpr]*Symbol),
		CoreMethodOverload: make(map[*parse.CallExpr]*Symbol),
		PurityOf:           make(map[*parse.FunctionDecl]bool),
		NarrowedRegions:    make(map[parse.Expr]NarrowRegion),
		PanicOf:            make(map[*parse.FunctionDecl][]*TypeInfo),
		AllocOf:            make(map[*parse.FunctionDecl]bool),
		Effects:            NewEffectTable(),
		Instances:          make(map[*TypeInfo]map[string]*TypeInfo),
	}
}

// SymbolForType finds the Symbol whose Type field points at ti. Walks
// cr.Symbols. Returns nil when ti is a singleton not bound to any
// declaration symbol (universe built-ins, anonymous TypeInfos).
// Lookup is linear in the symbol-table size; callers that hit this on
// every iteration should cache the result.
func (cr *CheckResult) SymbolForType(ti *TypeInfo) *Symbol {
	if ti == nil {
		return nil
	}
	// A variable, parameter or field declared with a named type shares
	// that type's TypeInfo pointer, so a bare first-match walk over the
	// (unordered) map could answer a binding instead of the declaration
	// — `mutable a: Countdown` made the lowerer look up the layout of
	// "a" and drop a field read to the runtime hashtable path. Prefer
	// the declaring symbol; fall back to any symbol bound to ti. (Also
	// hit by class fields and constructors, finding #428.)
	//
	// cr.Symbols is a map: when several symbols qualify, symbolPrecedes
	// picks one by a fixed order, so the answer (and every name or IR
	// string derived from it) does not depend on map iteration order
	// (finding #940).
	decl, fallback := cr.symbolsForType(ti)
	if decl != nil {
		return decl
	}
	return fallback
}

// symbolsForType is the one walk over cr.Symbols behind SymbolForType,
// DeclaringSymbolForType and DisplayNameDeclared: the symbol that declares ti
// and the symbol that merely holds a value of it (a variable, parameter,
// field or constant), each the first in symbolPrecedes order.
func (cr *CheckResult) symbolsForType(ti *TypeInfo) (decl, fallback *Symbol) {
	for _, sym := range cr.Symbols {
		if sym == nil || sym.Type != ti {
			continue
		}
		if isDeclaringKind(sym.Kind) {
			if decl == nil || symbolPrecedes(sym, decl) {
				decl = sym
			}
			continue
		}
		if fallback == nil || symbolPrecedes(sym, fallback) {
			fallback = sym
		}
	}
	return decl, fallback
}

// isDeclaringKind reports whether a symbol of kind k declares the type
// it is bound to (rather than merely holding a value of it).
func isDeclaringKind(k SymbolKind) bool {
	switch k {
	case SymType, SymContract, SymTypeParam, SymGateway, SymPackage:
		return true
	}
	return false
}

// symbolPrecedes is the fixed order SymbolForType breaks ties by: source
// file, then declaration position, then name, then kind. It makes a
// reverse lookup over the unordered cr.Symbols map deterministic.
func symbolPrecedes(a, b *Symbol) bool {
	af, bf := "", ""
	if a.File != nil {
		af = a.File.Name
	}
	if b.File != nil {
		bf = b.File.Name
	}
	if af != bf {
		return af < bf
	}
	var as, bs parse.Span
	if a.Decl != nil {
		as = parse.NodeSpan(a.Decl)
	}
	if b.Decl != nil {
		bs = parse.NodeSpan(b.Decl)
	}
	if as.Start != bs.Start {
		return as.Start < bs.Start
	}
	if as.End != bs.End {
		return as.End < bs.End
	}
	if a.Name != b.Name {
		return a.Name < b.Name
	}
	return a.Kind < b.Kind
}

// DeclaringSymbolForType is SymbolForType without the fallback: the
// type, contract, type-parameter, gateway or package symbol that
// declares ti in cr, or nil when ti is declared elsewhere (an imported
// group bound here only by a field, parameter or local).
func (cr *CheckResult) DeclaringSymbolForType(ti *TypeInfo) *Symbol {
	if ti == nil {
		return nil
	}
	decl, _ := cr.symbolsForType(ti)
	return decl
}

// DeclForType returns the declaration AST node that produced ti, or
// nil if ti is not associated with a Symbol. After stage 7 of brief
// 06f, TypeInfo no longer carries its Decl directly; this helper
// preserves the previous reader pattern by routing through the
// owning Symbol.
func (cr *CheckResult) DeclForType(ti *TypeInfo) parse.Node {
	sym := cr.SymbolForType(ti)
	if sym == nil {
		return nil
	}
	return sym.Decl
}

// GenericBase returns the generic type ti was instantiated from
// (`Bounded` for `Bounded(Quantity)`), or nil when ti is not an
// instance recorded in cr.Instances. An instance TypeInfo is a clone
// with no Symbol of its own, so name- or decl-based comparisons against
// the generic declaration must go through its base (finding #461).
func (cr *CheckResult) GenericBase(ti *TypeInfo) *TypeInfo {
	if cr == nil || ti == nil {
		return nil
	}
	if ti.InstanceOf != nil {
		return ti.InstanceOf
	}
	for base, inner := range cr.Instances {
		for _, inst := range inner {
			if inst == ti {
				return base
			}
		}
	}
	return nil
}

// InstanceBaseName is the display name of ti's generic base (`Channel`
// for `Channel(Voltage)`), or "" when ti is not an instance.
func (cr *CheckResult) InstanceBaseName(ti *TypeInfo) string {
	if base := cr.GenericBase(ti); base != nil {
		return DisplayName(cr, base)
	}
	return ""
}
