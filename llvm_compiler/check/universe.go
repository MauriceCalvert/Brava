package check

import (
	"math"
	"sync"

	"bravac/parse"
)

// BuildUniverse constructs the universe scope shared by every
// compilation. It contains the built-in types, constants, and
// functions listed in llvm_compiler/05_name_resolution.md §3. The
// returned scope is a fresh instance; callers may cache it across
// files.
func BuildUniverse() *Scope {
	u := NewScope(ScopeUniverse, nil, nil)

	// Built-in types. Each gets a TypeInfo with its kind set and the
	// name matching the source spelling programmers write.
	for name, ti := range BuiltinTypes() {
		if panicPackageTypes[name] {
			// Panic's groups are reachable only through `use Panic`
			// (R-12-PRELUDE-3); BuiltinTypes keeps them for DisplayName.
			continue
		}
		u.Define(&Symbol{
			Name: name, Kind: SymType, Type: ti, Visibility: Public,
		})
	}
	// Built-in literal-like values.
	u.Define(&Symbol{Name: "TRUE", Kind: SymConstant, Type: typeBoolean, Visibility: Public})
	u.Define(&Symbol{Name: "FALSE", Kind: SymConstant, Type: typeBoolean, Visibility: Public})
	// NONE is Memory's (R-08-NONE-4): bound by `use Memory` only
	// (buildPreludeUniverse), not flat here.
	u.Define(&Symbol{Name: "true", Kind: SymConstant, Type: typeBoolean, Visibility: Public})
	u.Define(&Symbol{Name: "false", Kind: SymConstant, Type: typeBoolean, Visibility: Public})
	u.Define(&Symbol{Name: "none", Kind: SymConstant, Type: BadType, Visibility: Public})
	// MAX_LENGTH (R-07-COLL-6): Core's named number `MAX_LENGTH = 2 ** 32`,
	// the one length bound of every collection. It is bound to a
	// synthetic ConstDecl so it folds like any named number — in a range
	// bound, in another named number's initialiser (`MAX_BITS =
	// MAX_LENGTH * 8`) and in a run-time expression.
	u.Define(&Symbol{Name: "MAX_LENGTH", Kind: SymConstant, Type: typeIntegral, Visibility: Public,
		Decl: maxLengthDecl})

	// Built-in functions. These are stubs: the type checker only uses
	// the name and kind during resolution. Signatures will be filled
	// in when the checker is extended.
	for _, name := range builtinFunctions {
		u.Define(&Symbol{Name: name, Kind: SymFunction, Visibility: Public, Sigs: builtinSignatures(name)})
	}

	// Standard contract names.
	for _, name := range builtinContracts {
		u.Define(&Symbol{
			Name: name, Kind: SymType,
			Type:       &TypeInfo{Kind: TkContract},
			Visibility: Public,
		})
	}

	// Result(T, E) — the built-in fallible-result type. It was previously
	// bound as a bare TkContract with no structure, so `Result(Score,
	// String)` instantiated to an empty contract: member access typed
	// `.value` / `.error` as <bad>, and the lowerer had no variant layout,
	// so construction emitted `ret ptr null` and the accessor read a null
	// receiver and segfaulted (finding #229, falsifying C-9-1). Model it
	// as a generic union here: two type parameters, the flattened payload
	// Fields (so `r.value` / `r.error` type-check via check.go's member
	// arm), and the Ok / Err Cases (so case dispatch and the lowerer's
	// variant machinery recognise it). The Kind stays TkContract — Result
	// is not user-satisfiable and nothing keys union exhaustiveness off it
	// — but `instantiate` substitutes T/E through both Fields and Cases,
	// and the lowerer reads the Cases to dispatch via brava_rt_variant_tag.
	{
		tParam := &TypeInfo{Kind: TkTypeParam, ParamName: "T"}
		eParam := &TypeInfo{Kind: TkTypeParam, ParamName: "E"}
		resultBase := &TypeInfo{
			Kind:   TkContract,
			Params: []*TypeInfo{tParam, eParam},
			Fields: []Field{
				{Name: "value", Type: tParam},
				{Name: "error", Type: eParam},
			},
			Cases: []UnionCase{
				{Name: "Ok", Fields: []Field{{Name: "value", Type: tParam}}},
				{Name: "Err", Fields: []Field{{Name: "error", Type: eParam}}},
			},
		}
		u.Define(&Symbol{
			Name: "Result", Kind: SymType, Type: resultBase, Visibility: Public,
		})
	}

	// The compiler-built packages. Core is the implicit prelude
	// (R-12-PRELUDE-1): its members are flat in u and `Core.X` walks its
	// Members. Memory and Panic have no source; their SymPackage entries
	// sit in u.Packages and a `use` clause binds one into the importing
	// scope (resolveUseDecl). `use Hardware` is legal only in a gateway
	// (R-12-PRELUDE-5), which binds its members like any other `use`.
	buildPreludeUniverse(u)

	return u
}

// buildPreludeUniverse installs the compiler-built packages: Core's
// members flat in u plus its SymPackage, and the SymPackage entries of
// Memory, Hardware and Panic in u.Packages; Memory's and Panic's members
// are bound only by a `use` clause. Helper is package-private so tests can rebuild the
// universe deterministically via BuildUniverse().
func buildPreludeUniverse(u *Scope) {
	// Helper: define a symbol both flat in u and inside the given
	// package members scope (Core only: its members are implicit).
	defineBoth := func(members *Scope, s *Symbol) {
		s.Visibility = Public
		u.Define(s)
		clone := *s
		clone.Scope = members
		members.Symbols[s.Name] = []*Symbol{&clone}
	}
	// Helper: define a symbol in a non-implicit package's members scope
	// only. It is visible after `use <Package>`, bare or qualified.
	defineIn := func(members *Scope, s *Symbol) {
		s.Visibility = Public
		s.Scope = members
		members.Symbols[s.Name] = append(members.Symbols[s.Name], s)
	}
	u.Packages = map[string]*Symbol{}
	addPackage := func(name string, members *Scope) {
		u.Packages[name] = &Symbol{
			Name: name, Kind: SymPackage,
			Visibility: Public, Members: members,
		}
	}
	// Mirror an already-flat universe symbol (e.g. Count, Boolean,
	// the contracts) into a package's Members scope without
	// re-defining it on u.
	mirror := func(members *Scope, name string) {
		if existing := u.Symbols[name]; len(existing) > 0 && existing[0] != nil {
			clone := *existing[0]
			clone.Scope = members
			members.Symbols[name] = []*Symbol{&clone}
		}
	}

	// --- Core ----------------------------------------------------------
	coreMembers := NewScope(ScopePackage, u, nil)
	for _, n := range []string{
		"Count", "Byte", "ExitCode", "Boolean", "TRUE", "FALSE",
		"Equatable", "Comparable", "Formattable",
		"Releasable", "Iterable", "Iterator", "Result",
	} {
		mirror(coreMembers, n)
	}
	// Brief 21 stage 7 (D4a): Result(T, E)'s `Ok` / `Err` variants
	// are part of the implicit prelude per §17.0. Bind them as flat
	// SymConstants in the universe (mirroring the brief-18 SinkOutcome
	// precedent) so bare-name use like `Ok(value)` and `Err(error)`
	// resolves through the resolver. Generic parameter substitution is
	// the lowerer / type checker's job; the resolver just needs the
	// names in scope.
	defineBoth(coreMembers, &Symbol{Name: "Ok", Kind: SymConstant})
	defineBoth(coreMembers, &Symbol{Name: "Err", Kind: SymConstant})
	u.Define(&Symbol{
		Name: "Core", Kind: SymPackage,
		Visibility: Public, Members: coreMembers,
	})

	// --- Memory --------------------------------------------------------
	memMembers := NewScope(ScopePackage, u, nil)
	// NONE is written only after `use Memory` (R-08-NONE-4, R-08-DEF-1);
	// Core's Iterator.next / T'try still produce @T values that any unit
	// may receive and pass on (R-12-PRELUDE-2).
	defineIn(memMembers, &Symbol{Name: "NONE", Kind: SymConstant, Type: BadType})
	defineIn(memMembers, &Symbol{
		Name: "ref_equals", Kind: SymFunction,
	})
	defineIn(memMembers, &Symbol{
		Name: "alloc", Kind: SymFunction,
	})
	addPackage("Memory", memMembers)

	// --- Hardware ------------------------------------------------------
	hwMembers := NewScope(ScopePackage, u, nil)
	// HardwareName marks every Hardware type (R-16-HWTYPE-2). Pointer and
	// Size share one TypeInfo. Float32 and Float64 are two types, IEEE
	// single and double precision (§17.21: `digits 6`, `digits 15`), so
	// each carries its own TypeInfo and FloatDigits (finding #598).
	intType := &TypeInfo{Kind: TkIntegral, HardwareName: "Pointer"}
	float32Type := &TypeInfo{Kind: TkReal, HardwareName: "Float32", FloatDigits: 6}
	float64Type := &TypeInfo{Kind: TkReal, HardwareName: "Float64", FloatDigits: 15}
	// Each Hardware fixed-width integer carries its own TypeInfo with the
	// logical bit width + signedness so the lowerer can emit width-correct
	// bitwise / shift / rotate / single-bit / count / wrap ops (finding
	// #200). Kind stays TkIntegral, so `assignable` (numeric↔numeric) and
	// the primitive-conversion path are unchanged. Pointer/Size are
	// platform-dependent; left width-less here (no width-dependent op is
	// exercised on them) and resolved to i64 storage like other integrals.
	hwInts := []struct {
		name      string
		bits      int
		signed    bool
		low, high int64
	}{
		{"Int8", 8, true, -128, 127},
		{"Int16", 16, true, -32_768, 32_767},
		{"Int32", 32, true, -2_147_483_648, 2_147_483_647},
		{"Int64", 64, true, math.MinInt64, math.MaxInt64},
		{"Uint8", 8, false, 0, 255},
		{"Uint16", 16, false, 0, 65_535},
		{"Uint32", 32, false, 0, 4_294_967_295},
	}
	for _, hi := range hwInts {
		// Modelled as a bounded TkRange so explicit conversion and
		// arithmetic enforce the type's bounds (overflow → Conversion_
		// overflow / RangeOverflow per §17.21 / R-17-HW-3); storage is
		// i64 like any range, so the HwBits-driven op lowering is
		// unaffected. Uint64's 2^64-1 bound exceeds int64, so it stays a
		// bound-less TkIntegral below (any i64 bit pattern is a valid
		// Uint64; conversion from a wider type is impossible).
		defineIn(hwMembers, &Symbol{
			Name: hi.name, Kind: SymType,
			Type: &TypeInfo{
				Kind: TkRange, Low: hi.low, High: hi.high, Named: true, BoundsExact: true,
				HwBits: hi.bits, HwSigned: hi.signed, HardwareName: hi.name,
			},
		})
	}
	defineIn(hwMembers, &Symbol{
		Name: "Uint64", Kind: SymType,
		Type: &TypeInfo{Kind: TkIntegral, HwBits: 64, HwSigned: false, HardwareName: "Uint64"},
	})
	for _, n := range []string{"Pointer", "Size"} {
		defineIn(hwMembers, &Symbol{Name: n, Kind: SymType, Type: intType})
	}
	defineIn(hwMembers, &Symbol{Name: "Float32", Kind: SymType, Type: float32Type})
	defineIn(hwMembers, &Symbol{Name: "Float64", Kind: SymType, Type: float64Type})
	defineIn(hwMembers, &Symbol{Name: "WORD_SIZE", Kind: SymConstant, Type: intType})
	// Raw (§16.11.6, R-16-LAYOUT-8, R-17-HW-14): one message's bits, the
	// layout boundary type. Gateway-only like every Hardware member and
	// opaque: a runtime seq holding the bit length, then the bytes that
	// carry the bits (lower/layout_codec.go). Its operations are typed by
	// rule_hardware_raw.go.
	defineIn(hwMembers, &Symbol{Name: "Raw", Kind: SymType, Type: &TypeInfo{Kind: TkGroup, HardwareName: "Raw"}})
	for _, n := range []string{"decode", "encode", "to_bytes", "bit_length"} {
		defineIn(hwMembers, &Symbol{Name: n, Kind: SymFunction})
	}
	for _, n := range []string{
		"bit_and", "bit_or", "bit_xor", "bit_not",
		"shift_left", "shift_right",
		"rotate_left", "rotate_right",
		"wrap_add", "wrap_sub", "wrap_mul",
		"bit", "set_bit", "clear_bit", "toggle_bit",
		"count_ones", "count_zeros",
		"count_leading_zeros", "count_trailing_zeros",
	} {
		defineIn(hwMembers, &Symbol{Name: n, Kind: SymFunction})
	}
	addPackage("Hardware", hwMembers)
	// Hardware is gateway-only (R-12-PRELUDE-5, §17.21): its names
	// resolve only through a gateway's `use Hardware` (finding #497).

	// --- Panic ---------------------------------------------------------
	panicMembers := NewScope(ScopePackage, u, nil)
	groupT := &TypeInfo{Kind: TkGroup}
	valueForms := panicCatalogueValueForms()
	for _, n := range []string{
		"RangeOverflow", "DivisionByZero",
		"IndexOutOfRange", "EmptyCollection",
		"StepZero", "AllocationFailure",
		"AssertError", "ChannelClosed", "GatewayError",
		"SinkTimeout", "SinkReleaseFailed", "TaskCancelled", "Deadlock",
		"StackExhausted", "DuplicateKey",
		"PanicRecord", "ForeignFault", "KillTimeout",
	} {
		// #289 A1: a catalogue group with a constructible value-form
		// schema gets its own field-bearing TypeInfo; the rest share the
		// fields-less groupT.
		t := groupT
		if vf, ok := valueForms[n]; ok {
			t = vf
		}
		defineIn(panicMembers, &Symbol{Name: n, Kind: SymType, Type: t})
	}
	// Finding #75 M1 — PanicInfo gets its own TypeInfo (typePanicInfo,
	// a package-level singleton) with Fields populated per §15.2 so
	// `info.source`, `info.line`, …, `info.suppressed` type-check
	// end-to-end. The shared fields-less groupT singleton above lets
	// bare field access fall through to a permissive shape that the
	// lowerer then routes to the runtime dictionary path, mismatching
	// brava_rt_panic_info_new's flat layout and crashing at runtime.
	// The same singleton is registered under "PanicInfo" in
	// BuiltinTypes so DisplayName's reverse-lookup resolves the user-
	// visible name; the lowerer reads that name to find the matching
	// groupLayout registered by registerBuiltinLayouts.
	defineIn(panicMembers, &Symbol{
		Name: "PanicInfo", Kind: SymType, Type: typePanicInfo,
	})
	// §17.26: the bounded acyclic types a PanicRecord is made of
	// (R-13-SEND-6, finding #1295).
	defineIn(panicMembers, &Symbol{Name: "PanicText", Kind: SymType, Type: typePanicText})
	defineIn(panicMembers, &Symbol{Name: "PanicSuppressed", Kind: SymType, Type: typePanicSuppressed})
	defineIn(panicMembers, &Symbol{Name: "PanicRecordInfo", Kind: SymType, Type: typePanicRecordInfo})
	// SinkOutcome union with its three unit variants.
	sinkOutcome := typeSinkOutcome
	// DeadlockCall (§17.26): the enumeration of Deadlock's `call` field. Its
	// members are named through the type (`Panic.DeadlockCall.Join`), never
	// as bare members of Panic: the catalogue's other enumerations
	// (ChannelDirection: Send, Receive) share the names, and a bare
	// `Panic.Send` could not say which it meant (finding #1930).
	defineIn(panicMembers, &Symbol{Name: "DeadlockCall", Kind: SymType, Type: typeDeadlockCall})
	for _, st := range []struct {
		name string
		ti   *TypeInfo
	}{{"SinkResult", typeSinkResult}, {"SinkOptions", typeSinkOptions}, {"SinkPriority", typeSinkPriority}} {
		defineIn(panicMembers, &Symbol{Name: st.name, Kind: SymType, Type: st.ti})
	}
	soSym := &Symbol{Name: "SinkOutcome", Kind: SymType, Type: sinkOutcome}
	defineIn(panicMembers, soSym)
	for _, vn := range []string{"Continue", "Stop", "StopSuppressPropagation"} {
		defineIn(panicMembers, &Symbol{
			Name: vn, Kind: SymConstant, Type: sinkOutcome,
		})
	}
	defineIn(panicMembers, &Symbol{
		Name: "PanicSink", Kind: SymType,
		Type: &TypeInfo{Kind: TkContract},
	})
	defineIn(panicMembers, &Symbol{
		Name: "SinkHandle", Kind: SymType,
		Type: typeSinkHandle,
	})
	defineIn(panicMembers, &Symbol{Name: "register", Kind: SymFunction})
	// No set_exit_code / exit_code: a sink returns its exit code in its
	// SinkResult (R-15-TERM-2; R-15-REG-9/10 retired, finding #1091).
	// Finding #43 M6b — Panic.suppressed_count(info) reads the count
	// of release-time panics recorded into info.suppressed during a
	// with-block's panic-unwind release loop (§15.4.4 point 3).
	defineIn(panicMembers, &Symbol{Name: "suppressed_count", Kind: SymFunction})
	addPackage("Panic", panicMembers)

	// --- String --------------------------------------------------------
	// String is already universe-scope as the immutable text class
	// (SymType, populated by BuiltinTypes above); the package and the
	// class share a name. Rather than overwrite the class with a
	// SymPackage we attach Members directly to the existing Symbol so
	// qualified access (`String.iterator`, `String.from_code_point`,
	// etc.) walks structurally while the class semantics — type
	// references, constructors, comparisons — continue through the
	// SymType binding. The resolver inspects sym.Members regardless of
	// Kind, so this works without further plumbing.
	if existing := u.Symbols["String"]; len(existing) > 0 && existing[0] != nil {
		strMembers := NewScope(ScopePackage, u, nil)
		// Re-expose the class itself under qualified `String.String`
		// (cheap, harmless, and documents the package surface).
		mirror(strMembers, "String")
		// §17.3 surface — bind methods accessed only via qualified
		// `String.foo` form (no bare-name leak into the universe).
		strMembers.Symbols["from_code_point"] = []*Symbol{{
			Name: "from_code_point", Kind: SymFunction,
			Visibility: Public, Scope: strMembers,
			// Finding #316: carry the signature so the call types as
			// String — un-typed, `from_code_point(97) == from_code_point(97)`
			// fell through to a pointer icmp and answered FALSE.
			Type: &TypeInfo{Kind: TkFunc,
				// R-02-CODE-3: a code point is 0..0x10_FFFF; the argument is bound
				// to that range, so a literal past it is rejected statically and
				// any other value must be proven in it (finding #870)
				Params:  []*TypeInfo{{Kind: TkRange, Low: 0, High: 0x10FFFF, Named: true}},
				Returns: []*TypeInfo{typeString}},
		}}
		existing[0].Members = strMembers
	}

	// --- CodePoint's named members (R-02-CODE-2) -------------------------
	// CodePoint is Core's `code` enumeration of every scalar; six members
	// carry names (`Tab as 0x9`, ...). They are visible bare, by the
	// bare-name rule (R-05-BARE-1), and qualified (`CodePoint.LineFeed`).
	// A user enumeration literal or union variant of the same name is
	// found first by lookup, but a bare use of it outside a `when`
	// choice is E_NAME_AMBIGUOUS (ruleCodePointNameAmbiguous).
	// Each is a constant of type CodePoint whose value is its scalar
	// (CodePointMemberCode); the lowerer folds it to that literal.
	if existing := u.Symbols["CodePoint"]; len(existing) > 0 && existing[0] != nil {
		cpMembers := NewScope(ScopePackage, u, nil)
		for _, n := range codePointMemberOrder {
			sym := &Symbol{Name: n, Kind: SymConstant, Type: typeChar, Visibility: Public, Scope: cpMembers}
			cpMembers.Symbols[n] = []*Symbol{sym}
			if len(u.Symbols[n]) == 0 {
				u.Symbols[n] = []*Symbol{sym}
			}
		}
		existing[0].Members = cpMembers
	}
}

// maxLengthDecl is the synthetic declaration `MAX_LENGTH = 4_294_967_296`
// (2 ** 32, R-07-COLL-6) behind the universe's MAX_LENGTH.
var maxLengthDecl = &parse.ConstDecl{
	Name: parse.Ident{Name: "MAX_LENGTH"},
	Init: &parse.IntLiteral{Text: "4_294_967_296"},
}

// codePointMemberOrder lists CodePoint's named members in declaration
// order (R-02-CODE-2).
var codePointMemberOrder = []string{"Nul", "Tab", "LineFeed", "CarriageReturn", "Space", "Replacement"}

// codePointMembers maps each named member of CodePoint to its scalar.
var codePointMembers = map[string]int64{
	"Nul": 0x0, "Tab": 0x9, "LineFeed": 0xA, "CarriageReturn": 0xD,
	"Space": 0x20, "Replacement": 0xFFFD,
}

// CodePointMemberCode reports the scalar of the CodePoint member named
// name (R-02-CODE-2), for the lowerer's constant fold.
func CodePointMemberCode(name string) (int64, bool) {
	v, ok := codePointMembers[name]
	return v, ok
}

// IsCodePointMember reports whether sym is one of CodePoint's named
// members bound by the universe (not a user declaration of that name).
func IsCodePointMember(sym *Symbol) bool {
	if sym == nil || sym.Kind != SymConstant || sym.Decl != nil || sym.Type == nil || sym.Type.Kind != TkChar {
		return false
	}
	_, ok := codePointMembers[sym.Name]
	return ok
}

// Shared singletons for primitive types. These are reused by both the
// universe builder and by the type checker's literal-typing rules.
// Display names route through BuiltinTypes() reverse-lookup in
// DisplayName — no Name field is stored on the singletons themselves.
var (
	typeUnit      = &TypeInfo{Kind: TkUnit}
	typeBoolean   = &TypeInfo{Kind: TkBoolean}
	typeIntegral  = &TypeInfo{Kind: TkIntegral}
	typeCountable = &TypeInfo{Kind: TkCountable}
	typeReal      = &TypeInfo{Kind: TkReal}
	typeChar      = &TypeInfo{Kind: TkChar}
	// String is Core's name for List(CodePoint) (R-03-STRING-1/-4): one
	// type, a TkSequence of CodePoint; the name is a spelling only.
	typeString = &TypeInfo{Kind: TkSequence, Elem: typeChar, Params: []*TypeInfo{typeChar}}
	typeByte   = &TypeInfo{Kind: TkByte}
	// ExitCode is Core's standard range `type ExitCode is 0..255`
	// (R-12-PRELUDE-2, §14.1 R-14-MAIN-3): main's exit code (#1263).
	typeExitCode = &TypeInfo{Kind: TkRange, Named: true, Low: 0, High: 255, BoundsExact: true}

	// typeSinkPriority is Panic.SinkPriority, `-1_000..1_000` (R-15-REG-2,
	// R-15-REG-6): the type of SinkOptions.priority.
	typeSinkPriority = &TypeInfo{Kind: TkRange, Named: true, Low: -1000, High: 1000, BoundsExact: true}
	typeList         = &TypeInfo{Kind: TkSequence}
	typeMap          = &TypeInfo{Kind: TkCollection}
	typeSet          = &TypeInfo{Kind: TkSet}
	// The bounded collections' names as values (`BoundedList()`, the
	// empty literal, finding #530); the types resolve through
	// resolveBoundedType.
	typeBoundedList   = &TypeInfo{Kind: TkSequence}
	typeBoundedSet    = &TypeInfo{Kind: TkSet}
	typeBoundedMap    = &TypeInfo{Kind: TkCollection}
	typeBoundedString = &TypeInfo{Kind: TkSequence, Elem: typeChar, Params: []*TypeInfo{typeChar}}
	// BoundedPriorityQueue(T, Capacity) resolves to a PriorityQueue(T)
	// instance with its capacity (finding #554).
	typeBoundedPriorityQueue = &TypeInfo{Kind: TkClass}

	// Finding #75 M1 — PanicInfo is the universe-scope group passed
	// to a try handler's `when panic(e, info)` binding. Hoisted as a
	// package-level singleton (rather than constructed inline in
	// buildPreludeUniverse) so DisplayName's BuiltinTypes() reverse-
	// lookup returns "PanicInfo" and the lowerer's baseTypeName can
	// find the matching groupLayout registered by registerBuiltinLayouts.
	// Self-referential Fields are initialised in init() to break the
	// var-declaration cycle.
	typePanicInfo = &TypeInfo{Kind: TkGroup}

	// Finding #289 A1 — §15.6 panic catalogue value-form schemas. A
	// catalogue panic used as a *data value*
	// (`e: Panic.IndexOutOfRange = Panic.IndexOutOfRange(index="0",
	// length="0")`) is an inert record describing a would-be panic,
	// distinct from raising it (the statement form, finding #279). Each
	// constructible group carries its own field-bearing TypeInfo (the
	// shared fields-less groupT below serves the catalogue groups with no
	// value-form schema). Fields are String descriptors — human-readable
	// context, uniform with the other catalogue groups. Populated in
	// init() and registered in BuiltinTypes for the lowerer's
	// baseTypeName reverse-lookup.
	typePanicIndexOOR  = &TypeInfo{Kind: TkGroup}
	typePanicEmptyColl = &TypeInfo{Kind: TkGroup}
	typePanicRangeOver = &TypeInfo{Kind: TkGroup}
	typePanicDivZero   = &TypeInfo{Kind: TkGroup}
	// SinkTimeout's value form (§15.8.5: sink_name, budget)
	typePanicSinkTimeout = &TypeInfo{Kind: TkGroup}
	// Deadlock's value form (§17.26, R-13-DET-7): the runtime raises it
	// with a payload record `{call: DeadlockCall}`; a handler reads
	// `e.call`. The runtime builds it (runtimeRecord).
	typePanicDeadlock = &TypeInfo{Kind: TkGroup}
	// DeadlockCall: the blocked call a Deadlock was raised at (§17.26),
	// an enumeration in ordinal order Join, Send, Receive.
	typeDeadlockCall = &TypeInfo{Kind: TkEnum, EnumNames: []string{"Join", "Send", "Receive"}}

	// R-15-SINK-5 — the PanicRecord group a sink and a panic_to receiver
	// get: payload_type, payload_image, info, annotations. The runtime
	// builds it as four pointer slots (Runtime/tasks.brava sched_panic_record),
	// so the fields are readable like any group's.
	typePanicRecord = &TypeInfo{Kind: TkGroup}

	// §17.26 (finding #1295): a PanicRecord is a message type (R-13-SEND-6),
	// so its fields are bounded and acyclic. PanicText is BoundedString(256);
	// PanicRecordInfo is the record's own info (the call chain bounded to 16
	// frames, the suppressed panics a flat list of at most 8 PanicSuppressed);
	// the annotations are a BoundedMap(PanicText, PanicText, 16). The runtime
	// truncates a longer value when it builds the record.
	typePanicText         = boundedStringType(256)
	typePanicSuppressed   = &TypeInfo{Kind: TkGroup}
	typePanicRecordInfo   = &TypeInfo{Kind: TkGroup}
	typeRecordAnnotations = &TypeInfo{Kind: TkCollection, Key: typePanicText, Value: typePanicText,
		Params: []*TypeInfo{typePanicText, typePanicText}, BoundedCap: 16}

	// R-15-SINK-4 — SinkOutcome and the SinkResult a sink returns:
	// outcome, annotations added to the record, and an exit code. A
	// construction may omit annotations (an empty Map) and exit_code (NONE).
	typeSinkOutcome = &TypeInfo{
		Kind: TkUnion,
		Cases: []UnionCase{
			{Name: "Continue"},
			{Name: "Stop"},
			{Name: "StopSuppressPropagation"},
		},
	}
	typeSinkResult = &TypeInfo{Kind: TkGroup}

	// typeAnnotations: the annotations a sink returns and a record carries,
	// Map(String, String) (R-15-SINK-5, R-15-SINK-6). It was the bare Map,
	// so a `for k, v` over a record's annotations read raw words.
	typeAnnotations = &TypeInfo{Kind: TkCollection, Key: typeString, Value: typeString}

	// R-15-REG-2 — SinkOptions: the registration options (priority, and the
	// budget, a Time Duration); a construction may leave out either member.
	typeSinkOptions = &TypeInfo{Kind: TkGroup}

	// typeSinkBudget stands for the Time package's Duration as the type of
	// SinkOptions.budget: the universe is built before any package loads, so
	// a construction matches the argument against Time's own symbol
	// (checkSinkBudgetArg). The lowerer stores the count of microseconds.
	typeSinkBudget = &TypeInfo{Kind: TkClass}
)

func init() {
	typePanicInfo.Fields = []Field{
		{Name: "source", Type: typeString},
		{Name: "line", Type: typeCountable},
		{Name: "stack", Type: &TypeInfo{Kind: TkSequence, Elem: typeString}},
		{Name: "utc_microseconds", Type: typeCountable},
		{Name: "suppressed", Type: &TypeInfo{Kind: TkSequence, Elem: typePanicInfo}},
	}
	typeSinkOptions.Fields = []Field{
		{Name: "priority", Type: typeSinkPriority},
		{Name: "budget", Type: typeSinkBudget},
	}
	typeSinkResult.Fields = []Field{
		{Name: "outcome", Type: typeSinkOutcome},
		{Name: "annotations", Type: typeAnnotations},
		{Name: "exit_code", Type: &TypeInfo{Kind: TkRef, Elem: typeCountable}},
	}
	typePanicSuppressed.Fields = []Field{
		{Name: "source", Type: typePanicText},
		{Name: "line", Type: typeCountable},
		{Name: "payload_image", Type: typePanicText},
	}
	typePanicRecordInfo.Fields = []Field{
		{Name: "source", Type: typePanicText},
		{Name: "line", Type: typeCountable},
		{Name: "stack", Type: &TypeInfo{Kind: TkSequence, Elem: typePanicText,
			Params: []*TypeInfo{typePanicText}, BoundedCap: 16}},
		{Name: "utc_microseconds", Type: typeCountable},
		{Name: "suppressed", Type: &TypeInfo{Kind: TkSequence, Elem: typePanicSuppressed,
			Params: []*TypeInfo{typePanicSuppressed}, BoundedCap: 8}},
	}
	typePanicRecord.Fields = []Field{
		{Name: "payload_type", Type: typePanicText},
		{Name: "payload_image", Type: typePanicText},
		{Name: "info", Type: typePanicRecordInfo},
		{Name: "annotations", Type: typeRecordAnnotations},
	}
	typePanicIndexOOR.Fields = []Field{
		{Name: "index", Type: typeString},
		{Name: "length", Type: typeString},
	}
	typePanicEmptyColl.Fields = []Field{
		{Name: "operation", Type: typeString},
		{Name: "container", Type: typeString},
	}
	typePanicRangeOver.Fields = []Field{
		{Name: "value", Type: typeString},
		{Name: "target_type", Type: typeString},
	}
	typePanicDivZero.Fields = []Field{
		{Name: "numerator", Type: typeString},
		{Name: "divisor_type", Type: typeString},
	}
	typePanicDeadlock.Fields = []Field{
		{Name: "call", Type: typeDeadlockCall},
	}
	typePanicSinkTimeout.Fields = []Field{
		{Name: "sink_name", Type: typeString},
		{Name: "budget", Type: typeSinkBudget},
	}
}

// panicCatalogueValueForms maps each §15.6 catalogue group that has a
// constructible value-form schema (#289 A1) to its field-bearing
// TypeInfo. Catalogue groups absent from this map share the fields-less
// groupT and are not constructible as values.
func panicCatalogueValueForms() map[string]*TypeInfo {
	return map[string]*TypeInfo{
		"IndexOutOfRange": typePanicIndexOOR,
		"EmptyCollection": typePanicEmptyColl,
		"RangeOverflow":   typePanicRangeOver,
		"DivisionByZero":  typePanicDivZero,
		"SinkTimeout":     typePanicSinkTimeout,
		"Deadlock":        typePanicDeadlock,
		"PanicRecord":     typePanicRecord,
	}
}

// BuiltinTypes returns the full set of built-in type names mapped to
// their TypeInfo. Exported so other passes (e.g. lowering) can look up
// types by name without duplicating the mapping.
func BuiltinTypes() map[string]*TypeInfo {
	m := map[string]*TypeInfo{
		"Unit":     typeUnit,
		"Boolean":  typeBoolean,
		"Integral": typeIntegral,
		"Integer":  typeIntegral, // TODO: remove once examples updated
		// R-02-COUNT-14: the library spelling of Integral (finding #840).
		"UniversalInteger": typeIntegral,
		"Countable":        typeCountable,
		"Count":            typeCountable, // TODO: remove once examples updated
		"Real":             typeReal,
		"Real32":           typeReal,
		"Real64":           typeReal,
		"CodePoint":        typeChar, // R-02-CODE-2: run-time value is the scalar
		"String":           typeString,
		"Byte":             typeByte,
		"ExitCode":         typeExitCode,
		"List":             typeList,
		"Map":              typeMap,
		"Set":              typeSet,
		// Bounded collections (§17.1.5, finding #530).
		"BoundedList":          typeBoundedList,
		"BoundedSet":           typeBoundedSet,
		"BoundedMap":           typeBoundedMap,
		"BoundedString":        typeBoundedString,
		"BoundedPriorityQueue": typeBoundedPriorityQueue,
		// Finding #75 M1 — registered so DisplayName's reverse-lookup
		// returns "PanicInfo" for the universe-scope group whose Fields
		// are populated in init(). The lowerer's baseTypeName feeds the
		// returned name to groupLayouts (see registerBuiltinLayouts in
		// llvm_compiler/lower/lower.go).
		"PanicInfo":       typePanicInfo,
		"PanicSuppressed": typePanicSuppressed,
		"PanicRecordInfo": typePanicRecordInfo,
		// #289 A1 — catalogue value-form groups, so DisplayName's
		// reverse-lookup resolves the user-visible name and the lowerer's
		// baseTypeName finds the groupLayout (registerBuiltinLayouts).
		"IndexOutOfRange": typePanicIndexOOR,
		"EmptyCollection": typePanicEmptyColl,
		"RangeOverflow":   typePanicRangeOver,
		"DivisionByZero":  typePanicDivZero,
		"SinkTimeout":     typePanicSinkTimeout,
		"Deadlock":        typePanicDeadlock,
		"PanicRecord":     typePanicRecord,
		"SinkResult":      typeSinkResult,
		"SinkOptions":     typeSinkOptions,
	}
	return m
}

// builtinAliasNames are the second spellings of a built-in type: each
// names the same TypeInfo as its canonical name (Integer and the library's
// UniversalInteger for Integral, R-02-COUNT-14; Count for Countable; the
// library's Real32 and Real64 for Real, R-02-FLOAT-REAL-1). A reverse
// lookup from a TypeInfo to its name answers the canonical name, never an
// alias (finding #940).
var builtinAliasNames = map[string]bool{
	"Integer": true, "UniversalInteger": true, "Count": true,
	"Real32": true, "Real64": true,
}

// builtinCanonicalNames is the reverse of BuiltinTypes restricted to the
// canonical spellings: one name per built-in TypeInfo. Built lazily, after
// every package init() has set the universe TypeInfos.
var builtinCanonicalNames = sync.OnceValue(func() map[*TypeInfo]string {
	m := map[*TypeInfo]string{}
	for name, ti := range BuiltinTypes() {
		if builtinAliasNames[name] {
			continue
		}
		if prev, dup := m[ti]; dup {
			panic("check: built-in type has two canonical names: " + prev + ", " + name)
		}
		m[ti] = name
	}
	return m
})

// BuiltinTypeName returns the canonical name of ti when it is one of the
// built-in types. The answer does not depend on map iteration order: a
// type with several spellings answers its canonical one (`Integral`, not
// `Integer` or `UniversalInteger`; finding #940).
func BuiltinTypeName(ti *TypeInfo) (string, bool) {
	if ti == nil {
		return "", false
	}
	name, ok := builtinCanonicalNames()[ti]
	return name, ok
}

// IsCompilerBuiltPackage reports whether name is a package the compiler
// builds itself rather than loading from source: Core (the implicit
// prelude) and Memory, Panic and Hardware, which a `use` clause binds
// from the universe's Packages map.
func IsCompilerBuiltPackage(name string) bool {
	switch name {
	case "Core", "Memory", "Panic", "Hardware":
		return true
	}
	return false
}

// panicPackageTypes are the BuiltinTypes entries that belong to the
// Panic package: BuildUniverse leaves them out of the flat universe so
// they resolve only after `use Panic` (R-12-PRELUDE-3).
var panicPackageTypes = map[string]bool{
	"PanicInfo": true, "PanicSuppressed": true, "PanicRecordInfo": true, "PanicText": true, "IndexOutOfRange": true, "EmptyCollection": true,
	"RangeOverflow": true, "DivisionByZero": true, "PanicRecord": true, "SinkResult": true, "SinkOptions": true,
}

// builtinFunctions is the list of names the universe scope binds to
// Symbol entries of kind SymFunction. These are the runtime primitives
// every Brava source file can call without a `use` clause.
//
// The four entries `register`, `method_address`, `set_exit_code`,
// `exit_code` lived here from 06b stage 3 to 08 stage 5 as stopgaps:
// bravac was single-file so `use Panic` could not load panic.brava
// and the four privileged-intrinsic names had to be reachable from
// the universe scope or the resolver would reject them. 08 stage 5
// retires those entries — `use Panic` now triggers an on-demand
// stdlib load that registers the four names through panic.brava's
// own declarations.
var builtinFunctions = []string{
	"count", "length", "size",
	"contains", "abs", "min", "max",
	// The position operations of R-02-POS-4 (next / previous / midpoint,
	// with min / max above): compiler-provided over a Position(xs).
	"next", "previous", "midpoint",
	"append", "put", "add",
	"remove", "get", "send", "receive",
	// insert / prepend join append / remove / put as universe-bound
	// collection mutators (finding #238). Each has a persistent and a
	// mutable overload in the Collections classes; a free-function call
	// with an untyped literal arg otherwise ties across the duplicated
	// stdlib candidates and spuriously reports E_NAME_AMBIGUOUS. The
	// universe stub makes the call auto-fit like its siblings; the
	// lowerer dispatches by name + first-arg mutability (lowerListInsert
	// / lowerListPrepend), independent of which overload symbol is
	// recorded.
	"insert", "prepend",
	"image", "reverse", "merge",
	// enqueue / dequeue / peek are PriorityQueue's own bodied functions
	// (§17.1.4, finding #580); the universe stub keeps a package's own
	// same-named function unambiguous, and the lowerer binds a call on a
	// PriorityQueue to the class's function (externClassFuncForArg).
	"enqueue", "dequeue", "empty",
	"first", "last", "peek", "pop",
	"respond",
	"to_string",
	// A bounded collection's unbounded counterpart (R-17-BOUNDED-2,
	// finding #530); Query's terminals of the same names extend them.
	"to_list", "to_set", "to_map",
	// (`zip` is Query's function, its real `yield T, R` body, finding
	// #1265: no universe stub)
	// say(x): the compiler-debugging builtin. Any type, legal everywhere;
	// writes x's image to stderr and returns x. It is invisible to the
	// language: pure, panic-free, never part of a program's meaning (the
	// Featherweight translation erases it), so it is deliberately absent
	// from impureNames and from every rule.
	"say",
	// The operations of a circle (R-02-MOD-4, R-02-MOD-5, #2635): scale
	// operations like `to`, needing no `use`; their checks are unit_modular.go's.
	"ahead", "nearest", "within",
}

// BuiltinFunctionNames returns the set of universe-bound SymFunction
// stub names. The driver uses this to drop them from standard-library
// package surfaces so the lowerer's runtime-call dispatch keeps owning
// the call shape.
func BuiltinFunctionNames() map[string]bool {
	out := make(map[string]bool, len(builtinFunctions))
	for _, n := range builtinFunctions {
		out[n] = true
	}
	return out
}

// builtinContracts is the list of names bound to contract symbols in
// the universe. The type checker uses these when evaluating `implements`
// clauses and constraint annotations. "Panic" was retired here in
// brief 18 stage 3 — the name is now the universe-scope SymPackage
// (qualified-access namespace for Panic.RangeOverflow, Panic.register,
// etc.); the contract-style binding is `PanicSink`.
var builtinContracts = []string{
	"Equatable", "Comparable", "Formattable",
	"Releasable", "Iterable", "Iterator",
	"Numeric",
	// "Result" is no longer bound here as a bare contract — it is defined
	// above (in BuildUniverse) as a generic union-shaped type so its
	// Ok/Err variants and value/error payloads model correctly (#229).
}

// CompilerProvidedStub reports whether fd is a written signature of a
// compiler-provided operation (R-12-PROVIDED-1): a function whose name the
// universe binds, declared with no body, no locals and none of the three
// bodiless forms (R-11-SYN-1).
func CompilerProvidedStub(fd *parse.FunctionDecl) bool {
	return fd.Body == nil && !fd.IsSeparate && !fd.IsExternal && fd.IntrinsicName == "" &&
		len(fd.Locals) == 0 && BuiltinFunctionNames()[fd.Name.Name]
}

// BindCompilerProvided applies R-12-PROVIDED-1 to the members a package
// exports: a member that declares a compiler-provided entity is that
// entity, exported as the universe binding of its name (marked Provided):
// `P.name` and, once `use P` is in effect, the bare `name` denote the one
// entity, the bare name through the universe itself.
//
//   - A class whose name is a built-in type (Collections' List, Set, Map)
//     declares the built-in type.
//   - A name the universe binds as an operation is the compiler's
//     operation when the package declares it compiler-provided at least
//     once: as a signature (CompilerProvidedStub) or as a function of a
//     collection class (CollectionClasses). The package's other declarations of the name are
//     the operation's implementations for their argument types, reached
//     through its dispatch.
//
// Every other member is the package's own. The rule is the same for every
// package and every root.
func BindCompilerProvided(syms map[string][]*Symbol) map[string][]*Symbol {
	builtin := BuiltinTypes()
	builtinFns := BuiltinFunctionNames()
	classFns := classFunctions(syms)
	for k, ss := range syms {
		if len(ss) == 0 {
			continue
		}
		if ti, ok := builtin[k]; ok && !panicPackageTypes[k] && allClassDecls(ss) {
			syms[k] = []*Symbol{{Name: k, Kind: SymType, Type: ti, Visibility: Public, Provided: true}}
			continue
		}
		if !builtinFns[k] {
			continue
		}
		for _, s := range ss {
			if s != nil && compilerProvidedFn(s, classFns) {
				syms[k] = []*Symbol{{Name: k, Kind: SymFunction, Visibility: Public, Provided: true}}
				break
			}
		}
	}
	return syms
}

func allClassDecls(ss []*Symbol) bool {
	for _, s := range ss {
		if s == nil {
			return false
		}
		if _, ok := s.Decl.(*parse.ClassDecl); !ok {
			return false
		}
	}
	return true
}

// compilerProvidedFn: s declares a compiler-provided operation, as a
// signature or as a function of a collection class (classFns: the
// functions the package's collection classes declare), the operation's implementation for that
// class, reached through the operation's dispatch.
func compilerProvidedFn(s *Symbol, classFns map[*parse.FunctionDecl]bool) bool {
	fd, ok := s.Decl.(*parse.FunctionDecl)
	return ok && (CompilerProvidedStub(fd) || classFns[fd])
}

// CollectionClasses are the classes whose operations the compiler
// provides (R-12-PROVIDED-1, R-17-COLL-3): a call of one of their
// functions by an operation's name goes through the operation's dispatch.
var CollectionClasses = map[string]bool{"List": true, "Set": true, "Map": true, "PriorityQueue": true}

// classFunctions: the functions declared by the collection classes among syms.
func classFunctions(syms map[string][]*Symbol) map[*parse.FunctionDecl]bool {
	out := map[*parse.FunctionDecl]bool{}
	for _, ss := range syms {
		for _, s := range ss {
			if s == nil {
				continue
			}
			if cd, ok := s.Decl.(*parse.ClassDecl); ok && CollectionClasses[cd.Name.Name] {
				for _, n := range append(append([]parse.Node{}, cd.Public...), cd.Private...) {
					if fd, ok := n.(*parse.FunctionDecl); ok {
						out[fd] = true
					}
				}
			}
		}
	}
	return out
}

// typeSinkHandle is Panic's SinkHandle (§15.9.1): the Releasable handle
// `register` returns, released by brava_rt_panic_release_handle.
var typeSinkHandle = &TypeInfo{Kind: TkClass}

// UniverseSinkHandle is the type of what Panic.register returns.
func UniverseSinkHandle() *TypeInfo { return typeSinkHandle }

// UniverseSinkRecord is the universe's SinkResult or SinkOptions type
// (R-15-SINK-4, R-15-REG-2): the records a program builds for the panic
// machinery, counted objects like every group value (R-00-PERF-3); nil
// for another name.
// PanicCatalogueValueForm is the field-bearing TypeInfo of the §15.6
// catalogue group name's value form (#289 A1), or nil.
func PanicCatalogueValueForm(name string) *TypeInfo {
	return panicCatalogueValueForms()[name]
}

// IsSinkBudget: ti is the type of a sink budget field (SinkOptions.budget,
// SinkTimeout.budget): a Time Duration, stored as its count of
// microseconds.
func IsSinkBudget(ti *TypeInfo) bool { return ti != nil && ti == typeSinkBudget }

// IsSinkOutcome reports whether ti is Panic's compiler-declared SinkOutcome.
func IsSinkOutcome(ti *TypeInfo) bool { return ti == typeSinkOutcome }

func UniverseSinkRecord(name string) *TypeInfo {
	switch name {
	case "SinkResult":
		return typeSinkResult
	case "SinkOptions":
		return typeSinkOptions
	}
	return nil
}
