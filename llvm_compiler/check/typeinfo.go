// Package check implements Pass 5 (type checking, purity, panic
// inference) of the Brava LLVM compiler. This file defines the TypeInfo
// representation that the resolver and type checker share. The full
// type-kind set is specified in llvm_compiler/06_type_checker.md.
package check

import (
	"fmt"
	"math/big"
	"sync"

	"bravac/parse"
)

// TypeKind classifies a TypeInfo. The numbering is stable across
// compiler versions; new kinds are appended at the end.
type TypeKind uint8

const (
	TkBad  TypeKind = iota // placeholder for unresolvable types
	TkUnit                 // no value (Unit / void)
	TkBoolean
	TkIntegral
	TkCountable
	TkReal
	TkChar
	TkString // retired (finding #1283): String is a TkSequence of CodePoint; never made
	TkByte
	TkRange      // subrange of an integer type
	TkEnum       // enumeration
	TkGroup      // record type (immutable struct)
	TkClass      // mutable class
	TkUnion      // tagged union
	TkSequence   // List(T)
	TkSet        // Set(T)
	TkCollection // Map(K, V)
	TkChannel    // Channel(T)
	TkRef        // @T
	TkFunc       // function type
	TkTypeParam  // unresolved type parameter
	TkContract   // contract / interface
	TkPackage    // package (namespace)
	TkDecimal    // exact decimal (i128)
	// TkResults is the several results of a function (§11.2.2) as one
	// value, Params the result types in order: the lowering's return
	// type for a function of several results (an aggregate, finding
	// #1092). No Brava type has this kind; the checker never makes one.
	TkResults
)

// TypeInfo is the runtime-visible description of a Brava type. Only
// structural fields live on TypeInfo. Nominal binding — the user-
// chosen name and its declaration site — lives on the Symbol that
// names this type (see check/scope.go::Symbol).
//
// TypeInfo values are identity-shared where possible: the universe
// scope holds one TypeInfo per built-in, and parameterised instantiations
// are cached on CheckResult. Structurally identical user-declared types
// may share a single *TypeInfo (one of the unblocks for omnibus
// Phase F2's structural cache key).
//
// Only the fields meaningful to a given Kind are populated; the rest are
// zero.
type TypeInfo struct {
	Kind      TypeKind
	ParamName string    // for TkTypeParam: substitution-position key
	Elem      *TypeInfo // for TkRef, TkSequence, TkSet, TkChannel
	Key       *TypeInfo // for TkCollection
	Value     *TypeInfo // for TkCollection
	Fields    []Field   // for TkGroup, TkClass
	// ContractNames is, for a TkClass, the names of every contract it
	// satisfies: its `is` list closed over composed contracts
	// (R-06-COMPOSE-1). Carried on the type so a consumer unit sees it
	// for a class from an imported package (finding #1282).
	ContractNames []string
	// DeclaresNoField marks a TkClass whose declaration names no field in
	// any zone; carried on the type so the lowerer reads it for a class
	// of an imported package (finding #1282).
	DeclaresNoField bool
	// ClassName is a TkClass's declared name: how a consumer unit's copy of an
	// imported class is matched to the package's own (finding #1282).
	ClassName string
	Cases     []UnionCase // for TkUnion
	EnumNames []string    // for TkEnum: variant names in ordinal order
	// EnumSubset marks a TkEnum that is a subset of another enumeration
	// (`type Weekday is Monday..Friday`, R-02-SUBSET-2, finding #417).
	// EnumNames is then the PARENT's full list (values share the parent's
	// ordinal space, so printing and comparison need no remapping) and
	// Low..High is the 0-based ordinal window the subset admits.
	EnumSubset bool
	// EnumComparable marks an enumeration declared `Comparable`
	// (R-02-ENUM-5, finding #431): only it has `<` and may be a Set
	// element or Map key. A subset shares its parent's flag.
	EnumComparable bool
	// EnumCyclic marks an enumeration declared `Cyclic` (R-02-CYCLIC-1,
	// #2635): its members form a circle; it is Modular and Cyclic
	// (R-02-MOD-8), has no order and is not Comparable. A subset shares
	// its parent's flag.
	EnumCyclic bool
	// EnumGlyphs is parallel to EnumNames: each variant's glyph, "" for a
	// glyph-less variant (R-02-GLYPH-1); nil when no variant has one.
	EnumGlyphs []string
	// EnumCodes is parallel to EnumNames for a `code` enumeration: each
	// member's number (R-02-CODE-1, -3); nil otherwise.
	EnumCodes []int64
	// CharSubset marks a TkChar that is a glyph subset of CodePoint
	// (`type Digit is "0".."9" except ...`, R-02-SUBSET-1): Low..High are
	// its first and last code points and CharHoles the excluded ones.
	CharSubset bool
	CharHoles  []int64
	//   (carries the names on the type so image() resolves them
	//   cross-package, where the declaring TypeDecl is not in cr — #197a)
	Params  []*TypeInfo // for TkFunc (parameter types), TkTypeParam (constraints)
	Returns []*TypeInfo // for TkFunc
	// The effects a TkFunc states (R-11-FNTYPE-1): FnImpure for
	// `impure`; FnPanicsAny for `panics any`; FnPanics the leaf names a
	// `panics A | B` list gives (payload types and resource-class
	// groups), FnPanicTypes the payload types among them, resolved.
	// All zero is the strictest type: pure and `panics none`.
	FnImpure     bool
	FnPanicsAny  bool
	FnPanics     []string
	FnPanicTypes []*TypeInfo
	Low          int64 // for TkRange
	High         int64 // for TkRange
	// BoundsExact marks a TkRange whose Low and High both evaluated at
	// resolve time; an unevaluated bound reads as 0 (finding #785 reads
	// only exact bounds for the static range check).
	BoundsExact bool
	// BoundedCap is the capacity of a bounded collection type
	// (BoundedList(T, 8) && co., §17.1.5, finding #530): a TkSequence,
	// TkSet, TkCollection or TkString holding at most BoundedCap
	// elements. Zero for every other type.
	BoundedCap int64
	// Parent is the declared base of a subtype with bounds
	// (`type PageIndex is Index 1..999`, R-02-SUBTYPE-1); nil otherwise.
	Parent *TypeInfo
	// Named marks a TkRange that is a declared integer range type
	// (`type Minute is 0..59`, a subtype with bounds, a Hardware
	// fixed-width integer). Named range types are nominal: two with
	// identical bounds are distinct (R-02-COUNT-8). An unnamed TkRange
	// (the type of a range value `1..n`) carries no such identity.
	Named bool

	// RawAddress marks the `@Byte` a compiler-private unit writes
	// (CheckResult.RuntimeUnit: the language runtime, RuntimeCollections):
	// there `@Byte` is the raw machine address of a heap value, a pointer
	// word whose null is NONE (the raw-memory carve-out of
	// inRuntimeUnit). Every other `@T` of a scalar T, a program's `@Byte`
	// included, is the inline option `{i1 present, T}`, so a present value
	// never aliases NONE (§8.1, finding #1005).
	RawAddress bool

	// For TkReal (IEEE float, `digits N a..b`): the declared
	// `T'first..T'last` bounds, evaluated to float64 at type-resolution
	// time. R-02-FLOAT-INF (finding #67 M2; was R-02-APPROX-INF) panics
	// RangeOverflow on any arithmetic result that is mathematically
	// ±∞ OR mathematically finite but outside this declared range.
	// HasRealBounds distinguishes "bounds populated" from "0.0..0.0"
	// since float64 zero is a valid bound. Also populated for TkDecimal
	// at resolve time so emitDeltaRangeCheck can scale the same float64
	// bounds into the i128 storage domain.
	RealLow       float64
	RealHigh      float64
	HasRealBounds bool

	// ExactLow / ExactHigh are the declared bounds of a delta or digits
	// type as exact rationals, read from the literal text (1.7e35 is
	// 170000000000000000000000000000000000, not the nearest binary64).
	// Nil when a bound is not a literal. RealLow/RealHigh stay the
	// binary64 reading used by the float checks; every decimal reading
	// (the i128 storage bounds, the prover's units) goes through
	// DecimalUnits so a decimal bound is exact (finding #1910).
	ExactLow, ExactHigh *big.Rat

	// For TkDecimal (delta D a..b): K is the digits-of-precision count,
	// equivalently the negative base-10 exponent of D. The runtime
	// storage is an i128 scaled by 10^K. Populated by the resolver from
	// the parser's synthesised K-as-IntLiteral. Post-2026-05 decimal/i128
	// M1.
	DecScale int

	// For TkReal (`digits N a..b`): the declared N, 0 when unknown (the
	// Hardware floats, the untyped literal singleton). N 1..6 is
	// binary32 (24-bit significand), 8..15 binary64 (53-bit); the
	// exact-conversion rules (R-02-CONV-7, R-02-FLOAT-CONV-2) read it.
	FloatDigits int

	// For the Hardware fixed-width integer types (Int8..Int64,
	// Uint8..Uint64 — §17.21): the logical bit width (8/16/32/64) and
	// signedness. Zero HwBits means "not a Hardware fixed-width int".
	// The lowerer reads these so Hardware bitwise / shift / rotate /
	// single-bit / count / wrap ops operate at the correct native width
	// instead of defaulting to i64 (finding #200). Universe-registered
	// per type in universe.go; not set for any user type.
	HwBits   int
	HwSigned bool

	// For an unsigned 64-bit word range (IsWord: an integer range `a..b`
	// with 0 <= a and 2**63 <= b <= 2**64 - 1, such as Bits.Word64 —
	// finding #506): the declared bounds, exactly. Such a
	// range does not fit the signed int64 Low/High a TkRange carries; its
	// values are stored as the unsigned 64-bit word (every i64 bit pattern
	// reads as 0..2**64-1). The kind is TkIntegral with HwBits 64 and
	// HwSigned false, so the 64-bit bit operations apply; ordering,
	// printing, conversion and arithmetic read the value unsigned, exactly
	// (R-02-INT_RANGE-3: arithmetic on it is evaluated at 128 bits).
	WordLow, WordHigh uint64

	// For a wide range (IsWide: an integer range `a..b` whose bounds fit
	// neither int64 nor the unsigned 64-bit word but fit the signed
	// 128-bit word, such as `0 .. 2 ** 64` — finding #514): the declared
	// bounds, exactly. Its values are stored as the signed 128-bit word
	// (i128) in every slot: locals, parameters, results, fields,
	// collection elements and `@T` boxes. The kind is TkIntegral with
	// HwBits 128 and HwSigned true; a range inside 0 .. 2 ** 128 - 1
	// whose upper bound passes the signed word has HwSigned false and
	// its i128 reads unsigned (IsWideUnsigned, finding #722).
	WideLow, WideHigh *big.Int
	// Courier marks wideIntegral, the 128-bit storage of an `Integral`
	// parameter (integral_courier.go): it reads and is named `Integral`.
	Courier bool

	// Callback is the declaration of a callback type (§16.4): a TkChannel
	// whose Elem is the value the bridge delivers (a push or
	// request-response callback's first parameter, a pull callback's
	// result). nil for an ordinary channel.
	Callback *parse.CallbackDecl
	// CallbackParams are a callback's C parameter types, in order.
	CallbackParams []*TypeInfo
	// CallbackResult is a callback's declared result type (pull and
	// request-response callbacks), nil for a push callback.
	CallbackResult *TypeInfo

	// Layout is the explicit layout declared for this type (§16.11,
	// R-16-LAYOUT-1; finding #570), nil when the type uses its default
	// layout (R-16-LAYOUT-7). It travels with the TypeInfo so a consumer
	// of the declaring package lowers decode / encode by it.
	Layout *parse.LayoutDecl

	// GenericName is the name a generic instance was written with
	// (`Channel` for `Channel(Voltage)`): the instance is a clone with no
	// symbol of its own, and its base may live in another package's
	// CheckResult (finding #438).
	GenericName string
	// InstanceOf is the generic base an instance was made from, kept on
	// the instance so a consumer finds the base of an instance another
	// package's CheckResult made (`Parse.map` returns a Parser(R) built
	// in Parse, finding #527).
	InstanceOf *TypeInfo

	// Unit is the unit of a numeric type's values (§2.14, R-02-UNIT-4):
	// the unit its `unit` clause names, the unit of its scale for a type
	// of points, its base's for a subtype (a subtype's TypeInfo is a copy
	// of its base's, or the base itself). nil is the unit one: a type
	// declared without the clause, Integral and Byte among them
	// (UnitOfType). A unit has no run-time representation
	// (R-02-UNIT-11): no layout, lowering or proof reads it, so two types
	// that differ in their unit alone are stored alike.
	Unit *Unit
	// Scale is the scale of a type of points (`scale S`, R-02-SCALE-2);
	// nil for a type of amounts and for plain numbers.
	Scale *Scale

	// HardwareName names the Hardware member type this is (`Uint32`,
	// `Pointer`, `Raw`, ...), "" for every other type. Set on the
	// universe's Hardware types so a gateway signature read from another
	// package's CheckResult is still recognised (R-16-HWTYPE-2).
	HardwareName string
}

// IsWord reports whether ti is an integer range stored as the unsigned
// 64-bit word (see TypeInfo.WordLow): its i64 storage reads unsigned and
// its arithmetic is exact. Hardware.Uint64 shares the storage but not
// the semantics — its arithmetic is modular (R-17-HW-3) — and is not a
// word range (it carries no WordHigh).
func IsWord(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkIntegral && ti.HwBits == 64 && !ti.HwSigned && ti.WordHigh != 0
}

// IsWide reports whether ti is an integer range stored as the signed
// 128-bit word (see TypeInfo.WideLow).
func IsWide(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkIntegral && ti.HwBits == 128 && ti.WideHigh != nil
}

// IsWideUnsigned reports whether ti is a wide range past the signed
// 128-bit word, inside the unsigned one (`0 .. 2 ** 128 - 1`, finding
// #722): its i128 storage reads unsigned.
func IsWideUnsigned(ti *TypeInfo) bool {
	return IsWide(ti) && !ti.HwSigned
}

// WideBounds returns the declared bounds of a wide range.
func WideBounds(ti *TypeInfo) (lo, hi *big.Int) {
	return ti.WideLow, ti.WideHigh
}

// IsFixedHardwareInteger reports whether the type has a fixed Hardware
// integer width supported by the signed and unsigned word operations.
func IsFixedHardwareInteger(ti *TypeInfo) bool {
	return ti != nil && (ti.Kind == TkRange && ti.HardwareName != "" && ti.HwBits > 0 && ti.HwBits <= 64 ||
		ti.Kind == TkIntegral && ti.HardwareName == "Uint64" && ti.HwBits == 64)
}

// ExactBounds returns the declared bounds of a word or wide range, exactly,
// or ok = false for any other type.
func ExactBounds(ti *TypeInfo) (lo, hi *big.Int, ok bool) {
	switch {
	case IsWord(ti):
		return new(big.Int).SetUint64(ti.WordLow), new(big.Int).SetUint64(ti.WordHigh), true
	case IsWide(ti):
		return new(big.Int).Set(ti.WideLow), new(big.Int).Set(ti.WideHigh), true
	}
	return nil, nil, false
}

// IntegerRangeBits returns the representation width of a bounded integer
// type (R-02-ATTR-13). A signed range needs enough bits for both endpoints
// and one sign bit. For a negative endpoint, ^lo is the magnitude below
// the sign bit, including when lo is exactly a negative power of two.
func IntegerRangeBits(lo, hi *big.Int) int {
	if lo.Sign() >= 0 {
		return max(1, hi.BitLen())
	}
	width := new(big.Int).Not(lo).BitLen()
	if hi.Sign() >= 0 {
		width = max(width, hi.BitLen())
	}
	return width + 1
}

// WordBounds returns the declared bounds of a word range.
func WordBounds(ti *TypeInfo) (lo, hi uint64) {
	return ti.WordLow, ti.WordHigh
}

// IsApproximate reports whether ti is a NAMED IEEE-float real type
// — a `digits N a..b` declaration or a hardware-flavour Float32 /
// Float64. The bare `Real` / `Real32` / `Real64` typeReal singleton
// is excluded by pointer equality so untyped float literals and
// generic real-typed parameters keep flowing across the FP rules
// (rule_approx_equality, rule_range_discrete, rule_approx_conversion,
// ...) without firing them. Post-2026-05 TkExact→TkDecimal coherence
// sweep (finding #68): the kind plus typeReal-pointer exclusion
// replaces the legacy Approximate bool flag.
func IsApproximate(ti *TypeInfo) bool {
	return ti != nil && ti != typeReal && ti.Kind == TkReal
}

// IsSingle reports whether ti is a `digits 1..6` type, Hardware.Float32
// among them: its values are IEEE binary32 (R-02-FLOAT-1). The backend
// holds them in a double register or slot, every one exactly a binary32
// value: each result is rounded to binary32 where it is produced
// (finding #606).
func IsSingle(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkReal && ti.FloatDigits >= 1 && ti.FloatDigits <= 6
}

// IsExact reports whether ti is an Ada-style fixed-point exact-decimal
// type (TkDecimal — `delta D a..b`). Post-2026-05 TkExact→TkDecimal
// coherence sweep (finding #68): the kind is the source of truth; the
// legacy `TypeInfo.Exact` bool is gone.
func IsExact(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkDecimal
}

// DisplayName returns a human-readable name for ti, suitable for
// diagnostic messages and IR-time lookups keyed by user-visible type
// names. Lookup precedence:
//
//  1. Universe singleton match (pointer-equal against any value
//     returned by BuiltinTypes()) → the canonical builtin name.
//  2. User-type bound via Symbol → the Symbol's Name.
//  3. Structural fallback by Kind → "@T", "List", "<bad>", etc.
//
// After brief 06f Stage 7 retires TypeInfo.Name, DisplayName is the
// sole non-test entry point for display-name access.
func DisplayName(cr *CheckResult, ti *TypeInfo) string {
	name, _ := displayNameOf(cr, ti, true)
	return name
}

// DisplayNameDeclared is DisplayName for a name that identifies the type: a
// symbol that merely holds a value of ti (a variable, parameter, field or
// constant declared with its TypeInfo) does not name it. bound reports that
// such a symbol exists and DisplayName would have answered its name; name is
// then the structural one.
func DisplayNameDeclared(cr *CheckResult, ti *TypeInfo) (name string, bound bool) {
	return displayNameOf(cr, ti, false)
}

// displayNameOf is DisplayName; byBinding says whether the name of a symbol that
// only holds a value of ti may name it.
func displayNameOf(cr *CheckResult, ti *TypeInfo, byBinding bool) (string, bool) {
	if ti == nil {
		return "<nil>", false
	}
	if name, ok := BuiltinTypeName(ti); ok {
		return name, false
	}
	if IsText(ti) {
		// Core's name for List(CodePoint) (R-03-STRING-4 item 1)
		if ti.BoundedCap > 0 {
			return fmt.Sprintf("BoundedString(%d)", ti.BoundedCap), false
		}
		return "String", false
	}
	if ti.Courier {
		return "Integral", false
	}
	bound := false
	if cr != nil {
		sym, holder := cr.symbolsForType(ti)
		held := sym == nil
		if held {
			sym = holder
		}
		if sym != nil && sym.Name != "" {
			if !held || byBinding {
				return sym.Name, false
			}
			bound = true
		}
	}
	if IsRangeValue(ti) {
		return "Range(" + DisplayName(cr, ti.Elem) + ")", bound
	}
	if ti.HardwareName != "" {
		return "Hardware." + ti.HardwareName, bound
	}
	return kindDisplayName(ti), bound
}

// kindDisplayName produces a structural fallback rendering for a
// TypeInfo whose name cannot be recovered from a Symbol. Used by
// DisplayName and by diagnostic helpers that need a stable label
// without consulting the CheckResult.
func kindDisplayName(ti *TypeInfo) string {
	if ti == nil {
		return "<nil>"
	}
	switch ti.Kind {
	case TkBad:
		return "<bad>"
	case TkUnit:
		return "Unit"
	case TkBoolean:
		return "Boolean"
	case TkIntegral:
		return "Integer"
	case TkCountable:
		return "Countable"
	case TkReal:
		return "digits" // IEEE float — Ada-style `digits N a..b`
	case TkChar:
		return "CodePoint"
	case TkByte:
		return "Byte"
	case TkRange:
		return fmt.Sprintf("<TkRange:%d..%d>", ti.Low, ti.High)
	case TkEnum:
		return "enum"
	case TkGroup:
		return "group"
	case TkClass:
		return "class"
	case TkUnion:
		return "union"
	case TkSequence:
		if IsText(ti) {
			return "String"
		}
		return "List"
	case TkSet:
		return "Set"
	case TkCollection:
		return "Map"
	case TkChannel:
		return "Channel"
	case TkRef:
		return "@" + kindDisplayName(ti.Elem)
	case TkFunc:
		return "function"
	case TkTypeParam:
		if ti.ParamName != "" {
			return ti.ParamName
		}
		return "<typeparam>"
	case TkContract:
		return "contract"
	case TkPackage:
		return "package"
	case TkDecimal:
		return "delta"
	}
	return "<type>"
}

// Field describes one member of a group or class.
type Field struct {
	Name string
	Type *TypeInfo
}

// UnionCase describes one alternative of a union type. In a variant
// list (R-05-INLINE-1) it is a new variant: Name is the variant name and
// Fields its payload. In a union of existing types (R-05-SYNTAX-1)
// Member is set, Type is the member type and Name its declared name;
// the member's value is the whole payload.
type UnionCase struct {
	Name   string
	Fields []Field
	Member bool
	Type   *TypeInfo
}

// IsMemberUnion reports whether ti is a union of existing types
// (`A | B`, R-05-SYNTAX-1) rather than a variant list.
func (ti *TypeInfo) IsMemberUnion() bool {
	if ti == nil || ti.Kind != TkUnion || len(ti.Cases) == 0 {
		return false
	}
	for _, uc := range ti.Cases {
		if !uc.Member {
			return false
		}
	}
	return true
}

// BadType is a singleton used whenever type resolution cannot produce a
// real TypeInfo. Downstream passes should treat a TkBad encounter as
// "already reported" and avoid emitting secondary diagnostics. Display
// renders as "<bad>" via DisplayName / kindDisplayName.
var BadType = &TypeInfo{Kind: TkBad}

// instantiate substitutes generic type arguments into a parameterised
// base type and returns the resulting concrete TypeInfo. Instances
// are cached on the CheckResult so `List(Integer)` referred to
// twice in a file resolves to the same *TypeInfo.
//
// Substitution walks the base's fields, union cases, and function
// parameter/return types, replacing TkTypeParam nodes by name with
// the matching arg. Names that do not correspond to a declared
// parameter are passed through unchanged.
//
// The function is a no-op when args is empty (non-parameterised
// references fall through untouched) and when the base is BadType.
func instantiate(cr *CheckResult, base *TypeInfo, args []*TypeInfo) *TypeInfo {
	return instantiateNames(cr, base, args, nil)
}

// instantiateNames is instantiate with the base's type-parameter names
// supplied by the caller when cr cannot find its declaration (a generic
// imported from another package); nil names fall back to paramNames.
func instantiateNames(cr *CheckResult, base *TypeInfo, args []*TypeInfo, names []string) *TypeInfo {
	if base == nil || base.Kind == TkBad || len(args) == 0 {
		return base
	}
	// Cache key: a canonical string over argument names.
	key := argKey(args)
	if cr != nil {
		if inner, ok := cr.Instances[base]; ok {
			if ti, ok := inner[key]; ok {
				return ti
			}
		}
	}
	// Build a parameter-name → argument map. The base's declaration
	// is consulted for the parameter names when available; otherwise
	// we fall back to positional keys T1, T2, ... which no source
	// will ever reference (harmless).
	if names == nil {
		names = paramNames(cr, base)
	}
	subst := make(map[string]*TypeInfo, len(args))
	for i, a := range args {
		if i < len(names) {
			subst[names[i]] = a
		}
	}
	// Substitute.
	clone := cloneTypeInfo(base)
	clone.Params = args
	clone.InstanceOf = base
	// Cache before the fields are substituted: a recursive generic group's
	// own instance, met among its fields (`left: @Tree(T)`), is then this
	// clone, the cycle mapped to a cycle (finding #998).
	if cr != nil {
		if cr.Instances[base] == nil {
			cr.Instances[base] = make(map[string]*TypeInfo)
		}
		cr.Instances[base][key] = clone
	}
	substituteFields(clone, subst)
	if cr != nil {
		c := &checker{cr: cr}
		for i := range clone.Fields {
			clone.Fields[i].Type = c.substInstanceFieldType(clone.Fields[i].Type, subst)
		}
		for i := range clone.Cases {
			uc := &clone.Cases[i]
			for j := range uc.Fields {
				uc.Fields[j].Type = c.substInstanceFieldType(uc.Fields[j].Type, subst)
			}
		}
	}
	return clone
}

// substInstanceFieldType substitutes the parameters of subst inside a
// field type that is a generic group, class or union instance, or an
// optional of one (`@Tree(T)`): the instance is re-instantiated over the
// substituted arguments. Other shapes are returned as they are.
func (c *checker) substInstanceFieldType(t *TypeInfo, subst map[string]*TypeInfo) *TypeInfo {
	if t == nil {
		return t
	}
	switch t.Kind {
	case TkRef:
		e := c.substInstanceFieldType(t.Elem, subst)
		if e == t.Elem {
			return t
		}
		if t.RawAddress {
			return &TypeInfo{Kind: TkRef, Elem: e, RawAddress: true}
		}
		return OptionalOf(e)
	case TkGroup, TkClass, TkUnion:
		if len(t.Params) > 0 && mentionsTypeParam(t) {
			return c.substituteInstanceDepth(t, subst, 0)
		}
	case TkSequence, TkSet, TkCollection:
		// a collection of instances (`kids: List(Tree(T))`) or of the
		// parameter (`items: List(T)`): its element, key and value types
		// substituted, deep (finding #998)
		if mentionsTypeParam(t) {
			return c.substituteInstanceDepth(t, subst, 0)
		}
	}
	return t
}

// paramNames extracts the declared type parameter names of a base
// generic type. Groups and classes store their type parameters on
// the AST node, reached through the type's owning Symbol.
func paramNames(cr *CheckResult, base *TypeInfo) []string {
	if base == nil {
		return nil
	}
	if cr != nil {
		switch d := cr.DeclForType(base).(type) {
		case *parse.GroupDecl:
			if len(d.Params) == 0 {
				break // a group nested in a generic class: the class's parameters (below)
			}
			out := make([]string, len(d.Params))
			for i, p := range d.Params {
				out[i] = p.Name.Name
			}
			return out
		case *parse.ClassDecl:
			out := make([]string, len(d.Params))
			for i, p := range d.Params {
				out[i] = p.Name.Name
			}
			return out
		}
	}
	// Built-in generics (e.g. Result(T, E)) have no AST Decl; they carry
	// their type parameters directly as TkTypeParam entries in Params, so
	// instantiate can substitute by name. Finding #229.
	var out []string
	for _, p := range base.Params {
		if p != nil && p.Kind == TkTypeParam && p.ParamName != "" {
			out = append(out, p.ParamName)
		}
	}
	return out
}

// cloneTypeInfo returns a shallow copy of ti so instantiate can
// modify fields without affecting the base. The Decl pointer is
// shared: multiple instances of the same base all trace back to
// one declaration site.
func cloneTypeInfo(ti *TypeInfo) *TypeInfo {
	out := *ti
	if ti.Fields != nil {
		out.Fields = make([]Field, len(ti.Fields))
		copy(out.Fields, ti.Fields)
	}
	if ti.Cases != nil {
		out.Cases = make([]UnionCase, len(ti.Cases))
		for i, uc := range ti.Cases {
			nc := UnionCase{Name: uc.Name, Member: uc.Member, Type: uc.Type}
			nc.Fields = make([]Field, len(uc.Fields))
			copy(nc.Fields, uc.Fields)
			out.Cases[i] = nc
		}
	}
	return &out
}

// substituteFields rewrites every TkTypeParam reference inside the
// fields and union cases of ti using the provided parameter→arg map.
func substituteFields(ti *TypeInfo, subst map[string]*TypeInfo) {
	for i, f := range ti.Fields {
		ti.Fields[i].Type = substituteType(f.Type, subst)
	}
	for i := range ti.Cases {
		uc := &ti.Cases[i]
		if uc.Type != nil {
			uc.Type = substituteType(uc.Type, subst)
		}
		for j := range uc.Fields {
			uc.Fields[j].Type = substituteType(uc.Fields[j].Type, subst)
		}
	}
}

// substituteType returns ti with any TkTypeParam node replaced by
// the matching arg. References (`@T`) are rebuilt so the Elem
// substitution propagates.
func substituteType(ti *TypeInfo, subst map[string]*TypeInfo) *TypeInfo {
	if ti == nil {
		return nil
	}
	if ti.Kind == TkTypeParam {
		if r, ok := subst[ti.ParamName]; ok {
			return r
		}
		return ti
	}
	if ti.Kind == TkRef {
		e := substituteType(ti.Elem, subst)
		if e != nil && e.Kind == TkRef {
			return e // `@T` with T optional is T (R-08-MAP_OPT-1)
		}
		return &TypeInfo{Kind: TkRef, Elem: e, RawAddress: ti.RawAddress}
	}
	return ti
}

// OptionalOf returns `@e`: the optional of e, or e itself when e is
// already optional. Brava has no nested optionality (R-08-MAP_OPT-1):
// `@T` with T optional is T, so `get` of a `Map(K, @V)` is `@V` and
// `first_or` of a `List(@T)` is `@T` — NONE for an absent key or an
// empty sequence and for a present NONE alike. A written `@@T` is
// E_TYPE (resolveTypeExpr).
func OptionalOf(e *TypeInfo) *TypeInfo {
	if e != nil && e.Kind == TkRef {
		return e
	}
	return &TypeInfo{Kind: TkRef, Elem: e}
}

// argKey produces a canonical string key for a slice of type args.
// Type-param args are keyed by their ParamName (the substitution-
// position identifier); all other args are keyed by *TypeInfo pointer
// so structurally distinct user types receive distinct cache slots
// even when their Kind is identical.
func argKey(args []*TypeInfo) string {
	var b []byte
	for i, a := range args {
		if i > 0 {
			b = append(b, ',')
		}
		if a == nil {
			b = append(b, '?')
			continue
		}
		if a.Kind == TkTypeParam && a.ParamName != "" {
			// Keyed by node too: each signature's `T` is its own node,
			// which monomorphisation overwrites per instance (lower/
			// generic_inst.go); one shared `Box(T)` instance would tie
			// the T of every function that mentions Box(T) together
			// (finding #526).
			b = append(b, fmt.Sprintf("%s@%p", a.ParamName, a)...)
		} else {
			b = append(b, fmt.Sprintf("%p", a)...)
		}
	}
	return string(b)
}

// IsSingleRealLiteral reports whether a real literal takes a binary32 context.
func (cr *CheckResult) IsSingleRealLiteral(lit *parse.RealLiteral) bool {
	return cr.SingleLits[lit] || IsSingle(cr.TypeOf[lit])
}

// markSingleLiterals records the literal leaves and literal arithmetic bound
// to a binary32 (digits 1..6) slot, directly or through an optional type.
func (c *checker) markSingleLiterals(e parse.Expr, to *TypeInfo) {
	if to != nil && to.Kind == TkRef {
		to = to.Elem
	}
	if !IsSingle(to) || e == nil {
		return
	}
	var walk func(e parse.Expr) bool
	walk = func(e parse.Expr) bool {
		switch x := e.(type) {
		case *parse.RealLiteral, *parse.IntLiteral:
			c.cr.SingleLits[e] = true
			return true
		case *parse.UnaryExpr:
			if walk(x.X) {
				c.cr.SingleLits[e] = true
				return true
			}
		case *parse.BinaryExpr:
			l, r := walk(x.Left), walk(x.Right)
			if l && r {
				c.cr.SingleLits[e] = true
				return true
			}
		}
		return false
	}
	if walk(e) {
		c.foldSingleLiteralArithmetic(e)
	}
}

// CodePointType is CodePoint's TypeInfo, the element of every String.
func CodePointType() *TypeInfo { return typeChar }

// stringLists caches the List(CodePoint) of each bounded capacity.
var stringLists sync.Map // int64 -> *TypeInfo

// StringType is the type Core names String: List(CodePoint)
// (R-03-STRING-1/-4). BoundedString(N) is BoundedList(CodePoint, N).
func StringType() *TypeInfo { return typeString }

// boundedStringType is BoundedList(CodePoint, capacity), one instance per
// capacity.
func boundedStringType(capacity int64) *TypeInfo {
	if capacity == 0 {
		return typeString
	}
	if t, ok := stringLists.Load(capacity); ok {
		return t.(*TypeInfo)
	}
	t := &TypeInfo{Kind: TkSequence, Elem: typeChar, Params: []*TypeInfo{typeChar}, BoundedCap: capacity}
	got, _ := stringLists.LoadOrStore(capacity, t)
	return got.(*TypeInfo)
}

// IsText reports whether ti is List(CodePoint), the type Core names
// String (R-03-STRING-1): a TkSequence whose element is CodePoint itself
// (not a glyph subset of it). There is one such type; the checker keys on
// it only for the text-specific forms R-03-STRING-4 lists (the literal
// forms and their reading, f-strings) — every other rule is List's.
func IsText(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkSequence {
		return false
	}
	el := seqElementType(ti)
	return el != nil && el.Kind == TkChar && !el.CharSubset
}

// AsList is the type a compiler lowers a value of type ti as. A String is
// List(CodePoint) in the checker too (finding #1283), so it is itself; a
// collection Collections' own declarations spell with the library's
// `class List(T)` / `Set(T)` / `Map(K, V)` (inside List's Brava-bodied
// operations, §17.1.1) is the built-in collection it names (R-17-COLL-3:
// one entity), its element included; List(CodePoint) is String's one type.
// A fresh value each call: inside a generic instance the type-parameter
// nodes are temporarily concrete, so nothing here is cached.
func AsList(ti *TypeInfo) *TypeInfo {
	return asList(ti, 0)
}

func asList(ti *TypeInfo, depth int) *TypeInfo {
	if ti == nil || depth > 8 {
		return ti
	}
	if ti.Kind == TkClass {
		v := LibraryCollectionView(ti)
		if v == ti {
			return ti
		}
		switch v.Kind {
		case TkSequence, TkSet:
			el := asList(v.Elem, depth+1)
			if v.Kind == TkSequence && el != nil && el.Kind == TkChar && !el.CharSubset && ti.BoundedCap == 0 {
				return typeString
			}
			v.Elem = el
			v.Params = []*TypeInfo{el}
		case TkCollection:
			if len(ti.Params) >= 2 {
				v.Elem = nil
				v.Key, v.Value = asList(ti.Params[0], depth+1), asList(ti.Params[1], depth+1)
				v.Params = []*TypeInfo{v.Key, v.Value}
			}
		}
		v.BoundedCap = ti.BoundedCap
		return v
	}
	if ti.Kind == TkSequence || ti.Kind == TkSet {
		el := seqElementType(ti)
		if el != nil && el.Kind == TkClass {
			if nel := asList(el, depth+1); nel != el {
				out := *ti
				out.Elem = nel
				out.Params = []*TypeInfo{nel}
				return &out
			}
		}
	}
	return ti
}

// IsList reports whether ti is lowered as a List: a TkSequence, or a
// String (AsList).
func IsList(ti *TypeInfo) bool {
	return ti != nil && ti.Kind == TkSequence
}

// BoundsUnresolved reports a TkRange whose bounds the checker could not
// fold: Low and High both read 0 and BoundsExact is unset. A declared
// `0..0` has BoundsExact set and is a genuine singleton (finding #1292).
func (ti *TypeInfo) BoundsUnresolved() bool {
	return ti.Low == 0 && ti.High == 0 && !ti.BoundsExact
}
