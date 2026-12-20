package ir

import (
	"strings"

	"bravac/check"
)

// LLVMType returns the LLVM IR type string for a Brava TypeInfo. The
// mapping is intentionally simple for the first cut:
//
//	Boolean                   → i1
//	Byte                      → i8
//	Char                      → i64
//	Integral, Countable       → i64  (plain bounded; overflow panics — see compiler_notes_06 §1)
//	Range (subrange)          → i64  (computation width; storage may be narrower)
//	Real                      → double
//	String, @T, Group, Class,
//	  Union, collections,
//	  Channel, Func, Contract → ptr
//	anything else             → ptr
func LLVMType(t *check.TypeInfo) string {
	if t == nil {
		return "ptr"
	}
	if check.IsRangeValue(t) {
		return RangeRep(t.Elem)
	}
	switch t.Kind {
	case check.TkBoolean:
		return "i1"
	case check.TkByte:
		return "i8"
	case check.TkChar:
		return "i64"
	case check.TkEnum:
		return EnumStorage(len(t.EnumNames))
	case check.TkIntegral, check.TkCountable, check.TkRange:
		if check.IsWide(t) {
			return "i128" // a range past the 64-bit word (finding #514)
		}
		return "i64"
	case check.TkDecimal:
		return "i128"
	case check.TkResults:
		// several results returned as one aggregate, each in its own
		// representation (finding #1092: no heap pack)
		parts := make([]string, len(t.Params))
		for i, p := range t.Params {
			parts[i] = LLVMType(p)
		}
		return "{" + strings.Join(parts, ", ") + "}"
	case check.TkReal:
		return "double"
	case check.TkUnit:
		return "void"
	case check.TkRef:
		if t.Elem != nil && t.Elem.Kind == check.TkRef {
			// `@T` with T optional (a generic instance's type
			// parameter bound to `@U`) is T: no nested optionality
			// (R-08-MAP_OPT-1).
			return LLVMType(t.Elem)
		}
		if t.Elem != nil && isScalarKind(t.Elem.Kind) && !t.RawAddress {
			return "{i1, " + LLVMType(t.Elem) + "}"
		}
		return "ptr"
	case check.TkString, check.TkGroup, check.TkClass,
		check.TkUnion, check.TkSequence, check.TkSet, check.TkCollection,
		check.TkChannel, check.TkFunc, check.TkContract:
		return "ptr"
	}
	return "ptr"
}

// EnumStorage is the storage of a value of an enumeration of n members,
// its 0-based ordinal: one byte up to 256 members, 32 bits beyond. The
// language bounds an enumeration's size only by the Unicode scalar
// values a `code` enumeration may number (§2.5.2), which 32 bits hold.
func EnumStorage(n int) string {
	if n <= 256 {
		return "i8"
	}
	return "i32"
}

// isScalarKind reports whether k is a scalar (non-pointer) type kind.
// Used by TkRef to decide inline {i1, T} vs heap-allocated ptr.
func isScalarKind(k check.TypeKind) bool {
	switch k {
	case check.TkBoolean, check.TkChar, check.TkEnum, check.TkByte,
		check.TkRange, check.TkIntegral, check.TkCountable,
		check.TkReal, check.TkDecimal:
		// TkReal (`@digits`): the inline `{i1, double}` box keeps the
		// real's bit pattern in the payload and the present/absent state
		// in the flag. Without it `@digits` fell through to the ptr-based
		// optional, which `inttoptr`-ed the `fptosi`-truncated double —
		// invalid IR plus a present 0.0 colliding with null/NONE (#286).
		//
		// TkDecimal (`@delta`, i128): same treatment — the ptr form read
		// the delta as a raw double, fptosi'd it into the pointer (a
		// present 0.10 collided with NONE) and icmp'd a float (finding
		// #320). The inline `{i1, i128}` box carries the scaled value.
		//
		// TkByte (`@Byte`): the same box (finding #1005: as a pointer word
		// a present 0 was null, i.e. NONE). Only a compiler-private unit's
		// `@Byte` is the raw address the ptr form carries
		// (TypeInfo.RawAddress, tested by LLVMType).
		return true
	}
	return false
}

// RangeRep is the run-time representation of a `Range(T)` value (§9.5,
// R-09-RANGE-1; finding #1075): its two bounds, low then high, each as
// the 64-bit word of T's storage reading (an enumeration's ordinal, a
// code point, an integer, an unsigned word's bit pattern), or as the
// 128-bit word for a wide range T. It is a value like a scalar: copied,
// passed, returned and stored inline, and boxed where it crosses a
// pointer-word slot (a collection element, an erased generic slot).
func RangeRep(elem *check.TypeInfo) string {
	if check.IsWide(elem) {
		return RangeRepWide
	}
	return RangeRep64
}

// The two Range representations.
const (
	RangeRep64   = "{i64, i64}"
	RangeRepWide = "{i128, i128}"
)

// IsRangeRep reports whether ty is a Range representation.
func IsRangeRep(ty string) bool {
	return ty == RangeRep64 || ty == RangeRepWide
}

// RangeBoundTy is the LLVM type of each bound of the representation ty.
func RangeBoundTy(ty string) string {
	if ty == RangeRepWide {
		return "i128"
	}
	return "i64"
}
