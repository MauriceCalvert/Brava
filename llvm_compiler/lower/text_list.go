package lower

import "bravac/check"

// A String is a List(CodePoint) (R-03-STRING-4): the lowering has no
// String type, layout or operation of its own. check.AsList maps a
// String's type to List(CodePoint) wherever the lowering reads a type
// (builtinCollection, the holder walks, the descriptors); the helpers here
// are List rules, valid for every element type they name.

// seqByContent reports whether a Set element or Map key of type ti
// compares by content through the runtime's `_seq` kernels (seq_eq,
// seq_lt over the slots, Runtime/collections.brava): a List whose
// elements compare as the words in their slots (a String among them). A
// List of other elements keeps the identity kernels.
func seqByContent(ti *check.TypeInfo) bool {
	ti = check.AsList(ti)
	if ti == nil || ti.Kind != check.TkSequence {
		return false
	}
	return wordSlotElem(setElemType(ti))
}

// wordSlotElem reports whether an element of type et is stored as one
// signed word compared as it is: a code point, an integer of at most 64
// bits read signed, a Byte, an enumeration, a Boolean.
func wordSlotElem(et *check.TypeInfo) bool {
	if et == nil || isBoxedElem(et) || isOptElem(et) || check.IsWord(et) || check.IsWide(et) {
		return false
	}
	switch et.Kind {
	case check.TkChar, check.TkIntegral, check.TkCountable, check.TkRange, check.TkByte, check.TkEnum, check.TkBoolean:
		return true
	}
	return false
}

// byteListTI is List(Byte): the bytes of an encoding (`s.bytes()`).
var byteListTI = &check.TypeInfo{Kind: check.TkSequence, Elem: check.BuiltinTypes()["Byte"], Params: []*check.TypeInfo{check.BuiltinTypes()["Byte"]}}

// stringOpsText is the text of StringOps' line endings (R-03-CONTROL-2;
// NEWLINE is LF): static Strings, like every literal. The proof layer's
// translation reads the same table (check.StringOpsLineEndings).
var stringOpsText = check.StringOpsLineEndings

// libView is check.LibraryCollectionView as the lowering reads a type: a
// String is the List(CodePoint) it is.
func libView(ti *check.TypeInfo) *check.TypeInfo {
	return check.AsList(check.LibraryCollectionView(ti))
}
