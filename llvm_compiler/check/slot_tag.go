package check

// The slot width of a List (finding #1540, R-03-STRING-4, R-17-LIST-14).
//
// Every List stores its elements in fixed-width slots; the width follows
// the element type, one rule for every element type. A type whose values
// are integers of a known range (a Byte, a Boolean, an enumeration's
// ordinal, a CodePoint, an exact range) takes the narrowest of 1, 2, 4
// bytes that holds its whole range; every other element (a Count, a Real,
// a reference, a box) takes the 8-byte word. A String is List(CodePoint),
// so its slots are 4 bytes, a List(Byte)'s 1 byte, and the List of a glyph
// subset of CodePoint takes the width of the subset's last code (an
// Ascii, List(AsciiChar), 1 byte: its n characters are n consecutive
// bytes, R-17-LIST-15).
//
// The width travels with the seq as a one-byte tag in the top byte of its
// capacity word (Runtime/sequences.brava): tag 0 is the 8-byte word, so a
// seq nobody tagged is the word layout; 1, 2, 3 are the 4, 2, 1-byte
// slots read as unsigned, 5, 6, 7 the same widths read as signed. The
// lowerer's descriptor records carry the tag of their List type
// (lower/store.go), a seq made from a record takes it from there, and the
// lowerer's inline slot reads and stores take it from the element type
// with this function.
const (
	SlotTagWord  = 0 // 8-byte slots
	SlotTagU32   = 1 // 4-byte, zero-extended
	SlotTagU16   = 2 // 2-byte, zero-extended
	SlotTagU8    = 3 // 1-byte, zero-extended
	SlotTagS32   = 5 // 4-byte, sign-extended
	SlotTagS16   = 6 // 2-byte, sign-extended
	SlotTagS8    = 7 // 1-byte, sign-extended
	SlotTagShift = 56
)

// SlotTag is the width tag of a List whose element type is elem.
func SlotTag(elem *TypeInfo) int {
	if elem == nil {
		return SlotTagWord
	}
	switch elem.Kind {
	case TkByte, TkBoolean:
		return SlotTagU8
	case TkChar:
		if elem.CharSubset {
			// A glyph subset of CodePoint (R-02-SUBSET-1: an AsciiChar, a
			// Digit) is a range of code points like any other: the
			// narrowest width holding its largest code (R-17-LIST-15).
			return charSubsetTag(elem)
		}
		return SlotTagU32
	case TkEnum:
		if len(elem.EnumNames) <= 256 {
			return SlotTagU8
		}
		return SlotTagU32
	case TkRange:
		if IsRangeValue(elem) || !elem.BoundsExact || IsWide(elem) || elem.WideHigh != nil ||
			elem.WordHigh != 0 || elem.HwBits != 0 || elem.Low > elem.High {
			return SlotTagWord
		}
		lo, hi := elem.Low, elem.High
		switch {
		case lo >= 0 && hi <= 0xFF:
			return SlotTagU8
		case lo >= 0 && hi <= 0xFFFF:
			return SlotTagU16
		case lo >= 0 && hi <= 0xFFFFFFFF:
			return SlotTagU32
		case lo >= -0x80 && hi <= 0x7F:
			return SlotTagS8
		case lo >= -0x8000 && hi <= 0x7FFF:
			return SlotTagS16
		case lo >= -0x80000000 && hi <= 0x7FFFFFFF:
			return SlotTagS32
		}
	}
	return SlotTagWord
}

// charSubsetTag is the width tag of a List whose element is a glyph subset
// of CodePoint: code points are never negative, so the unsigned widths 1, 2
// and 4 bytes by the subset's last code point (an AsciiChar, 0..127, is one
// byte). A subset whose bounds are not known takes the CodePoint width.
func charSubsetTag(elem *TypeInfo) int {
	lo, hi := elem.Low, elem.High
	switch {
	case lo < 0 || hi < lo:
		return SlotTagU32
	case hi <= 0xFF:
		return SlotTagU8
	case hi <= 0xFFFF:
		return SlotTagU16
	}
	return SlotTagU32
}

// SlotBytes is the width in bytes of a slot of the tag t.
func SlotBytes(t int) int {
	return 8 >> uint(t&3)
}

// SlotSigned reports whether the slots of the tag t read sign-extended.
func SlotSigned(t int) bool { return t >= 4 }
