package lower

import (
	"strconv"
	"strings"
	"testing"

	"bravac/check"
)

// TestSlotTagFootprint (finding #1540): the static data of a String is an
// array of 4-byte slots and its capacity word carries the text tag; a
// List of a narrow range or Byte is an array of that width; a List of
// Count keeps 8-byte words (tag 0).
func TestSlotTagFootprint(t *testing.T) {
	out := compileSource(t, `use Collections
use Io
type Small is 0..200
type Neg is -100..100

function main() require none ensure none is
    text: String = "abcdefgh"
    bytes: List(Byte) = List(Byte(1), Byte(2), Byte(3))
    smalls: List(Small) = List(Small(1), Small(2), Small(3))
    negs: List(Neg) = List(Neg(-1), Neg(2), Neg(3))
    words: List(Count) = List(Count(1), Count(2), Count(3))
    Io.print_line(f"{text} {count(bytes)} {count(smalls)} {count(negs)} {count(words)}")
end main
`)
	if !strings.Contains(out, "[8 x i32]") {
		t.Errorf("a String's static slots are 4 bytes ([8 x i32]):\n%s", out)
	}
	textCap := int64(8) | int64(check.SlotTagU32)<<check.SlotTagShift
	if !strings.Contains(out, "i64 "+strconv.FormatInt(textCap, 10)) {
		t.Errorf("a String's capacity word carries the text tag (%d):\n%s", textCap, out)
	}
}

// TestSlotTagGlyphSubset (R-17-LIST-15): the List of a glyph subset of
// CodePoint takes the narrowest unsigned slot holding the subset's last
// code, one rule with every other range; CodePoint itself keeps four bytes.
func TestSlotTagGlyphSubset(t *testing.T) {
	cases := []struct {
		name string
		high int64
		want int
	}{
		{"ascii", 127, check.SlotTagU8},
		{"latin1", 0xFF, check.SlotTagU8},
		{"one past latin1", 0x100, check.SlotTagU16},
		{"basic plane", 0xFFFF, check.SlotTagU16},
		{"one past the plane", 0x1_0000, check.SlotTagU32},
		{"every scalar", 0x10_FFFF, check.SlotTagU32},
	}
	for _, c := range cases {
		ti := &check.TypeInfo{Kind: check.TkChar, CharSubset: true, Low: 0, High: c.high}
		if got := check.SlotTag(ti); got != c.want {
			t.Errorf("%s: SlotTag = %d, want %d", c.name, got, c.want)
		}
	}
	if got := check.SlotTag(check.CodePointType()); got != check.SlotTagU32 {
		t.Errorf("CodePoint: SlotTag = %d, want %d (a String's slots)", got, check.SlotTagU32)
	}
}

// TestSlotTagGlyphSubsetFootprint (R-17-LIST-15): a literal typed as a List
// of a glyph subset is static data in one-byte slots, its header carries the
// byte tag; bound to a String it is copied into a String's slots, never
// aliased (a store of a wide code point into the one-byte List would drop its
// high bits).
func TestSlotTagGlyphSubsetFootprint(t *testing.T) {
	out := compileSource(t, `use Collections
use Io
type Letter is "a".."z"

function main() require none ensure none is
    word: List(Letter) = "hello"
    text: String = word
    Io.print_line(f"{count(word)} {text}")
end main
`)
	if !strings.Contains(out, "[5 x i8]") {
		t.Errorf("a List(Letter) literal's static slots are one byte ([5 x i8]):\n%s", out)
	}
	byteCap := int64(5) | int64(check.SlotTagU8)<<check.SlotTagShift
	if !strings.Contains(out, "i64 "+strconv.FormatInt(byteCap, 10)) {
		t.Errorf("a List(Letter) literal's capacity word carries the byte tag (%d):\n%s", byteCap, out)
	}
	if !strings.Contains(out, "@brava_rt_seq_extend(") {
		t.Errorf("the binding to a String copies the one-byte slots into a String's:\n%s", out)
	}
}
