package lower

import (
	"testing"

	"bravac/check"
)

// TestGlyphSpans checks the intervals member_of hands to glyph_set
// (finding #490): holes split an interval, CodePoint itself is the
// negated empty set, and surrogates never appear.
func TestGlyphSpans(t *testing.T) {
	cases := []struct {
		name string
		ti   *check.TypeInfo
		want string
		neg  bool
	}{
		{"CodePoint", &check.TypeInfo{Kind: check.TkChar}, "", true},
		{"Digit", &check.TypeInfo{Kind: check.TkChar, CharSubset: true, Low: '0', High: '9'}, "09", false},
		{"Consonant-ish", &check.TypeInfo{Kind: check.TkChar, CharSubset: true, Low: 'a', High: 'f',
			CharHoles: []int64{'e', 'a'}}, "bdff", false},
		{"surrogates", &check.TypeInfo{Kind: check.TkChar, CharSubset: true, Low: 0xD7FF, High: 0xE000},
			string([]rune{0xD7FF, 0xD7FF, 0xE000, 0xE000}), false},
	}
	for _, c := range cases {
		got, neg := glyphSpans(c.ti)
		if got != c.want || neg != c.neg {
			t.Errorf("%s: glyphSpans = %q, %v; want %q, %v", c.name, got, neg, c.want, c.neg)
		}
	}
}
