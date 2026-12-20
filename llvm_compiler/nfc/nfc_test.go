package nfc

// tables.go is generated from the Unicode normalisation data of the copy
// of golang.org/x/text/unicode/norm vendored in the Go toolchain
// (GOROOT/src/vendor/golang.org/x/text/unicode/norm, tables15.0.0.go):
// the generator copies that package into a scratch module, exports its
// recomposition map, and writes cccTable (norm.NFD properties),
// decompTable (norm.NFD.String of each code point) and compTable (each
// recomposition entry, its clipped 16-bit key widened by matching
// canonical decompositions). The generated Normalize was checked equal
// to norm.NFC on every code point and on 3M random sequences of
// combining marks, decomposables and Hangul jamo.

import "testing"

func TestIsNFC(t *testing.T) {
	cases := []struct {
		s    string
		want bool
	}{
		{"", true},
		{"disk full", true},
		{"caf\u00e9", true},
		{"cafe\u0301", false},           // decomposed e-acute
		{"\u212b", false},               // ANGSTROM SIGN is a singleton
		{"\u00c5", true},                // its NFC form
		{"\u1e69", true},                // s, dot below, dot above, composed
		{"s\u0307\u0323", false},        // marks out of canonical order
		{"\u1e63\u0307", false},         // composes further to U+1E69
		{"\uac00", true},                // Hangul syllable
		{"\u1100\u1161", false},         // its jamo
		{"\u2663", true},                // a glyph
		{"a\u0301\u0301", false},        // a-acute + acute
		{"\u00e1\u0301", true},          // no composite of a-acute and acute
		{"\u0344", false},               // COMBINING GREEK DIALYTIKA TONOS decomposes
		{"\U0001d15e", false},           // composition-excluded musical symbol
		{"\U00011099\U000110ba", false}, // Kaithi pair composes to U+1109A
	}
	for _, c := range cases {
		if got := IsNFC(c.s); got != c.want {
			t.Errorf("IsNFC(%+q) = %v, want %v (NFC %+q)", c.s, got, c.want, Normalize(c.s))
		}
	}
}

func TestNormalize(t *testing.T) {
	if got := Normalize("cafe\u0301"); got != "caf\u00e9" {
		t.Errorf("Normalize = %+q", got)
	}
	if got := Normalize("\u1100\u1161\u11a8"); got != "\uac01" {
		t.Errorf("Hangul LVT = %+q", got)
	}
}
