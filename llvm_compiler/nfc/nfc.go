// Package nfc decides whether text is in Unicode Normalisation Form C.
//
// The compiler is the gateway for source text (R-03-LITERAL-5): a string,
// format-string or glyph literal that is not in NFC is rejected with
// E_LITERAL_NFC. The judgement is made against the tables in tables.go,
// pinned at UnicodeVersion; they are generated (see tables.go's header),
// not hand-edited.
//
// The algorithm is the one of UAX #15: full canonical decomposition
// (Hangul syllables algorithmically), canonical ordering by combining
// class, then canonical composition; a string is in NFC when that round
// trip returns it unchanged.
package nfc

// Hangul syllable constants (Unicode §3.12).
const (
	sBase  = 0xAC00
	lBase  = 0x1100
	vBase  = 0x1161
	tBase  = 0x11A7
	lCount = 19
	vCount = 21
	tCount = 28
	nCount = vCount * tCount
	sCount = lCount * nCount
)

func ccc(r rune) uint8 { return cccTable[r] }

func decompose(r rune, out []rune) []rune {
	if r >= sBase && r < sBase+sCount {
		s := r - sBase
		out = append(out, lBase+s/nCount, vBase+(s%nCount)/tCount)
		if t := tBase + s%tCount; t != tBase {
			out = append(out, t)
		}
		return out
	}
	if d, ok := decompTable[r]; ok {
		return append(out, []rune(d)...)
	}
	return append(out, r)
}

func compose(a, b rune) (rune, bool) {
	if a >= lBase && a < lBase+lCount && b >= vBase && b < vBase+vCount {
		return sBase + ((a-lBase)*vCount+(b-vBase))*tCount, true
	}
	if a >= sBase && a < sBase+sCount && (a-sBase)%tCount == 0 && b > tBase && b < tBase+tCount {
		return a + (b - tBase), true
	}
	c, ok := compTable[pairKey(a, b)]
	return c, ok
}

func pairKey(a, b rune) uint64 { return uint64(a)<<21 | uint64(b) }

// Normalize returns the NFC form of s. Invalid UTF-8 bytes decode as
// U+FFFD, as in a Go range loop.
func Normalize(s string) string {
	var d []rune
	for _, r := range s {
		d = decompose(r, d)
	}
	// Canonical ordering: a stable sort of each run of non-starters by
	// combining class.
	for i := 1; i < len(d); i++ {
		for j := i; j > 0; j-- {
			cb, ca := ccc(d[j]), ccc(d[j-1])
			if cb == 0 || ca <= cb {
				break
			}
			d[j], d[j-1] = d[j-1], d[j]
		}
	}
	// Canonical composition.
	res := make([]rune, 0, len(d))
	starter := -1
	var prevCC uint8
	for _, c := range d {
		cc := ccc(c)
		if starter >= 0 {
			adjacent := len(res)-1 == starter
			if adjacent || (prevCC != 0 && prevCC < cc) {
				if comp, ok := compose(res[starter], c); ok {
					res[starter] = comp
					continue
				}
			}
		}
		if cc == 0 {
			starter = len(res)
		}
		prevCC = cc
		res = append(res, c)
	}
	return string(res)
}

// IsNFC reports whether s is in Normalisation Form C.
func IsNFC(s string) bool {
	ascii := true
	for i := 0; i < len(s); i++ {
		if s[i] >= 0x80 {
			ascii = false
			break
		}
	}
	return ascii || Normalize(s) == s
}
