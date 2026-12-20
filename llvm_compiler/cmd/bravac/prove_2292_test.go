package main

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestFixProve2292: the checker and proof-layer findings #2292, #2293 and
// #2295, each a whole program checked and proven against the stdlib.
//   - #2292: StringOps' CRLF and NEWLINE, bare or qualified, are the
//     literal text the lowering folds them to, so `split(s, CRLF)`'s
//     non-empty separator is proven (R-03-CONTROL-2).
//   - #2293: a slice range empty whatever the values (`4..1`, or two typed
//     ends whose ranges do not meet) is the empty result and needs no
//     bounds (R-09-IDX-12); a range that may be non-empty keeps its
//     obligation.
//   - #2295: `Name(...)` of a BoundedString type is a collection literal of
//     code points (R-02-CONV-6, R-02-CONV-9): a String argument is
//     E_CONVERSION, an element of another type E_TYPE.
func TestFixProve2292(t *testing.T) {
	for _, c := range []struct {
		name, src, want string
	}{
		{"crlf", `use StringOps

function main() require none ensure none is
    lines: List(String) = split("a" & CRLF & "b", CRLF)
    rows: List(String) = split("x" & NEWLINE & "y", StringOps.NEWLINE)
    _ = count(lines) + count(rows)
end main
`, ""},
		{"empty_literal", `function main() require none ensure none is
    word: String = "abcd"
    wide: String = slice(word, 4..1)
    far: String = slice(word, 9..2)
    _ = count(wide) + count(far)
end main
`, ""},
		{"empty_typed", `type High is 5..9
type Low is 1..4

function cut(word: String, start: High, stop: Low) return Count require none ensure none is
    return count(slice(word, start..stop))
end cut

function main() require none ensure none is
    _ = cut("abcd", 7, 2)
end main
`, ""},
		{"maybe_nonempty", `type Pos is 1..9

function cut(word: String, start: Pos, stop: Pos) return Count require none ensure none is
    return count(slice(word, start..stop))
end cut

function main() require none ensure none is
    _ = cut("abcd", 7, 2)
end main
`, "IndexOutOfRange"},
		{"bounded_conversion", `use Collections

type Name is BoundedString(255)

function main() require none ensure none is
    named: Name = Name("h2")
    _ = count(named)
end main
`, "E_CONVERSION"},
		{"bounded_literal", `use Collections

type Name is BoundedString(255)
type Few is BoundedList(Count, 4)

function main() require none ensure none is
    named: Name = "h2"
    single: Name = Name("h")
    pair: Name = Name(CarriageReturn, LineFeed)
    counted: Few = Few(1, 2)
    _ = count(named) + count(single) + count(pair) + count(counted)
end main
`, ""},
		{"bounded_element", `use Collections

type Few is BoundedList(Count, 4)

function main() require none ensure none is
    xs: List(Count) = List(1, 2)
    listed: Few = Few(xs)
    _ = count(listed)
end main
`, "E_TYPE"},
	} {
		dir := t.TempDir()
		src := filepath.Join(dir, c.name+".brava")
		writeFile(t, src, c.src)
		err := compile(src, flags{checkOnly: true, prove: true, stdlibPath: filepath.Join("..", "..", "..", "standard_source")})
		switch {
		case c.want == "" && err != nil:
			t.Errorf("%s: %v", c.name, err)
		case c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)):
			t.Errorf("%s: %v, want %s", c.name, err, c.want)
		}
	}
}
