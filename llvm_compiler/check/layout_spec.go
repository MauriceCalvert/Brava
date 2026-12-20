package check

import (
	"math/big"
	"strings"

	"bravac/parse"
)

// Layout line shapes (§16.11.2, R-16-LAYOUT-3; finding #570). The body
// syntax is provisional, so the parser keeps each line as its words and
// this file reads them into a LayoutLineSpec, shared by the static checks
// (rule_layout.go, R-16-LAYOUT-4) and the codec lowering
// (lower/layout_codec.go).

// LayoutLineKind classifies a layout line.
type LayoutLineKind int

const (
	LyUnknown  LayoutLineKind = iota
	LyField                   // `name: <encoding>` — a domain field
	LyBare                    // `name` — a field in its type's own layout
	LyCount                   // `count(xs): <width>` — derived element count
	LySize                    // `size(p): <width> [in bytes]` — derived size
	LyPresent                 // `present(v): <width>` or `present(v): unless K`
	LyTag                     // `tag(u): <width> [(codes)]` — derived union tag
	LyConst                   // `N bits = K` — a wire constant
	LyReserved                // `reserved N bits`
	LyAlign                   // `align N`
	LyPeek                    // `peek N bits = K`
	LyVariant                 // `variant` — the selected variant's body
)

// LayoutCode is one `Name = code` entry of an enumeration or tag code list.
type LayoutCode struct {
	Name  string
	Value *big.Int
	Span  parse.Span
}

// LayoutLineSpec is one layout line read into its parts. Width is -1 when
// the line gives none; Times is -1 when there is no fixed repetition.
type LayoutLineSpec struct {
	Kind     LayoutLineKind
	Name     string // the field, or a derived field's subject
	NameSpan parse.Span
	Width    int64
	Signed   bool
	Offset   *big.Int // `from K` (nil: none)
	Scale    *big.Rat // `in U` (nil: none)
	Each     bool     // `W bits each`: the width of each List element
	Times    int64    // `..., N times`
	ToEnd    bool     // `..., to end`
	Until    *big.Int // `..., until K`
	Varint   bool     // `varint 7 bits per byte`
	Ieee     bool     // `32 bits ieee`: the IEEE 754 bit pattern of a digits type
	Sentinel *big.Int // `present(v): unless K`
	Value    *big.Int // a wire constant's / peek's value
	InBytes  bool     // `size(p): N bits in bytes`
	Codes    []LayoutCode
	Endian   string // per-line `big_endian` / `little_endian`, "" = layout default
	Bad      string // a word the reader did not recognise ("" when none)
	Span     parse.Span
}

// layoutDerivedKinds maps a derived-field word to its kind.
var layoutDerivedKinds = map[string]LayoutLineKind{
	"count": LyCount, "size": LySize, "present": LyPresent, "tag": LyTag,
}

// ParseLayoutInt reads an integer literal word (`255`, `0xFF`, `1_000`).
func ParseLayoutInt(s string) (*big.Int, bool) {
	t := strings.ReplaceAll(s, "_", "")
	if t == "" {
		return nil, false
	}
	v := new(big.Int)
	base := 10
	switch {
	case strings.HasPrefix(t, "0x") || strings.HasPrefix(t, "0X"):
		t, base = t[2:], 16
	case strings.HasPrefix(t, "0b") || strings.HasPrefix(t, "0B"):
		t, base = t[2:], 2
	case strings.HasPrefix(t, "0o") || strings.HasPrefix(t, "0O"):
		t, base = t[2:], 8
	}
	if _, ok := v.SetString(t, base); !ok {
		return nil, false
	}
	return v, true
}

// parseLayoutDecimal reads a scale unit (`0.000_000_1`, `0.5`, `2`).
func parseLayoutDecimal(s string) (*big.Rat, bool) {
	t := strings.ReplaceAll(s, "_", "")
	if t == "" || !(t[0] >= '0' && t[0] <= '9') {
		return nil, false
	}
	r, ok := new(big.Rat).SetString(t)
	return r, ok
}

// ParseLayoutLine reads one layout line's words.
func ParseLayoutLine(line parse.LayoutLine) LayoutLineSpec {
	w := line.Words
	sp := LayoutLineSpec{Width: -1, Times: -1, Span: line.Span}
	if len(w) == 0 {
		return sp
	}
	switch {
	case len(w) >= 4 && layoutDerivedKinds[w[0].Text] != 0 && w[1].Text == "(" && w[3].Text == ")":
		sp.Kind = layoutDerivedKinds[w[0].Text]
		sp.Name, sp.NameSpan = w[2].Text, w[2].Span
		rest := w[4:]
		if len(rest) > 0 && rest[0].Text == ":" {
			rest = rest[1:]
		}
		readLayoutEncoding(&sp, rest)
	case w[0].Text == "reserved":
		sp.Kind = LyReserved
		readLayoutEncoding(&sp, w[1:])
	case w[0].Text == "align":
		sp.Kind = LyAlign
		if len(w) >= 2 {
			if v, ok := ParseLayoutInt(w[1].Text); ok && v.IsInt64() {
				sp.Width = v.Int64()
			}
		}
		if len(w) != 2 || sp.Width <= 0 {
			sp.Bad = "align takes one positive bit count"
		}
	case w[0].Text == "peek":
		sp.Kind = LyPeek
		readLayoutEncoding(&sp, w[1:])
	case w[0].Text == "variant" && len(w) == 1:
		sp.Kind = LyVariant
	case len(w) >= 2 && w[1].Text == ":" && isLayoutName(w[0].Text):
		sp.Kind = LyField
		sp.Name, sp.NameSpan = w[0].Text, w[0].Span
		readLayoutEncoding(&sp, w[2:])
	case len(w) == 1 && isLayoutName(w[0].Text):
		sp.Kind = LyBare
		sp.Name, sp.NameSpan = w[0].Text, w[0].Span
	default:
		if _, ok := ParseLayoutInt(w[0].Text); ok {
			sp.Kind = LyConst
			readLayoutEncoding(&sp, w)
			if sp.Value == nil {
				sp.Kind = LyUnknown
			}
		}
	}
	return sp
}

// readLayoutEncoding reads the encoding words after a line's head:
// `N bits`, `signed`, `from K`, `in U`, `each`, `, N times`, `, to end`,
// `, until K`, `varint ...`, `unless K`, `= K`, `in bytes`, `(codes)`,
// and a per-line byte order.
func readLayoutEncoding(sp *LayoutLineSpec, w []parse.LayoutWord) {
	num := func(i int) (*big.Int, int) {
		neg := false
		if i < len(w) && w[i].Text == "-" {
			neg = true
			i++
		}
		if i >= len(w) {
			return nil, i
		}
		v, ok := ParseLayoutInt(w[i].Text)
		if !ok {
			return nil, i
		}
		if neg {
			v.Neg(v)
		}
		return v, i + 1
	}
	for i := 0; i < len(w); {
		t := w[i].Text
		switch t {
		case "bits", "bit", ",", "per", "byte":
			i++
		case "signed":
			sp.Signed = true
			i++
		case "ieee":
			sp.Ieee = true
			i++
		case "each":
			sp.Each = true
			i++
		case "big_endian", "little_endian":
			sp.Endian = t
			i++
		case "varint":
			sp.Varint = true
			// `varint 7 bits per byte`: the 7 is the data bits per byte.
			i++
			if i < len(w) {
				if v, ok := ParseLayoutInt(w[i].Text); ok && v.Int64() == 7 {
					i++
				} else if ok {
					sp.Bad = "varint takes 7 data bits per byte"
					i++
				}
			}
		case "times":
			i++
		case "to":
			if i+1 < len(w) && w[i+1].Text == "end" {
				sp.ToEnd = true
				i += 2
			} else {
				sp.Bad = "to"
				i++
			}
		case "until":
			v, j := num(i + 1)
			if v == nil {
				sp.Bad = "until takes a value"
				return
			}
			sp.Until = v
			i = j
		case "from":
			v, j := num(i + 1)
			if v == nil {
				sp.Bad = "from takes an integer offset"
				return
			}
			sp.Offset = v
			i = j
		case "in":
			if i+1 < len(w) && w[i+1].Text == "bytes" {
				sp.InBytes = true
				i += 2
				break
			}
			if i+1 < len(w) {
				if r, ok := parseLayoutDecimal(w[i+1].Text); ok && r.Sign() > 0 {
					sp.Scale = r
					i += 2
					break
				}
			}
			sp.Bad = "in takes a positive scale unit"
			return
		case "unless":
			v, j := num(i + 1)
			if v == nil {
				sp.Bad = "unless takes a sentinel value"
				return
			}
			sp.Sentinel = v
			i = j
		case "=":
			v, j := num(i + 1)
			if v == nil {
				sp.Bad = "= takes a constant value"
				return
			}
			sp.Value = v
			i = j
		case "(":
			j := i + 1
			for j < len(w) && w[j].Text != ")" {
				if w[j].Text == "," {
					j++
					continue
				}
				if j+2 < len(w) && isLayoutName(w[j].Text) && w[j+1].Text == "=" {
					v, k := num(j + 2)
					if v == nil {
						sp.Bad = "a code list entry is Name = code"
						return
					}
					sp.Codes = append(sp.Codes, LayoutCode{Name: w[j].Text, Value: v, Span: w[j].Span})
					j = k
					continue
				}
				if w[j].Text == "…" || w[j].Text == "..." {
					j++
					continue
				}
				sp.Bad = "a code list entry is Name = code"
				return
			}
			i = j + 1
		default:
			v, j := num(i)
			if v == nil {
				sp.Bad = t
				return
			}
			if j < len(w) && w[j].Text == "times" {
				if v.IsInt64() {
					sp.Times = v.Int64()
				}
				i = j + 1
				break
			}
			if v.IsInt64() {
				sp.Width = v.Int64()
			}
			i = j
		}
	}
}

func isLayoutName(s string) bool {
	if s == "" {
		return false
	}
	ch := s[0]
	return ch == '_' || ch >= 'a' && ch <= 'z' || ch >= 'A' && ch <= 'Z'
}
