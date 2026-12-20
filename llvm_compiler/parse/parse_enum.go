package parse

import (
	"fmt"
	"math/big"
	"sort"
	"strings"
	"unicode"

	"bravac/scan"
)

// Finding #431: the full variant-list surface of §2.5 — `Comparable`
// before the list (R-02-ENUM-5), glyph variants `"A"`, `Clubs as "♣"`,
// glyph runs `"a".."z"` (R-02-GLYPH-1..3), `code` enumerations of
// numbers, number runs and `Name as n` (R-02-CODE-1), and `except`
// (R-02-EXCEPT-1). The parser records every written entry and expands
// them into Variants / Glyphs / Codes; the checker validates them
// (check/rule_enum_glyph.go).

// maxEnumExpansion caps the members written runs expand to: the number of
// Unicode scalar values, more than any valid run can hold (a run is of
// code points or of scalar-value numbers, R-02-GLYPH-3, R-02-CODE-1), so
// it only guards a malformed run. Enumeration values are stored as one
// byte up to 256 members and 32 bits beyond (lower/ir.EnumStorage).
const maxEnumExpansion = 0x11_0000

// parseEnumBodyFull parses `[Comparable] [code] ( entries )`.
func (p *Parser) parseEnumBodyFull(comparable, code bool) *EnumType {
	start := p.expect(scan.LPAREN).Span
	et := &EnumType{Comparable: comparable, Code: code}
	for p.peek().Kind == scan.TERM {
		p.advance()
	}
	if p.peek().Kind != scan.RPAREN {
		for {
			for p.peek().Kind == scan.TERM {
				p.advance()
			}
			et.Entries = append(et.Entries, p.parseEnumEntry())
			for p.peek().Kind == scan.TERM {
				p.advance()
			}
			if !p.eat(scan.COMMA) {
				break
			}
		}
	}
	end := p.expect(scan.RPAREN).Span
	et.Span = spanJoin(start, end)
	expandEnumEntries(et)
	return et
}

// parseEnumEntry parses one variant-list entry.
func (p *Parser) parseEnumEntry() EnumEntry {
	var e EnumEntry
	switch p.peek().Kind {
	case scan.STRING, scan.INT, scan.MINUS:
		e.Value = p.parseExpr()
		e.Span = NodeSpan(e.Value)
	default:
		e.Name = p.parseFlexIdent()
		e.Span = e.Name.Span
		if t := p.peek(); t.Kind == scan.IDENT && t.Text == "as" {
			p.advance()
			e.Value = p.parseExpr()
			e.Span = spanJoin(e.Span, NodeSpan(e.Value))
		}
	}
	if t := p.peek(); t.Kind == scan.IDENT && t.Text == "except" {
		p.advance()
		e.Except = p.parseExceptOperands()
	}
	return e
}

// parseExceptOperands parses the operand of `except`: a single value, a
// run, or a parenthesised list of them.
func (p *Parser) parseExceptOperands() []Expr {
	if p.peek().Kind != scan.LPAREN {
		return []Expr{p.parseExpr()}
	}
	p.advance()
	out := []Expr{} // non-nil: `except ()` is present and empty (E_EXCEPT)
	if p.peek().Kind != scan.RPAREN {
		for {
			out = append(out, p.parseExpr())
			if !p.eat(scan.COMMA) {
				break
			}
		}
	}
	p.expect(scan.RPAREN)
	return out
}

// GlyphText returns the text of a plain quoted literal (no f-string, no
// triple quote), with `""` undoubled.
func GlyphText(e Expr) (string, bool) {
	lit, ok := e.(*StringLiteral)
	if !ok || lit.IsFmt || lit.IsTriple {
		return "", false
	}
	t := lit.Text
	if len(t) < 2 || t[0] != '"' || t[len(t)-1] != '"' {
		return "", false
	}
	return strings.ReplaceAll(t[1:len(t)-1], `""`, `"`), true
}

// SingleGlyph returns the one code point of a one-glyph literal.
func SingleGlyph(e Expr) (rune, bool) {
	s, ok := GlyphText(e)
	if !ok {
		return 0, false
	}
	rs := []rune(s)
	if len(rs) != 1 {
		return 0, false
	}
	return rs[0], true
}

// CodeMemberBound returns n of a `CodePoint'code(n)` subset bound with a
// static n (R-02-SUBSET-1, R-02-CODE-3).
func CodeMemberBound(e Expr) (int64, bool) {
	c, ok := e.(*CallExpr)
	if !ok || len(c.Args) != 1 {
		return 0, false
	}
	a, ok := c.Func.(*AttrExpr)
	if !ok || a.Attr.Name != "code" {
		return 0, false
	}
	id, ok := a.X.(*IdentExpr)
	if !ok || id.Name.Name != "CodePoint" {
		return 0, false
	}
	return StaticInt(c.Args[0].Value)
}

// SubsetBound is the code point of a CodePoint subset bound: a one-glyph
// literal or a `CodePoint'code(n)` member.
func SubsetBound(e Expr) (int64, bool) {
	if r, ok := SingleGlyph(e); ok {
		return int64(r), true
	}
	return CodeMemberBound(e)
}

// StaticInt evaluates an integer literal, optionally negated.
func StaticInt(e Expr) (int64, bool) {
	switch x := e.(type) {
	case *IntLiteral:
		t := strings.ReplaceAll(x.Text, "_", "")
		n, ok := new(big.Int).SetString(t, 0)
		if !ok || !n.IsInt64() {
			return 0, false
		}
		return n.Int64(), true
	case *UnaryExpr:
		if x.Op == scan.MINUS {
			v, ok := StaticInt(x.X)
			return -v, ok
		}
	}
	return 0, false
}

// GlyphVariantName is the variant name of a bare glyph member: the
// quoted glyph, which no identifier can spell (R-02-GLYPH-2: a bare
// glyph is written only as a literal).
func GlyphVariantName(g string) string { return `"` + g + `"` }

// codeMemberName names a member of a code enumeration that has no name.
func codeMemberName(n int64) string {
	if n >= 0 && n <= unicode.MaxRune && unicode.IsGraphic(rune(n)) && !unicode.IsSpace(rune(n)) {
		return GlyphVariantName(string(rune(n)))
	}
	return fmt.Sprintf("U+%04X", n)
}

// exceptSet collects the numbers (code points for glyph operands) an
// except list removes.
func exceptSet(ops []Expr) map[int64]bool {
	out := map[int64]bool{}
	add := func(e Expr) (int64, bool) {
		if r, ok := SingleGlyph(e); ok {
			return int64(r), true
		}
		return StaticInt(e)
	}
	for _, op := range ops {
		if r, ok := op.(*RangeExpr); ok {
			lo, ok1 := add(r.Low)
			hi, ok2 := add(r.High)
			if ok1 && ok2 && hi-lo < 1<<21 {
				for n := lo; n <= hi; n++ {
					out[n] = true
				}
			}
			continue
		}
		if n, ok := add(op); ok {
			out[n] = true
		}
	}
	return out
}

// expandEnumEntries fills Variants, Glyphs and Codes from Entries.
func expandEnumEntries(et *EnumType) {
	if et.Code {
		expandCodeEntries(et)
		return
	}
	for _, e := range et.Entries {
		switch {
		case e.Name.Name != "":
			g := ""
			if e.Value != nil {
				g, _ = GlyphText(e.Value)
			}
			et.Variants = append(et.Variants, e.Name)
			et.Glyphs = append(et.Glyphs, g)
		case e.Value != nil:
			if r, ok := e.Value.(*RangeExpr); ok {
				lo, ok1 := SingleGlyph(r.Low)
				hi, ok2 := SingleGlyph(r.High)
				if !ok1 || !ok2 || hi < lo {
					continue
				}
				ex := exceptSet(e.Except)
				for c := lo; c <= hi && len(et.Variants) < maxEnumExpansion; c++ {
					if ex[int64(c)] {
						continue
					}
					g := string(c)
					et.Variants = append(et.Variants, Ident{Name: GlyphVariantName(g), Span: e.Span})
					et.Glyphs = append(et.Glyphs, g)
				}
				continue
			}
			g, _ := GlyphText(e.Value)
			et.Variants = append(et.Variants, Ident{Name: GlyphVariantName(g), Span: e.Span})
			et.Glyphs = append(et.Glyphs, g)
		}
	}
}

// expandCodeEntries expands a code enumeration: the numbered members in
// numeric order, then `Name as n` names member n.
func expandCodeEntries(et *EnumType) {
	members := map[int64]bool{}
	total := 0
	for _, e := range et.Entries {
		if e.Name.Name != "" || e.Value == nil {
			continue
		}
		ex := exceptSet(e.Except)
		if r, ok := e.Value.(*RangeExpr); ok {
			lo, ok1 := StaticInt(r.Low)
			hi, ok2 := StaticInt(r.High)
			if !ok1 || !ok2 {
				continue
			}
			for n := lo; n <= hi && total < maxEnumExpansion; n++ {
				if !ex[n] && !members[n] {
					members[n] = true
					total++
				}
			}
			continue
		}
		if n, ok := StaticInt(e.Value); ok && !members[n] {
			members[n] = true
			total++
		}
	}
	codes := make([]int64, 0, len(members))
	for n := range members {
		codes = append(codes, n)
	}
	sort.Slice(codes, func(i, j int) bool { return codes[i] < codes[j] })
	names := map[int64]Ident{}
	for _, e := range et.Entries {
		if e.Name.Name == "" || e.Value == nil {
			continue
		}
		if n, ok := StaticInt(e.Value); ok {
			names[n] = e.Name
		}
	}
	for _, n := range codes {
		id, ok := names[n]
		if !ok {
			id = Ident{Name: codeMemberName(n), Span: et.Span}
		}
		g := ""
		if n >= 0 && n <= unicode.MaxRune && unicode.IsGraphic(rune(n)) && !unicode.IsSpace(rune(n)) {
			g = string(rune(n))
		}
		et.Variants = append(et.Variants, id)
		et.Glyphs = append(et.Glyphs, g)
		et.Codes = append(et.Codes, n)
	}
}
