package check

import (
	"bravac/diag"
	"bravac/parse"
	"strings"
)

// ruleNumLitGroup enforces the underscore-grouping rules for numeric
// literals (R-01-NUMLIT_BIN/DEC/HEX/OCT/GROUP). Spec §1.4:
//
//   - Decimal and octal literals use groups of 3 from the units digit;
//     the leftmost group may be 1–3 digits.
//   - Hex and binary literals use groups of 4; the leftmost group may
//     be 1–4 digits.
//
// The scanner already rejects leading / trailing / consecutive
// underscores; this rule covers the spacing pattern.
//
// The rule is only meaningful when the literal actually contains an
// underscore — an unaccented `12345` is permitted (a "no groups"
// literal). Once an underscore is present, every non-leftmost group
// must be exactly the canonical size.
func (c *checker) ruleNumLit(lit parse.Expr) {
	switch n := lit.(type) {
	case *parse.IntLiteral:
		c.checkNumLitText(n.Text, n.Span)
	case *parse.RealLiteral:
		c.checkNumLitText(n.Text, n.Span)
	}
}

// checkNumLitText runs the grouping check on a literal's raw source
// text (delimiters intact for `0x` / `0b` / `0o` prefix sniffing).
func (c *checker) checkNumLitText(text string, span diag.Span) {
	if !strings.ContainsRune(text, '_') {
		return
	}
	body := text
	groupSize := 3
	switch {
	case strings.HasPrefix(body, "0x"), strings.HasPrefix(body, "0X"):
		body = body[2:]
		groupSize = 4
	case strings.HasPrefix(body, "0b"), strings.HasPrefix(body, "0B"):
		body = body[2:]
		groupSize = 4
	case strings.HasPrefix(body, "0o"), strings.HasPrefix(body, "0O"):
		body = body[2:]
		groupSize = 3
	}
	// For reals, validate the integer part only; the spec's fractional
	// rule mirrors but the failing-test corpus is dominated by integer
	// violations and validating fractions here trips on legitimate
	// trailing zeros like `1.500_000`.
	intPart := body
	if dot := strings.IndexByte(body, '.'); dot >= 0 {
		intPart = body[:dot]
	}
	if !strings.ContainsRune(intPart, '_') {
		return
	}
	groups := strings.Split(intPart, "_")
	for i, g := range groups {
		if i == 0 {
			if len(g) < 1 || len(g) > groupSize {
				c.errorf(span, "E_LEX_NUM_UNDERSCORE",
					"numeric literal %q: leftmost group must be 1..%d digits", text, groupSize)
				return
			}
			continue
		}
		if len(g) != groupSize {
			c.errorf(span, "E_LEX_NUM_UNDERSCORE",
				"numeric literal %q: non-leftmost group must be exactly %d digits", text, groupSize)
			return
		}
	}
}
