package parse

import "testing"

// Finding #1472 (R-03-MULTI-9): a triple-quoted f-string is normalised
// like a plain triple-quoted one (R-03-MULTI-4/-6/-7, `""` as `"` per
// R-03-MULTI-8) before it is split, and its interpolation spans still
// map onto the source, in LF and CRLF files alike.
func TestTripleFmtNormalisedWithSpans(t *testing.T) {
	for _, nl := range []string{"\n", "\r\n"} {
		src := "Pad: Integer = 1" + nl + "X: String = f\"\"\"" + nl +
			"    v{abc}" + nl + "      end \"\"q\"\" {d}" + nl + "    \"\"\"" + nl
		f, _ := Parse([]byte(src), "x.brava")
		var lit *StringLiteral
		for _, d := range f.Decls {
			if c, ok := d.(*ConstDecl); ok {
				if s, ok := c.Init.(*StringLiteral); ok {
					lit = s
				}
			}
		}
		if lit == nil {
			t.Fatal("no f-string literal parsed")
		}
		var texts, exprs []string
		for _, p := range lit.Parts {
			if p.IsExpr {
				sp := NodeSpan(p.Expr)
				exprs = append(exprs, src[sp.Start:sp.End])
			} else {
				texts = append(texts, p.Text)
			}
		}
		if len(texts) != 2 || texts[0] != "v" || texts[1] != "\n  end \"q\" " {
			t.Errorf("nl %q: literal parts %q, want [v, LF+two spaces+end \"q\" ]", nl, texts)
		}
		if len(exprs) != 2 || exprs[0] != "abc" || exprs[1] != "d" {
			t.Errorf("nl %q: interpolation spans resolve to %q, want [abc d]", nl, exprs)
		}
	}
}
