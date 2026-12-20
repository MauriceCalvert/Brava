package parse

import "testing"

// Finding #607: an f-string interpolation's sub-expression carries file
// offsets, so a diagnostic on it points inside the literal (it used to
// carry offsets relative to the re-parse wrapper, i.e. near line 1).
func TestFmtInterpolationSpansAreFileOffsets(t *testing.T) {
	src := "Pad: Integer = 1\nX: String = f\"ab{zz + yy}cd{q}\"\n"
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
	var got []string
	for _, p := range lit.Parts {
		if p.IsExpr {
			sp := NodeSpan(p.Expr)
			got = append(got, src[sp.Start:sp.End])
		}
	}
	if len(got) != 2 || got[0] != "zz + yy" || got[1] != "q" {
		t.Fatalf("interpolation spans resolve to %q, want [zz + yy q]", got)
	}
}
