package scan

import (
	"strings"
	"testing"

	"bravac/diag"
)

// scanString is a tiny helper that returns just the kinds (excluding the
// trailing EOF) and any diagnostics. Most tests assert on this.
func scanKinds(src string) ([]TokenKind, []diag.Diagnostic) {
	toks, diags := Scan([]byte(src), "test.brava")
	kinds := make([]TokenKind, 0, len(toks)-1)
	for _, t := range toks {
		if t.Kind == EOF {
			continue
		}
		kinds = append(kinds, t.Kind)
	}
	return kinds, diags
}

func eqKinds(a, b []TokenKind) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func TestEmptyInput(t *testing.T) {
	toks, diags := Scan(nil, "")
	if len(diags) != 0 {
		t.Fatalf("unexpected diags: %v", diags)
	}
	if len(toks) != 1 || toks[0].Kind != EOF {
		t.Fatalf("expected single EOF token, got %v", toks)
	}
}

func TestSingleTokens(t *testing.T) {
	// Each row: source, the expected first token, and whether the
	// scanner should also append a TERM (true if the kind is in the
	// terminates set; see terminatesStatement).
	cases := []struct {
		src     string
		want    TokenKind
		hasTerm bool
	}{
		// Operators (none terminate)
		{"+", PLUS, false}, {"-", MINUS, false}, {"*", STAR, false}, {"/", SLASH, false},
		{"**", STARSTAR, false}, {"&", AMP, false},
		{"+=", PLUS_EQ, false}, {"-=", MINUS_EQ, false}, {"*=", STAR_EQ, false},
		{"**=", STARSTAR_EQ, false}, {"&=", AMP_EQ, false},
		{"=", EQ, false}, {"==", EQEQ, false}, {"/=", SLASH_EQ, false},
		{"<>", SLASHEQ, false},
		{"<", LT, false}, {">", GT, false}, {"<=", LTEQ, false}, {">=", GTEQ, false},
		// Delimiters: ) and ] terminate (close-bracket forms).
		{"(", LPAREN, false}, {")", RPAREN, true},
		{"[", LBRACKET, false}, {"]", RBRACKET, true},
		{",", COMMA, false}, {".", DOT, false}, {"..", DOTDOT, false},
		{":", COLON, false}, {"@", AT, false}, {"|", PIPE, false},
		// `?` (existence) terminates an expression statement.
		{"?", QUESTION, true},
	}
	for _, c := range cases {
		kinds, diags := scanKinds(c.src)
		if len(diags) != 0 {
			t.Errorf("%q: unexpected diags %v", c.src, diags)
			continue
		}
		want := []TokenKind{c.want}
		if c.hasTerm {
			want = append(want, TERM)
		}
		if !eqKinds(kinds, want) {
			t.Errorf("%q: kinds = %v, want %v", c.src, kinds, want)
		}
	}
}

func TestKeywords(t *testing.T) {
	for word, kind := range keywords {
		if _, removed := removedKeywords[word]; removed {
			// Removed keywords fire E_LEX_REMOVED_KEYWORD; tested
			// separately in TestRemovedKeywords. The token is still
			// emitted but the diagnostic is the headline signal.
			continue
		}
		kinds, diags := scanKinds(word)
		if len(diags) != 0 {
			t.Errorf("%q: diags %v", word, diags)
		}
		if len(kinds) == 0 || kinds[0] != kind {
			t.Errorf("%q: got %v, want %v", word, kinds, kind)
		}
	}
}

func TestRemovedKeywords(t *testing.T) {
	for word := range removedKeywords {
		_, diags := scanKinds(word)
		if len(diags) == 0 {
			t.Errorf("%q: expected E_LEX_REMOVED_KEYWORD, got none", word)
			continue
		}
		got := diags[0].Code
		if got != "E_LEX_REMOVED_KEYWORD" {
			t.Errorf("%q: got %q, want E_LEX_REMOVED_KEYWORD", word, got)
		}
	}
}

func TestIdentifiers(t *testing.T) {
	cases := []struct {
		src      string
		wantKind TokenKind
		wantText string
	}{
		{"foo", IDENT, "foo"},
		{"Initial_cap", IDENT, "Initial_cap"},
		{"UPPER", IDENT, "UPPER"},
		{"_under", IDENT, "_under"},
		{"x1y2", IDENT, "x1y2"},
		{"End", IDENT, "End"}, // capitalised — NOT a keyword
	}
	for _, c := range cases {
		toks, diags := Scan([]byte(c.src), "")
		if len(diags) != 0 {
			t.Errorf("%q: diags %v", c.src, diags)
		}
		if toks[0].Kind != c.wantKind || toks[0].Text != c.wantText {
			t.Errorf("%q: %v %q", c.src, toks[0].Kind, toks[0].Text)
		}
	}
}

func TestIntegerLiterals(t *testing.T) {
	cases := []string{
		"0", "1", "42", "1_000", "1_000_000",
		"0xFF", "0xff", "0xDEAD_BEEF",
		"0b1010", "0b1111_0000",
		"0X10", "0B0",
	}
	for _, src := range cases {
		toks, diags := Scan([]byte(src), "")
		if len(diags) != 0 {
			t.Errorf("%q: diags %v", src, diags)
		}
		if toks[0].Kind != INT {
			t.Errorf("%q: kind %v want INT", src, toks[0].Kind)
		}
		if toks[0].Text != src {
			t.Errorf("%q: text %q", src, toks[0].Text)
		}
	}
}

func TestRealLiterals(t *testing.T) {
	cases := []string{
		"3.14", "0.0", "1_000.5",
		"1.0e10", "1.5E-3", "2.5e+0",
	}
	for _, src := range cases {
		toks, diags := Scan([]byte(src), "")
		if len(diags) != 0 {
			t.Errorf("%q: diags %v", src, diags)
		}
		if toks[0].Kind != REAL {
			t.Errorf("%q: kind %v want REAL", src, toks[0].Kind)
		}
	}
}

func TestRangeNotREAL(t *testing.T) {
	// "1..10" should be INT DOTDOT INT, not REAL.
	kinds, diags := scanKinds("1..10")
	if len(diags) != 0 {
		t.Errorf("diags %v", diags)
	}
	want := []TokenKind{INT, DOTDOT, INT, TERM}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestNumericErrors(t *testing.T) {
	cases := []struct {
		src      string
		wantCode string
	}{
		{"0x", "E0013"},                  // no digits
		{"0b", "E0013"},                  // no digits
		{"1__2", "E_LEX_NUM_UNDERSCORE"}, // consecutive underscores
		{"1_", "E_LEX_NUM_UNDERSCORE"},   // trailing underscore
		// Leading-underscore-then-only-digits is detected at scanIdent
		// (the run is lexed as an identifier first, then reclassified).
		{"_999", "E_LEX_NUM_UNDERSCORE"},
		{"0x_1", "E_LEX_NUM_UNDERSCORE"},
	}
	for _, c := range cases {
		_, diags := Scan([]byte(c.src), "")
		found := false
		for _, d := range diags {
			if d.Code == c.wantCode {
				found = true
			}
		}
		if !found {
			t.Errorf("%q: want code %s, got %v", c.src, c.wantCode, diags)
		}
	}
}

func TestStringLiteral(t *testing.T) {
	src := `"hello"`
	toks, diags := Scan([]byte(src), "")
	if len(diags) != 0 {
		t.Fatalf("diags %v", diags)
	}
	if toks[0].Kind != STRING || toks[0].Text != src {
		t.Errorf("got %v %q", toks[0].Kind, toks[0].Text)
	}
}

func TestStringDoubledQuote(t *testing.T) {
	src := `"say ""hi"""`
	toks, _ := Scan([]byte(src), "")
	if toks[0].Kind != STRING || toks[0].Text != src {
		t.Errorf("got %v %q want STRING %q", toks[0].Kind, toks[0].Text, src)
	}
}

func TestFormatString(t *testing.T) {
	src := `f"x={x}"`
	toks, diags := Scan([]byte(src), "")
	if len(diags) != 0 {
		t.Fatalf("diags %v", diags)
	}
	if toks[0].Kind != STRING {
		t.Errorf("kind %v", toks[0].Kind)
	}
	if !strings.HasPrefix(toks[0].Text, `f"`) {
		t.Errorf("text %q does not start with f\"", toks[0].Text)
	}
}

func TestUnterminatedString(t *testing.T) {
	_, diags := Scan([]byte(`"oh no`), "")
	if len(diags) == 0 || diags[0].Code != "E0020" {
		t.Errorf("want E0020, got %v", diags)
	}
}

func TestStringNewlineForbidden(t *testing.T) {
	_, diags := Scan([]byte("\"oh\nno\""), "")
	if len(diags) == 0 || diags[0].Code != "E0020" {
		t.Errorf("want E0020, got %v", diags)
	}
}

func TestTripleQuotedString(t *testing.T) {
	src := "\"\"\"\nhello\nworld\n\"\"\""
	toks, diags := Scan([]byte(src), "")
	if len(diags) != 0 {
		t.Fatalf("diags %v", diags)
	}
	if toks[0].Kind != TRISTR {
		t.Errorf("kind %v want TRISTR", toks[0].Kind)
	}
	if toks[0].Text != src {
		t.Errorf("text %q want %q", toks[0].Text, src)
	}
}

func TestFormatTripleQuoted(t *testing.T) {
	src := "f\"\"\"\nhello\n\"\"\""
	toks, _ := Scan([]byte(src), "")
	if toks[0].Kind != TRISTR {
		t.Errorf("kind %v", toks[0].Kind)
	}
	if !strings.HasPrefix(toks[0].Text, "f\"\"\"") {
		t.Errorf("text %q", toks[0].Text)
	}
}

func TestTripleQuotedNonWSAfterOpening(t *testing.T) {
	// `"""` followed by content on the same line is no longer treated
	// as a triple-quoted string (per the spec, the opener must be the
	// last non-whitespace on its line). Instead the scanner falls back
	// to ordinary string scanning, where `""""` is the doubled-quote
	// escape for one `"`. The remaining `oops"` then forms an
	// unterminated string. We just verify the parser does not crash
	// and that some diagnostic is produced.
	src := "\"\"\" oops\nhi\n\"\"\""
	_, diags := Scan([]byte(src), "")
	if len(diags) == 0 {
		t.Errorf("expected at least one diagnostic")
	}
}

func TestUnterminatedTripleQuoted(t *testing.T) {
	src := "\"\"\"\nhello\n"
	_, diags := Scan([]byte(src), "")
	found := false
	for _, d := range diags {
		if d.Code == "E0023" {
			found = true
		}
	}
	if !found {
		t.Errorf("want E0023, got %v", diags)
	}
}

// wantCharLiteralDiag: a character literal is rejected (finding #441,
// R-01-CHAR_STR-5) with exactly one E_LEX_CHAR_LITERAL; the scanner still
// consumes it as one CHAR token so the rest of the line scans normally.
func wantCharLiteralDiag(t *testing.T, src string, diags []diag.Diagnostic) {
	t.Helper()
	if len(diags) != 1 || diags[0].Code != "E_LEX_CHAR_LITERAL" {
		t.Errorf("%q: want one E_LEX_CHAR_LITERAL, got %v", src, diags)
	}
}

func TestCharLiteral(t *testing.T) {
	cases := []string{`'A'`, `'z'`, `'0'`, `'_'`}
	for _, src := range cases {
		toks, diags := Scan([]byte(src), "")
		wantCharLiteralDiag(t, src, diags)
		if toks[0].Kind != CHAR || toks[0].Text != src {
			t.Errorf("%q: %v %q", src, toks[0].Kind, toks[0].Text)
		}
	}
}

func TestCharLiteralEscapedQuote(t *testing.T) {
	src := `''''`
	toks, diags := Scan([]byte(src), "")
	wantCharLiteralDiag(t, src, diags)
	if toks[0].Kind != CHAR || toks[0].Text != src {
		t.Errorf("got %v %q", toks[0].Kind, toks[0].Text)
	}
}

func TestUnterminatedChar(t *testing.T) {
	cases := []string{`'`, `'A`, "'\n", "''", "'''"}
	for _, src := range cases {
		_, diags := Scan([]byte(src), "")
		found := false
		for _, d := range diags {
			if d.Code == "E0030" {
				found = true
			}
		}
		if !found {
			t.Errorf("%q: want E0030, got %v", src, diags)
		}
	}
}

func TestLineComment(t *testing.T) {
	src := "x -- this is a comment\ny"
	kinds, diags := scanKinds(src)
	if len(diags) != 0 {
		t.Fatalf("diags %v", diags)
	}
	want := []TokenKind{IDENT, TERM, IDENT, TERM}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestTERMInsertion(t *testing.T) {
	// Two statements; first ends in IDENT (terminates) so a TERM is
	// inserted. The blank line between produces no extra TERM.
	src := "foo\n\nbar"
	kinds, _ := scanKinds(src)
	want := []TokenKind{IDENT, TERM, IDENT, TERM}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestNoTERMAfterContinuationToken(t *testing.T) {
	// LPAREN does not terminate, so the line "f(" gets no TERM. The
	// inner "x" line and the closing ")" line both end in tokens that
	// DO terminate (IDENT and RPAREN respectively). The scanner is
	// physical-line based and does not track paren depth — that is the
	// parser's job. We assert exactly the line-level behaviour here.
	src := "f(\n)"
	kinds, _ := scanKinds(src)
	want := []TokenKind{IDENT, LPAREN, RPAREN, TERM}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestEndKeywordTerminates(t *testing.T) {
	src := "end\nx"
	kinds, _ := scanKinds(src)
	want := []TokenKind{KW_END, TERM, IDENT, TERM}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestEndIfDoesNotTerminate(t *testing.T) {
	// "end if" — KW_IF does not terminate, so no TERM after IF on same
	// line; the line "end if\n" gives KW_END KW_IF (no TERM, since
	// KW_IF is the last token and is not in the terminates set).
	src := "end if"
	kinds, _ := scanKinds(src)
	want := []TokenKind{KW_END, KW_IF}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestCRLF(t *testing.T) {
	src := "x\r\ny\r\n"
	kinds, _ := scanKinds(src)
	want := []TokenKind{IDENT, TERM, IDENT, TERM}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestUnknownByte(t *testing.T) {
	_, diags := Scan([]byte("`"), "")
	if len(diags) == 0 || diags[0].Code != "E0001" {
		t.Errorf("want E0001, got %v", diags)
	}
}

func TestSpans(t *testing.T) {
	src := "abc def"
	toks, _ := Scan([]byte(src), "")
	if toks[0].Span.Start != 0 || toks[0].Span.End != 3 {
		t.Errorf("token 0 span %v", toks[0].Span)
	}
	if toks[1].Span.Start != 4 || toks[1].Span.End != 7 {
		t.Errorf("token 1 span %v", toks[1].Span)
	}
	// TERM has zero-length span at end of last token.
	term := toks[2]
	if term.Kind != TERM || term.Span.Start != 7 || term.Span.End != 7 {
		t.Errorf("term token: %v %v", term.Kind, term.Span)
	}
}

func TestTokenKindString(t *testing.T) {
	if INT.String() != "INT" {
		t.Errorf("got %s", INT.String())
	}
	if KW_IF.String() != "KW_IF" {
		t.Errorf("got %s", KW_IF.String())
	}
	if TokenKind(255).String() != "TokenKind(?)" {
		t.Errorf("got %s", TokenKind(255).String())
	}
}

func TestFatArrow(t *testing.T) {
	kinds, _ := scanKinds("=>")
	if len(kinds) != 1 || kinds[0] != FAT_ARROW {
		t.Errorf("kinds %v, want [FAT_ARROW]", kinds)
	}
}

func TestTickAfterIdent(t *testing.T) {
	// `x'first` should produce IDENT TICK IDENT, not IDENT then a CHAR.
	src := "x'first"
	kinds, diags := scanKinds(src)
	if len(diags) != 0 {
		t.Fatalf("diags %v", diags)
	}
	want := []TokenKind{IDENT, TICK, IDENT, TERM}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestTickAfterCloseBracket(t *testing.T) {
	src := "(x)'first"
	kinds, _ := scanKinds(src)
	want := []TokenKind{LPAREN, IDENT, RPAREN, TICK, IDENT, TERM}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestApostropheAtStartIsChar(t *testing.T) {
	// At the start of input there is no previous token, so '...' is a
	// char literal.
	src := "'A'"
	toks, _ := Scan([]byte(src), "")
	if toks[0].Kind != CHAR {
		t.Errorf("kind %v", toks[0].Kind)
	}
}

func TestApostropheAfterOperatorIsChar(t *testing.T) {
	// After an operator (not in canPrecedeTick set), `'A'` is a char.
	src := "x = 'A'"
	toks, _ := Scan([]byte(src), "")
	// IDENT EQ CHAR TERM EOF
	if toks[2].Kind != CHAR {
		t.Errorf("kind %v", toks[2].Kind)
	}
}

func TestTickAfterEnd(t *testing.T) {
	// `end'first` exercises the KW_END branch of canPrecedeTick.
	src := "end'first"
	kinds, _ := scanKinds(src)
	want := []TokenKind{KW_END, TICK, IDENT, TERM}
	if !eqKinds(kinds, want) {
		t.Errorf("kinds %v want %v", kinds, want)
	}
}

func TestUTF8InString(t *testing.T) {
	src := `"héllo"`
	toks, diags := Scan([]byte(src), "")
	if len(diags) != 0 {
		t.Errorf("diags %v", diags)
	}
	if toks[0].Kind != STRING {
		t.Errorf("kind %v", toks[0].Kind)
	}
}

func TestInvalidUTF8InString(t *testing.T) {
	src := []byte{'"', 0xFF, '"'}
	_, diags := Scan(src, "")
	found := false
	for _, d := range diags {
		if d.Code == "E0021" {
			found = true
		}
	}
	if !found {
		t.Errorf("want E0021, got %v", diags)
	}
}

func TestInvalidUTF8InChar(t *testing.T) {
	src := []byte{'\'', 0xFF, '\''}
	_, diags := Scan(src, "")
	found := false
	for _, d := range diags {
		if d.Code == "E0021" {
			found = true
		}
	}
	if !found {
		t.Errorf("want E0021, got %v", diags)
	}
}

func TestRealisticSnippet(t *testing.T) {
	src := `package demo

function add(x: Integer, y: Integer): Integer is
    return x + y
end add
`
	toks, diags := Scan([]byte(src), "")
	if len(diags) != 0 {
		t.Fatalf("unexpected diags: %v", diags)
	}
	// Just sanity-check a few key tokens.
	if toks[0].Kind != KW_PACKAGE {
		t.Errorf("first token = %v, want KW_PACKAGE", toks[0].Kind)
	}
	// Last non-EOF token should be IDENT ("add"); preceded by KW_END,
	// which is on the same line so no TERM between them.
	if toks[len(toks)-1].Kind != EOF {
		t.Errorf("last token = %v, want EOF", toks[len(toks)-1].Kind)
	}
}

func TestCharLiteralUTF8(t *testing.T) {
	src := "'é'"
	toks, diags := Scan([]byte(src), "")
	wantCharLiteralDiag(t, src, diags)
	if toks[0].Kind != CHAR {
		t.Errorf("kind %v", toks[0].Kind)
	}
}

func TestUTF8InTripleString(t *testing.T) {
	src := "\"\"\"\néllo\n\"\"\""
	toks, diags := Scan([]byte(src), "")
	if len(diags) != 0 {
		t.Errorf("diags %v", diags)
	}
	if toks[0].Kind != TRISTR {
		t.Errorf("kind %v", toks[0].Kind)
	}
}

func TestTripleQuotedWithCommentAfterOpening(t *testing.T) {
	// A line comment after the opening """ is allowed.
	src := "\"\"\" -- comment\nbody\n\"\"\""
	toks, diags := Scan([]byte(src), "")
	if len(diags) != 0 {
		t.Errorf("diags %v", diags)
	}
	if toks[0].Kind != TRISTR {
		t.Errorf("kind %v", toks[0].Kind)
	}
}

func TestTripleQuotedClosingIndented(t *testing.T) {
	// The closing """ may be indented; the scanner accepts it as long as
	// only whitespace precedes it on its line. The content line is
	// indented at or beyond the closing baseline per R-03-MULTI-5.
	src := "\"\"\"\n    body\n    \"\"\""
	toks, diags := Scan([]byte(src), "")
	if len(diags) != 0 {
		t.Errorf("diags %v", diags)
	}
	if toks[0].Kind != TRISTR {
		t.Errorf("kind %v", toks[0].Kind)
	}
}

func TestTripleQuotedClosingNotAlone(t *testing.T) {
	// """ in the middle of a line is NOT a closing delimiter.
	// We need a real closing """ later for the literal to terminate.
	src := "\"\"\"\nx \"\"\" y\n\"\"\""
	toks, diags := Scan([]byte(src), "")
	if len(diags) != 0 {
		t.Errorf("unexpected diags %v", diags)
	}
	if toks[0].Kind != TRISTR {
		t.Errorf("kind %v", toks[0].Kind)
	}
}

func TestInvalidUTF8InTripleString(t *testing.T) {
	src := []byte("\"\"\"\nx")
	src = append(src, 0xFF)
	src = append(src, "\n\"\"\""...)
	_, diags := Scan(src, "")
	found := false
	for _, d := range diags {
		if d.Code == "E0021" {
			found = true
		}
	}
	if !found {
		t.Errorf("want E0021, got %v", diags)
	}
}

// R-03-LITERAL-5: a literal not in NFC draws one E_LITERAL_NFC; a
// composed one, and one that already drew E_LITERAL_CHARACTER, do not.
func TestLiteralNFC(t *testing.T) {
	cases := []struct {
		src  string
		want int
	}{
		{"x = \"cafe\u0301\"\n", 1},
		{"x = f\"{n}\u212b\"\n", 1},
		{"x = \"\"\"\n    s\u0307\u0323\n    \"\"\"\n", 1},
		{"x = \"caf\u00e9\"\n", 0},
		{"x = \"e\u0301\t\"\n", 0},
	}
	for _, c := range cases {
		_, diags := Scan([]byte(c.src), "t.brava")
		n := 0
		for _, d := range diags {
			if d.Code == "E_LITERAL_NFC" {
				n++
			}
		}
		if n != c.want {
			t.Errorf("%+q: %d E_LITERAL_NFC, want %d (%v)", c.src, n, c.want, diags)
		}
	}
}

// TestRemovedSafeNavigation: `?.` is not a token (R-08-ONE-1); it is
// rejected at scan time like a removed keyword (R-01-REMOVED-1).
func TestRemovedSafeNavigation(t *testing.T) {
	_, diags := scanKinds("x?.y")
	if len(diags) != 1 || diags[0].Code != "E_LEX_REMOVED_KEYWORD" {
		t.Errorf("x?.y: got %v, want one E_LEX_REMOVED_KEYWORD", diags)
	}
}
