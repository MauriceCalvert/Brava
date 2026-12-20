package scan

import (
	"fmt"
	"unicode"
	"unicode/utf8"

	"bravac/diag"
	"bravac/nfc"
)

// Scan tokenises a UTF-8 source buffer into a flat token slice with virtual
// TERM tokens at statement boundaries and a final EOF. The slice always
// ends in EOF, even on a fatal error: the caller (parser) needs at least
// one token to drive its loop.
//
// Diagnostics encountered during scanning are returned alongside the tokens.
// Scanning is best-effort: an error never aborts the pass.
func Scan(src []byte, file string) ([]Token, []diag.Diagnostic) {
	s := &scanner{src: src, file: file}
	s.run()
	s.tokens = append(s.tokens, Token{
		Kind: EOF,
		Span: diag.Span{Start: len(src), End: len(src)},
	})
	return s.tokens, s.diags
}

type scanner struct {
	src    []byte
	file   string
	pos    int
	tokens []Token
	diags  []diag.Diagnostic

	// Per-line state for TERM insertion. lineHas tracks whether the
	// current physical line has produced at least one token (so blank
	// lines never emit TERM); lineLastKind is the last token kind on that
	// line; lineLastEnd is the end-offset of that token (where TERM goes).
	lineHas      bool
	lineLastKind TokenKind
	lineLastEnd  int

	// prevKind tracks the most recently emitted token kind across all
	// lines (never reset). It is used to disambiguate the apostrophe
	// byte: `'` immediately following a postfix-friendly token is TICK
	// (attribute access), otherwise it opens a character literal.
	prevKind TokenKind
	hasPrev  bool
}

// errorf appends an Error-severity diagnostic at the current position.
// The span covers a single byte starting at pos for context.
func (s *scanner) errorf(pos int, code, format string, args ...any) {
	s.diags = append(s.diags, diag.Diagnostic{
		File:     s.file,
		Span:     diag.Span{Start: pos, End: pos + 1},
		Severity: diag.Error,
		Code:     code,
		Message:  fmt.Sprintf(format, args...),
	})
}

// emit appends a token and updates per-line state.
func (s *scanner) emit(kind TokenKind, start, end int) {
	tok := Token{
		Kind: kind,
		Text: string(s.src[start:end]),
		Span: diag.Span{Start: start, End: end},
	}
	s.tokens = append(s.tokens, tok)
	s.lineHas = true
	s.lineLastKind = kind
	s.lineLastEnd = end
	s.prevKind = kind
	s.hasPrev = true
}

// canPrecedeTick reports whether a token of kind k can be followed by an
// attribute access apostrophe (TICK). Heuristically, any token that ends an
// expression value qualifies: identifiers, close brackets, end-keyword,
// literals other than CHAR/STRING/TRISTR (those are rare LHS for TICK but
// harmless to allow). Notably: arithmetic operators, opening brackets,
// commas, etc. do NOT precede TICK.
func canPrecedeTick(k TokenKind) bool {
	switch k {
	case IDENT, RPAREN, RBRACKET, KW_END:
		return true
	}
	return false
}

// endLine inserts a TERM if the current line ended with a statement-
// terminating token, then resets per-line state. The TERM span is a
// zero-length span at the end of the last token of the line.
func (s *scanner) endLine() {
	if s.lineHas && terminatesStatement(s.lineLastKind) {
		s.tokens = append(s.tokens, Token{
			Kind: TERM,
			Span: diag.Span{Start: s.lineLastEnd, End: s.lineLastEnd},
		})
	}
	s.lineHas = false
}

// run drives the main scanning loop. It dispatches on the byte at pos.
func (s *scanner) run() {
	for s.pos < len(s.src) {
		c := s.src[s.pos]

		// Newline: end current line, advance.
		if c == '\n' {
			s.endLine()
			s.pos++
			continue
		}
		// CR or CRLF: skip; the LF that follows handles endLine.
		if c == '\r' {
			s.pos++
			continue
		}
		// Whitespace within a line.
		if c == ' ' || c == '\t' {
			s.pos++
			continue
		}
		// Line comment.
		if c == '-' && s.pos+1 < len(s.src) && s.src[s.pos+1] == '-' {
			s.skipLineComment()
			continue
		}
		// Hash directive line. The verification harness uses '#@' at
		// start of file for test-directive headers; the compiler treats
		// any '#' as the start of a line comment.
		if c == '#' {
			s.skipLineComment()
			continue
		}
		// Format string prefix: f"..." or f"""...""". Must be checked
		// BEFORE the identifier path because 'f' is also an ident start.
		if c == 'f' && s.pos+1 < len(s.src) && s.src[s.pos+1] == '"' {
			s.scanString(true)
			continue
		}
		// Identifier / keyword.
		if isIdentStart(c) {
			s.scanIdent()
			continue
		}
		// Numeric literal.
		if c >= '0' && c <= '9' {
			s.scanNumber()
			continue
		}
		// String literal.
		if c == '"' {
			s.scanString(false)
			continue
		}
		// Apostrophe: either TICK (attribute access) after a postfix-
		// friendly token, or the start of a CHAR literal.
		if c == '\'' {
			if s.hasPrev && canPrecedeTick(s.prevKind) {
				s.emit(TICK, s.pos, s.pos+1)
				s.pos++
				continue
			}
			s.scanChar()
			continue
		}
		// Punctuation / operators.
		if s.scanPunct() {
			continue
		}
		// Unknown byte.
		s.errorf(s.pos, "E0001", "unexpected character %q", string(c))
		s.pos++
	}
	s.endLine()
}

// skipLineComment consumes from "--" to end of line (or EOF). It does not
// consume the terminating newline; the main loop handles it so endLine
// fires correctly.
func (s *scanner) skipLineComment() {
	for s.pos < len(s.src) && s.src[s.pos] != '\n' {
		s.pos++
	}
}

// isIdentStart reports whether c may begin an identifier.
// Identifiers are ASCII letters or '_'; subsequent chars may include digits.
func isIdentStart(c byte) bool {
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_'
}

// isIdentCont reports whether c may continue an identifier.
func isIdentCont(c byte) bool {
	return isIdentStart(c) || (c >= '0' && c <= '9')
}

// scanIdent consumes an identifier and emits IDENT or the appropriate
// keyword kind via the keyword table. Caller has verified that src[pos] is
// an identifier-start byte.
//
// A leading-`_`-then-only-digits form (e.g. `_999`) is a malformed
// numeric literal, not an identifier: a numeric literal may not start
// with an underscore (R-01-NUMLIT_DEC/GROUP-2). We detect this after
// scanning the run and emit E_LEX_NUM_UNDERSCORE; the token is still
// emitted as IDENT so downstream passes do not crash, but the
// diagnostic surfaces the lexical violation.
func (s *scanner) scanIdent() {
	start := s.pos
	for s.pos < len(s.src) && isIdentCont(s.src[s.pos]) {
		s.pos++
	}
	text := string(s.src[start:s.pos])
	if looksLikeMalformedNumLit(text) {
		s.errorf(start, "E_LEX_NUM_UNDERSCORE",
			"numeric literal %q must not start with underscore", text)
	}
	if replacement, ok := removedKeywords[text]; ok {
		// `T'range` is a preserved attribute even though `range` itself
		// is a removed standalone-type-form keyword. The diagnostic is
		// suppressed when the previous token is a TICK.
		if !(text == "range" && s.hasPrev && s.prevKind == TICK) {
			s.errorf(start, "E_LEX_REMOVED_KEYWORD",
				"%q is a removed keyword (use %s instead per F.b)", text, replacement)
		}
	}
	kind := classify(text)
	// Compound-assignment bitwise/shift forms: band=, bor=, bxor=, shl=, shr=
	if s.pos < len(s.src) && s.src[s.pos] == '=' {
		var compound TokenKind
		switch kind {
		case KW_BAND:
			compound = BAND_EQ
		case KW_BOR:
			compound = BOR_EQ
		case KW_BXOR:
			compound = BXOR_EQ
		case KW_SHL:
			compound = SHL_EQ
		case KW_SHR:
			compound = SHR_EQ
		}
		if compound != 0 {
			s.pos++ // consume '='
			s.emit(compound, start, s.pos)
			return
		}
	}
	s.emit(kind, start, s.pos)
}

// looksLikeMalformedNumLit reports whether text is a `_`-prefixed token
// that contains no letters — i.e. user almost certainly intended a
// numeric literal (`_999`, `_1_000`) rather than an identifier.
// A bare `_` (the discard sink) returns false; `_foo`, `_x1`, and other
// letter-bearing tokens also return false (left for the resolver to
// flag as an unknown / reserved name).
func looksLikeMalformedNumLit(text string) bool {
	if len(text) < 2 || text[0] != '_' {
		return false
	}
	sawDigit := false
	for i := 1; i < len(text); i++ {
		c := text[i]
		switch {
		case c >= '0' && c <= '9':
			sawDigit = true
		case c == '_':
			// keep scanning
		default:
			return false
		}
	}
	return sawDigit
}

// scanNumber consumes a numeric literal — INT (decimal/hex/binary) or REAL
// (decimal with a fractional part). Underscores between digits are allowed
// but not at the start, end, or doubled.
//
// Underscores are reported as errors via errorf but the literal is still
// emitted; the parser strips underscores when it converts the value.
func (s *scanner) scanNumber() {
	start := s.pos

	// Hex / binary prefix.
	if s.src[s.pos] == '0' && s.pos+1 < len(s.src) {
		next := s.src[s.pos+1]
		if next == 'x' || next == 'X' {
			s.pos += 2
			s.scanDigitRun(start, isHexDigit, "hex")
			s.emit(INT, start, s.pos)
			return
		}
		if next == 'b' || next == 'B' {
			s.pos += 2
			s.scanDigitRun(start, isBinDigit, "binary")
			s.emit(INT, start, s.pos)
			return
		}
		if next == 'o' || next == 'O' {
			s.pos += 2
			s.scanDigitRun(start, isOctDigit, "octal")
			s.emit(INT, start, s.pos)
			return
		}
	}

	// Decimal integer part.
	s.scanDigitRun(start, isDecDigit, "decimal")

	// Optional fractional part. A '.' followed by a digit means real;
	// a '.' followed by anything else (including another '.') is the
	// DOT or DOTDOT operator and belongs to the next token.
	if s.pos < len(s.src) && s.src[s.pos] == '.' &&
		s.pos+1 < len(s.src) && isDecDigit(s.src[s.pos+1]) {
		s.pos++ // consume '.'
		s.scanDigitRun(start, isDecDigit, "decimal")
		s.consumeExponent(start)
		s.emit(REAL, start, s.pos)
		return
	}

	// Exponent-only real: `1e38`, `1E-7`. The 2026-05 spec sweep made
	// the decimal point optional when an exponent is present. Look
	// ahead past an optional sign to ensure a digit follows; otherwise
	// the `e` is the start of an identifier (`1eight`).
	if s.pos < len(s.src) && (s.src[s.pos] == 'e' || s.src[s.pos] == 'E') &&
		hasExponentDigit(s.src, s.pos+1) {
		s.consumeExponent(start)
		s.emit(REAL, start, s.pos)
		return
	}

	s.emit(INT, start, s.pos)
}

// consumeExponent reads an `e[+/-]digits` exponent suffix starting at
// s.pos. Caller has already confirmed s.src[s.pos] is 'e' or 'E' (or
// no-op when not). numStart is the literal's start offset, used for
// diagnostic span anchoring inside scanDigitRun.
func (s *scanner) consumeExponent(numStart int) {
	if s.pos >= len(s.src) || (s.src[s.pos] != 'e' && s.src[s.pos] != 'E') {
		return
	}
	s.pos++ // consume 'e' / 'E'
	if s.pos < len(s.src) && (s.src[s.pos] == '+' || s.src[s.pos] == '-') {
		s.pos++
	}
	s.scanDigitRun(numStart, isDecDigit, "decimal")
}

// hasExponentDigit reports whether the byte run at position p is a
// valid exponent payload — at least one decimal digit after an
// optional `+` / `-` sign.
func hasExponentDigit(src []byte, p int) bool {
	if p < len(src) && (src[p] == '+' || src[p] == '-') {
		p++
	}
	return p < len(src) && isDecDigit(src[p])
}

// scanDigitRun consumes a maximal run of digits-with-underscores starting
// at s.pos. It emits diagnostics for leading/trailing/consecutive
// underscores and for empty digit runs (e.g. "0x" with no following digit).
// numStart is the start offset of the whole numeric literal, used for
// error reporting only.
func (s *scanner) scanDigitRun(numStart int, ok func(byte) bool, name string) {
	runStart := s.pos
	if s.pos < len(s.src) && s.src[s.pos] == '_' {
		s.errorf(s.pos, "E_LEX_NUM_UNDERSCORE", "%s literal starts with underscore", name)
	}
	prevUnder := false
	for s.pos < len(s.src) {
		c := s.src[s.pos]
		if c == '_' {
			if prevUnder {
				s.errorf(s.pos, "E_LEX_NUM_UNDERSCORE", "consecutive underscores in %s literal", name)
			}
			prevUnder = true
			s.pos++
			continue
		}
		if !ok(c) {
			break
		}
		prevUnder = false
		s.pos++
	}
	if prevUnder {
		s.errorf(s.pos-1, "E_LEX_NUM_UNDERSCORE", "%s literal ends with underscore", name)
	}
	if s.pos == runStart {
		s.errorf(numStart, "E0013", "%s literal has no digits", name)
	}
}

func isDecDigit(c byte) bool { return c >= '0' && c <= '9' }
func isHexDigit(c byte) bool {
	return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
}
func isBinDigit(c byte) bool { return c == '0' || c == '1' }
func isOctDigit(c byte) bool { return c >= '0' && c <= '7' }

// scanString consumes a "..." or f"..." literal, including triple-quoted
// """...""" / f"""...""" forms. The opening byte (s.src[s.pos]) is either
// '"' or 'f' (with the next byte being '"').
//
// Brava strings have NO backslash escapes. A literal double-quote inside an
// ordinary string is written "". The scanner consumes everything between
// the delimiters and emits STRING (or TRISTR for the triple-quoted form).
// The parser strips delimiters and processes the doubled-quote escape.
//
// A literal containing exactly one double-quote (`""""`) looks like the
// start of a triple-quoted string but is actually an ordinary string of
// length 1. We disambiguate by the spec rule: a triple-quoted string's
// opening `"""` must be the last non-whitespace on its line. If anything
// other than whitespace, a line comment, or a newline follows, the
// literal is treated as ordinary.
func (s *scanner) scanString(format bool) {
	start := s.pos
	if format {
		s.pos++ // consume 'f'
	}
	// We are now at the opening '"'.
	if s.pos+2 < len(s.src) && s.src[s.pos+1] == '"' && s.src[s.pos+2] == '"' &&
		s.tripleOpenAloneOnLine(s.pos+3) {
		s.scanTripleString(start)
		return
	}
	s.scanOrdinaryString(start)
}

// tripleOpenAloneOnLine reports whether the bytes from pos onward to the
// next newline contain only whitespace (or a line comment). Used to
// distinguish a real triple-quoted string from an ordinary string that
// happens to start with a doubled-quote escape.
func (s *scanner) tripleOpenAloneOnLine(pos int) bool {
	for pos < len(s.src) && s.src[pos] != '\n' {
		c := s.src[pos]
		if c == ' ' || c == '\t' || c == '\r' {
			pos++
			continue
		}
		if c == '-' && pos+1 < len(s.src) && s.src[pos+1] == '-' {
			return true
		}
		return false
	}
	return true
}

// scanOrdinaryString consumes "..." starting with the byte at s.pos == '"'.
// `start` is the start offset of the whole token (one before s.pos for f-strings).
func (s *scanner) scanOrdinaryString(start int) {
	s.pos++ // consume opening "
	reported := false
	badUTF8 := false
	for s.pos < len(s.src) {
		c := s.src[s.pos]
		if c == '\n' {
			s.errorf(start, "E0020", "unterminated string literal")
			s.emit(STRING, start, s.pos)
			return
		}
		if c == '"' {
			// Doubled quote? Then it's an escaped quote.
			if s.pos+1 < len(s.src) && s.src[s.pos+1] == '"' {
				s.pos += 2
				continue
			}
			s.pos++ // consume closing "
			s.checkLiteralNFC(start, s.pos, reported || badUTF8)
			s.emit(STRING, start, s.pos)
			return
		}
		// Validate UTF-8 lazily (one decode per non-ASCII byte). Bad
		// UTF-8 is reported but we still consume the byte and continue.
		if c >= utf8.RuneSelf {
			r, size := utf8.DecodeRune(s.src[s.pos:])
			if r == utf8.RuneError && size == 1 {
				s.errorf(s.pos, "E0021", "invalid UTF-8 in string literal")
				badUTF8 = true
			} else {
				s.checkLiteralRune(s.pos, r, &reported)
			}
			s.pos += size
			continue
		}
		s.checkLiteralRune(s.pos, rune(c), &reported)
		s.pos++
	}
	s.errorf(start, "E0020", "unterminated string literal")
	s.emit(STRING, start, s.pos)
}

// scanTripleString consumes a """...""" literal. We enter with s.pos at
// the first " of the opening delimiter (s.src[s.pos:s.pos+3] == `"""`).
// `start` is the start offset of the whole token (so the f-string prefix
// is included).
//
// Per the spec the opening """ must be the last non-whitespace on its
// line. The dispatch in scanString already verified this, so we do not
// re-check here. Indentation stripping is the parser's job; the scanner
// just captures the raw bytes verbatim and emits a single TRISTR token.
func (s *scanner) scanTripleString(start int) {
	s.pos += 3 // consume opening """
	reported := false
	badUTF8 := false
	// Scan forward looking for a line whose only non-whitespace is """
	// (followed by EOL or whitespace).
	for s.pos < len(s.src) {
		// At line start (after the opening line), check for closing.
		if s.atTripleClose() {
			baseline := s.baselineIndentAt(s.pos)
			s.pos += 3
			s.checkMultilineIndent(start, baseline)
			s.checkLiteralNFC(start, s.pos, reported || badUTF8)
			s.emit(TRISTR, start, s.pos)
			return
		}
		// Otherwise consume one byte (validating UTF-8 as we go).
		c := s.src[s.pos]
		if c >= utf8.RuneSelf {
			r, size := utf8.DecodeRune(s.src[s.pos:])
			if r == utf8.RuneError && size == 1 {
				s.errorf(s.pos, "E0021", "invalid UTF-8 in string literal")
				badUTF8 = true
			} else {
				s.checkLiteralRune(s.pos, r, &reported)
			}
			s.pos += size
			continue
		}
		// The line breaks of a multi-line string are its one exception
		// to R-03-LITERAL-4: LF, and CR when it begins a CRLF pair.
		lineBreak := c == '\n' || (c == '\r' && s.pos+1 < len(s.src) && s.src[s.pos+1] == '\n')
		if !lineBreak {
			s.checkLiteralRune(s.pos, rune(c), &reported)
		}
		s.pos++
	}
	s.errorf(start, "E0023", "unterminated triple-quoted string")
	s.emit(TRISTR, start, s.pos)
}

// checkLiteralRune enforces R-03-LITERAL-4: a string literal holds
// printable code points and the space character (U+0020) — exactly
// unicode.IsPrint. A tab, any other whitespace, a format character or a
// control character is E_LITERAL_CHARACTER; those are written as named
// CodePoint members joined with `&`. One report per literal.
//
// unicode.IsPrint reads the Go toolchain's general-category tables. The
// edition is pinned with the NFC tables (§17.3, R-03-OPS_PURE-2):
// TestUnicodeEditionPinned fails when unicode.Version leaves
// nfc.UnicodeVersion.
func (s *scanner) checkLiteralRune(pos int, r rune, reported *bool) {
	if *reported || unicode.IsPrint(r) {
		return
	}
	*reported = true
	s.errorf(pos, "E_LITERAL_CHARACTER",
		"string literal contains U+%04X, which is not a printable character; write it as a named CodePoint member joined with & (R-03-LITERAL-4)", r)
}

// checkLiteralNFC enforces R-03-LITERAL-5: the text of a string,
// format-string or glyph literal (src[start:end], delimiters included,
// which are ASCII and cannot change the verdict) is in Unicode
// Normalisation Form C, judged by the tables pinned in package nfc.
// skip is set when the literal already drew E0021 or
// E_LITERAL_CHARACTER: one report per literal.
func (s *scanner) checkLiteralNFC(start, end int, skip bool) {
	if skip || nfc.IsNFC(string(s.src[start:end])) {
		return
	}
	s.errorf(start, "E_LITERAL_NFC",
		"string literal is not in Unicode Normalisation Form C (Unicode %s); write the composed form, e.g. U+00E9 for U+0065 U+0301 (R-03-LITERAL-5)", nfc.UnicodeVersion)
}

// baselineIndentAt returns the column width (spaces + tabs as 1 each)
// of the leading whitespace on the physical line ending at pos. The
// caller passes the offset of the closing `"""`; we walk back to the
// last newline and count.
func (s *scanner) baselineIndentAt(pos int) int {
	p := pos - 1
	for p >= 0 && s.src[p] != '\n' {
		p--
	}
	indent := 0
	for q := p + 1; q < pos; q++ {
		if s.src[q] != ' ' && s.src[q] != '\t' {
			break
		}
		indent++
	}
	return indent
}

// checkMultilineIndent validates that every content line of a triple-
// quoted string starting at offset start has at least baseline columns
// of leading whitespace (R-03-MULTI-5 / §3.5). The opening `"""` line
// and the closing-line are excluded. The first line offending emits a
// single E_MULTILINE_INDENT diagnostic.
func (s *scanner) checkMultilineIndent(start, baseline int) {
	openLineEnd := start
	for openLineEnd < len(s.src) && s.src[openLineEnd] != '\n' {
		openLineEnd++
	}
	lineStart := openLineEnd + 1
	for lineStart < s.pos {
		lineEnd := lineStart
		for lineEnd < s.pos && s.src[lineEnd] != '\n' {
			lineEnd++
		}
		if !s.contentLineUnderIndented(lineStart, lineEnd, baseline) {
			lineStart = lineEnd + 1
			continue
		}
		s.errorf(lineStart, "E_MULTILINE_INDENT",
			"multi-line string content line indented less than the closing baseline")
		return
	}
}

// contentLineUnderIndented reports whether the line [lineStart,lineEnd)
// is a non-empty content line whose leading whitespace is shorter than
// baseline. Blank lines and the closing-`"""` line are skipped.
func (s *scanner) contentLineUnderIndented(lineStart, lineEnd, baseline int) bool {
	width := 0
	for q := lineStart; q < lineEnd; q++ {
		if s.src[q] != ' ' && s.src[q] != '\t' {
			break
		}
		width++
	}
	if lineStart+width >= lineEnd {
		return false
	}
	if lineEnd-lineStart >= width+3 &&
		s.src[lineStart+width] == '"' &&
		s.src[lineStart+width+1] == '"' &&
		s.src[lineStart+width+2] == '"' {
		return false
	}
	return width < baseline
}

// atTripleClose reports whether the bytes at s.pos start a closing """ that
// is preceded only by whitespace on the current line. The check walks
// backwards to the previous newline and forward to confirm the """ is alone
// on the line.
func (s *scanner) atTripleClose() bool {
	if s.pos+2 >= len(s.src) {
		return false
	}
	if s.src[s.pos] != '"' || s.src[s.pos+1] != '"' || s.src[s.pos+2] != '"' {
		return false
	}
	// Walk back to start of line; everything must be whitespace.
	p := s.pos - 1
	for p >= 0 && s.src[p] != '\n' {
		if s.src[p] != ' ' && s.src[p] != '\t' && s.src[p] != '\r' {
			return false
		}
		p--
	}
	return true
}

// scanChar consumes a character literal. The grammar is:
//
//	'C'  -- single character
//	''''  -- single quote (the inner '' is the escaped form)
//
// Caller has verified s.src[s.pos] == '\”.
func (s *scanner) scanChar() {
	start := s.pos
	// Finding #441 (R-01-CHAR_STR-5): Brava has no character literals —
	// the single quote is only the attribute tick. The literal is still
	// consumed (as before) so the rest of the line scans normally, but it
	// is an error: a one-glyph literal is written "A" and typed by its
	// context (a String, or a CodePoint / glyph member).
	s.errorf(start, "E_LEX_CHAR_LITERAL", "Brava has no character literals; write a one-glyph literal as \"A\" (a CodePoint member or a String, by context)")
	s.pos++ // consume opening '
	if s.pos >= len(s.src) {
		s.errorf(start, "E0030", "unterminated character literal")
		s.emit(CHAR, start, s.pos)
		return
	}
	// Doubled-quote form: ''''
	if s.src[s.pos] == '\'' && s.pos+1 < len(s.src) && s.src[s.pos+1] == '\'' {
		// We're at the first ' of ''. Need then a closing '.
		s.pos += 2
		if s.pos < len(s.src) && s.src[s.pos] == '\'' {
			s.pos++
			s.emit(CHAR, start, s.pos)
			return
		}
		s.errorf(start, "E0030", "unterminated character literal")
		s.emit(CHAR, start, s.pos)
		return
	}
	// Ordinary character (one rune).
	if s.src[s.pos] == '\n' {
		s.errorf(start, "E0030", "unterminated character literal")
		s.emit(CHAR, start, s.pos)
		return
	}
	if s.src[s.pos] >= utf8.RuneSelf {
		r, size := utf8.DecodeRune(s.src[s.pos:])
		if r == utf8.RuneError && size == 1 {
			s.errorf(s.pos, "E0021", "invalid UTF-8 in character literal")
		}
		s.pos += size
	} else {
		s.pos++
	}
	if s.pos < len(s.src) && s.src[s.pos] == '\'' {
		s.pos++
		s.emit(CHAR, start, s.pos)
		return
	}
	s.errorf(start, "E0030", "unterminated character literal")
	s.emit(CHAR, start, s.pos)
}

// scanPunct attempts to consume a punctuation or operator token at s.pos.
// It returns true if it consumed one. Multi-byte sequences (==, **, +=,
// **=, ?., ..) are matched greedily.
func (s *scanner) scanPunct() bool {
	c := s.src[s.pos]
	start := s.pos
	peek := func(off int) byte {
		if start+off < len(s.src) {
			return s.src[start+off]
		}
		return 0
	}
	switch c {
	case '+':
		if peek(1) == '=' {
			s.pos += 2
			s.emit(PLUS_EQ, start, s.pos)
			return true
		}
		s.pos++
		s.emit(PLUS, start, s.pos)
		return true
	case '-':
		if peek(1) == '=' {
			s.pos += 2
			s.emit(MINUS_EQ, start, s.pos)
			return true
		}
		s.pos++
		s.emit(MINUS, start, s.pos)
		return true
	case '*':
		if peek(1) == '*' && peek(2) == '=' {
			s.pos += 3
			s.emit(STARSTAR_EQ, start, s.pos)
			return true
		}
		if peek(1) == '*' {
			s.pos += 2
			s.emit(STARSTAR, start, s.pos)
			return true
		}
		if peek(1) == '=' {
			s.pos += 2
			s.emit(STAR_EQ, start, s.pos)
			return true
		}
		s.pos++
		s.emit(STAR, start, s.pos)
		return true
	case '/':
		if peek(1) == '=' {
			// /= — the compound divide-assign operator only. Inequality
			// is `<>` (below). Emit SLASH_EQ directly; a `/=` in
			// expression (comparison) position is rejected by the parser.
			s.pos += 2
			s.emit(SLASH_EQ, start, s.pos)
			return true
		}
		s.pos++
		s.emit(SLASH, start, s.pos)
		return true
	case '&':
		if peek(1) == '=' {
			s.pos += 2
			s.emit(AMP_EQ, start, s.pos)
			return true
		}
		s.pos++
		s.emit(AMP, start, s.pos)
		return true
	case '=':
		if peek(1) == '=' {
			s.pos += 2
			s.emit(EQEQ, start, s.pos)
			return true
		}
		if peek(1) == '>' {
			s.pos += 2
			s.emit(FAT_ARROW, start, s.pos)
			return true
		}
		s.pos++
		s.emit(EQ, start, s.pos)
		return true
	case '<':
		if peek(1) == '=' {
			s.pos += 2
			s.emit(LTEQ, start, s.pos)
			return true
		}
		// `<>` — Brava's sole inequality operator. Emits SLASHEQ, the
		// not-equal token that every downstream switch already handles.
		// (`/=` is compound divide-assign only and emits SLASH_EQ.)
		if peek(1) == '>' {
			s.pos += 2
			s.emit(SLASHEQ, start, s.pos)
			return true
		}
		s.pos++
		s.emit(LT, start, s.pos)
		return true
	case '>':
		if peek(1) == '=' {
			s.pos += 2
			s.emit(GTEQ, start, s.pos)
			return true
		}
		s.pos++
		s.emit(GT, start, s.pos)
		return true
	case '(':
		s.pos++
		s.emit(LPAREN, start, s.pos)
		return true
	case ')':
		s.pos++
		s.emit(RPAREN, start, s.pos)
		return true
	case '[':
		s.pos++
		s.emit(LBRACKET, start, s.pos)
		return true
	case ']':
		s.pos++
		s.emit(RBRACKET, start, s.pos)
		return true
	case ',':
		s.pos++
		s.emit(COMMA, start, s.pos)
		return true
	case '.':
		if peek(1) == '.' {
			s.pos += 2
			s.emit(DOTDOT, start, s.pos)
			return true
		}
		s.pos++
		s.emit(DOT, start, s.pos)
		return true
	case ':':
		s.pos++
		s.emit(COLON, start, s.pos)
		return true
	case '@':
		s.pos++
		s.emit(AT, start, s.pos)
		return true
	case '|':
		s.pos++
		s.emit(PIPE, start, s.pos)
		return true
	case '?':
		if peek(1) == '.' {
			// `?.` (safe navigation) was removed with value_or
			// (R-08-ONE-1, R-01-REMOVED-1): the `?` guard is the only
			// mechanism for absent values. Still tokenised so the
			// parser continues; the lexical rejection is the signal.
			s.errorf(start, "E_LEX_REMOVED_KEYWORD",
				"%q is a removed operator (use a `?` guard: `if x? ... end if`, R-08-ONE-1)", "?.")
			s.pos += 2
			s.emit(DOTQUESTION, start, s.pos)
			return true
		}
		s.pos++
		s.emit(QUESTION, start, s.pos)
		return true
	}
	return false
}
