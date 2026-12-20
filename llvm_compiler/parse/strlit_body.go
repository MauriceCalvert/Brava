package parse

import "strings"

// The text a String literal denotes (shared by the lowerer and the
// compile-time evaluator so both read one definition, finding #1090).

// StringLiteralBody removes the leading `f` (format-string prefix) and
// the enclosing quotes or triple quotes, then unescapes `""` to `"`.
// For triple-quoted strings, also applies finding #48 M4 normalisation:
// CRLF→LF, opening/closing newline trim, baseline-indent strip per
// R-03-MULTI-4/-6/-7.
func StringLiteralBody(text string) string {
	s := text
	if len(s) > 0 && s[0] == 'f' {
		s = s[1:]
	}
	// Triple-quoted: strip three leading and three trailing quotes,
	// then normalise the multi-line content per §3.5. A triple-quoted
	// literal always spans lines (its opening `"""` ends its line,
	// R-03-MULTI-2) and an ordinary literal never does, so the newline
	// tells them apart: `""""""` and `""" """` are ordinary literals
	// whose doubled quotes denote `""` and `" "`.
	if strings.HasPrefix(s, `"""`) && strings.HasSuffix(s, `"""`) && len(s) >= 6 &&
		strings.Contains(s, "\n") {
		s = s[3 : len(s)-3]
		s = normaliseTripleBody(s)
		return strings.ReplaceAll(s, `""`, `"`)
	}
	if len(s) >= 2 && s[0] == '"' && s[len(s)-1] == '"' {
		s = s[1 : len(s)-1]
	}
	return strings.ReplaceAll(s, `""`, `"`)
}

// normaliseTripleBody applies the multi-line spec rules to the
// raw bytes between the opening and closing `"""` delimiters
// (finding #48 M4):
//
//   - CRLF / CR line endings are folded to LF (R-03-MULTI-7).
//   - The opening newline (first `\n` after the opening `"""`) is
//     dropped (R-03-MULTI-6 first half).
//   - The closing newline + baseline-indent whitespace (the `\n`
//     plus the indent before the closing `"""`) is dropped
//     (R-03-MULTI-6 second half, sets the baseline width).
//   - Up to `baseline` columns of leading whitespace are stripped
//     from every remaining content line (R-03-MULTI-4).
//
// The scanner already validated the structural shape: opening `"""`
// is the last non-whitespace on its line, closing `"""` is alone on
// its line, and no content line is shorter-indented than the
// baseline (R-03-MULTI-5 / E_MULTILINE_INDENT). Any malformed input
// returns the raw body unchanged so the lowerer stays defensive.
func normaliseTripleBody(body string) string {
	out, _ := NormaliseTripleBodyMap(body)
	return out
}

// NormaliseTripleBodyMap is normaliseTripleBody that also reports, for
// each byte k of the normalised text, the byte offset of its source in
// body, and at len(text) the offset one past the last kept byte. A
// triple-quoted format literal is split into parts after normalisation
// (R-03-MULTI-9, finding #1472) and maps each interpolation span back
// onto the file through it.
func NormaliseTripleBodyMap(body string) (string, []int) {
	// CRLF / CR to LF, one source offset per kept byte.
	buf := make([]byte, 0, len(body))
	idx := make([]int, 0, len(body)+1)
	for i := 0; i < len(body); i++ {
		c := body[i]
		if c == '\r' {
			if i+1 < len(body) && body[i+1] == '\n' {
				i++
			}
			c = '\n'
		}
		buf = append(buf, c)
		idx = append(idx, i)
	}
	idx = append(idx, len(body))
	text := string(buf)
	lastNL := strings.LastIndex(text, "\n")
	if lastNL < 0 {
		return text, idx
	}
	baseline := text[lastNL+1:]
	for i := 0; i < len(baseline); i++ {
		if baseline[i] != ' ' && baseline[i] != '\t' {
			return text, idx
		}
	}
	text = text[:lastNL]
	idx = idx[:lastNL+1]
	if strings.HasPrefix(text, "\n") {
		text = text[1:]
		idx = idx[1:]
	}
	blen := len(baseline)
	if blen == 0 {
		return text, idx
	}
	out := make([]byte, 0, len(text))
	oidx := make([]int, 0, len(text)+1)
	start := 0
	for {
		end := strings.IndexByte(text[start:], '\n')
		last := end < 0
		if last {
			end = len(text)
		} else {
			end += start
		}
		n := 0
		for start+n < end && n < blen && (text[start+n] == ' ' || text[start+n] == '\t') {
			n++
		}
		for k := start + n; k < end; k++ {
			out = append(out, text[k])
			oidx = append(oidx, idx[k])
		}
		if last {
			break
		}
		out = append(out, '\n')
		oidx = append(oidx, idx[end])
		start = end + 1
	}
	oidx = append(oidx, idx[len(text)])
	return string(out), oidx
}
