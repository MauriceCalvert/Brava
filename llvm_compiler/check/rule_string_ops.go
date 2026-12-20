package check

import (
	"bravac/parse"
	"unicode/utf8"
)

// ruleStringReplaceEmpty enforces R-03-OPS_REPLACE-2 / §3.7.1: a
// `replace(s, old, new)` call whose `old` argument is a literal empty
// string is rejected at compile time. Searching for an empty
// substring has no well-defined replacement semantics.
func (c *checker) ruleStringReplaceEmpty(call *parse.CallExpr) {
	if !isCallToBuiltin(call, "replace") {
		return
	}
	if len(call.Args) < 2 {
		return
	}
	if isEmptyStringLiteral(call.Args[1].Value) {
		c.errorf(call.Span, "E_EMPTY",
			"replace: search string must not be empty")
	}
}

// ruleStringSplitEmpty enforces R-03-OPS_SPLIT-2 / §3.7.1: a
// `split(s, sep)` call whose `sep` argument is a literal empty string
// is rejected at compile time.
func (c *checker) ruleStringSplitEmpty(call *parse.CallExpr) {
	if !isCallToBuiltin(call, "split") {
		return
	}
	if len(call.Args) < 2 {
		return
	}
	if isEmptyStringLiteral(call.Args[1].Value) {
		c.errorf(call.Span, "E_EMPTY",
			"split: separator must not be empty")
	}
}

// ruleStringFromBytesUTF8 enforces R-03-OPS_BYTES-2 / §3.7: a
// `from_bytes(bs)` call whose argument is a List literal containing
// only byte literals is validated as UTF-8 at compile time. Invalid
// or incomplete UTF-8 is rejected with E_TYPE.
func (c *checker) ruleStringFromBytesUTF8(call *parse.CallExpr) {
	if !isCallToBuiltin(call, "from_bytes") {
		return
	}
	if len(call.Args) < 1 {
		return
	}
	inner, ok := call.Args[0].Value.(*parse.CallExpr)
	if !ok {
		return
	}
	if !isCallToBuiltin(inner, "List") {
		return
	}
	bytes := collectByteLiterals(inner)
	if bytes == nil {
		return
	}
	if !utf8.Valid(bytes) {
		c.errorf(call.Span, "E_TYPE",
			"from_bytes: literal byte sequence is not valid UTF-8")
	}
}

// collectByteLiterals returns the byte payload of a List literal call
// whose every argument is an integer literal in [0, 255]. Returns nil
// when any argument is non-literal or out of range — the rule then
// declines to fire and leaves runtime checking responsible.
func collectByteLiterals(list *parse.CallExpr) []byte {
	out := make([]byte, 0, len(list.Args))
	for _, a := range list.Args {
		lit, ok := a.Value.(*parse.IntLiteral)
		if !ok {
			return nil
		}
		v := parseIntLit(lit.Text)
		if v < 0 || v > 255 {
			return nil
		}
		out = append(out, byte(v))
	}
	return out
}

// isCallToBuiltin reports whether call's callee is a bare IdentExpr
// with the given name. Method-syntax (`s.replace(...)`) is treated as
// the same operation when the member name matches.
func isCallToBuiltin(call *parse.CallExpr, name string) bool {
	if call == nil {
		return false
	}
	if id, ok := call.Func.(*parse.IdentExpr); ok {
		return id.Name.Name == name
	}
	if m, ok := call.Func.(*parse.MemberExpr); ok {
		return m.Member.Name == name
	}
	return false
}

// isEmptyStringLiteral reports whether e is a plain `""` literal.
// Non-formatted (no Parts) and Text equal to `""` (the two delimiter
// quotes) characterise an empty literal.
func isEmptyStringLiteral(e parse.Expr) bool {
	sl, ok := e.(*parse.StringLiteral)
	if !ok || sl.IsFmt || sl.IsTriple {
		return false
	}
	return sl.Text == `""`
}
