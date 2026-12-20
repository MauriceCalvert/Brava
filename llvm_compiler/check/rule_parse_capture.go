package check

import (
	"strings"

	"bravac/parse"
)

// ruleParseCaptureDuplicate enforces R-17-PARSE-18 and the
// compile-time leg of R-17-PARSE-24 on a Parser constant: a capture name
// used twice (E_NAME_AMBIGUOUS) — the walk follows referenced constants —
// or a parser beyond the size limit (E_PARSER_TOO_LARGE), through
// checkParserDefects (rule_parse_build.go). A capture name is checkable
// when it is a plain String literal at the capture call; the run-time leg
// is build's Err(DuplicateCapture) (finding #490).
func (c *checker) ruleParseCaptureDuplicate(cd *parse.ConstDecl) {
	if cd == nil || cd.Init == nil || cd.Typ == nil {
		return
	}
	if !isNamedParamType(cd.Typ, "Parser") {
		return
	}
	c.checkParserDefects(cd.Init)
}

// captureNameOf returns the literal name argument of a Parser
// capture() call, the span of the name token, and ok=true. The
// recognised shapes are:
//
//   - `capture(p, name)` — bare call (IdentExpr "capture", two
//     positional args, the second being a StringLiteral with no
//     interpolation parts).
//   - `p.capture(name)` — chain-dot call (MemberExpr with member
//     "capture", one positional arg, a StringLiteral with no
//     interpolation parts).
//
// Non-literal name arguments and interpolated strings deliberately
// return ok=false: the rule's static check only applies when the
// name is syntactically constant. Named arguments (`name=...`) are
// also accepted by reading from the first matching named arg.
func captureNameOf(call *parse.CallExpr) (string, parse.Span, bool) {
	if call == nil {
		return "", parse.Span{}, false
	}
	switch fn := call.Func.(type) {
	case *parse.IdentExpr:
		if fn.Name.Name != "capture" {
			return "", parse.Span{}, false
		}
		return literalNameArg(call.Args, "name", 1)
	case *parse.MemberExpr:
		if fn.Member.Name != "capture" {
			return "", parse.Span{}, false
		}
		return literalNameArg(call.Args, "name", 0)
	}
	return "", parse.Span{}, false
}

// literalNameArg returns the literal string value of the named
// argument `argName`, or — when no argument carries that name —
// the positional argument at `posIdx`, provided the argument is
// a StringLiteral with no interpolation parts. Returns ok=false
// otherwise, including when the call has too few arguments to
// take a value at posIdx.
func literalNameArg(args []parse.Argument, argName string, posIdx int) (string, parse.Span, bool) {
	for i := range args {
		a := args[i]
		if a.Name.Name == argName {
			return stringLiteralValue(a.Value)
		}
	}
	if posIdx < 0 || posIdx >= len(args) {
		return "", parse.Span{}, false
	}
	if args[posIdx].Name.Name != "" {
		// The slot at posIdx is occupied by a named argument with
		// a different name; the spec-named "name" slot is absent.
		return "", parse.Span{}, false
	}
	return stringLiteralValue(args[posIdx].Value)
}

// stringLiteralValue returns the literal string content of a
// non-interpolated StringLiteral with the surrounding double-quote
// delimiters stripped and `""` un-escaped to `"`. f-strings,
// triple-quoted strings, and any other expression shape return
// ok=false — the rule's constant-name guarantee does not bind
// when the name is anything other than a plain string literal.
func stringLiteralValue(e parse.Expr) (string, parse.Span, bool) {
	sl, ok := e.(*parse.StringLiteral)
	if !ok {
		return "", parse.Span{}, false
	}
	if sl.IsFmt || sl.IsTriple {
		return "", parse.Span{}, false
	}
	s := sl.Text
	if len(s) >= 2 && s[0] == '"' && s[len(s)-1] == '"' {
		s = s[1 : len(s)-1]
	} else {
		return "", parse.Span{}, false
	}
	return strings.ReplaceAll(s, `""`, `"`), sl.Span, true
}

// isNamedParamType reports whether t is a ParamType whose base
// resolves to a NamedType with the given single-segment name.
// Used to recognise `Parser(Match)` and similar parameterised
// type declarations at the source level. Qualified bases
// (`Parse.Parser(Match)`) are not matched — the rule fires only
// on the bare-imported shape that the parse.brava `use Parse`
// pattern produces.
func isNamedParamType(t parse.TypeExpr, name string) bool {
	pt, ok := t.(*parse.ParamType)
	if !ok {
		return false
	}
	nt, ok := pt.Base.(*parse.NamedType)
	if !ok || len(nt.Name) != 1 {
		return false
	}
	return nt.Name[0].Name == name
}
