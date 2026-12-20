package check

import (
	"strings"

	"bravac/parse"
)

// R-20-JSON-8 (finding #1334, #1290): a `JsonNumber(value = s)` of the
// Json package's JsonValue is accepted only where s is proven to match the
// RFC 8259 number grammar. The proof layer has no string-pattern fact, so
// the checker proves the one case it can see, a string literal (or a
// constant initialised by one): the literal is matched against the
// grammar here, and a literal outside it is E_UNPROVEN. Any other text
// is E_UNPROVEN as well; it goes through `Json.number(text)`, which
// validates at run time and returns a Result.
//
// The Json package constructs JsonNumber from a lexed number token, which
// satisfies the grammar by construction, so a construction inside the
// package itself is exempt.

// jsonNumberCtor reports whether call constructs the JsonNumber variant of
// the Json package's JsonValue, and the package unit being checked is not
// the Json package.
func (c *checker) jsonNumberCtor(call *parse.CallExpr) bool {
	var tdSym *Symbol
	variant := ""
	switch f := call.Func.(type) {
	case *parse.IdentExpr:
		variant = f.Name.Name
		tdSym = c.cr.Refs[f]
	case *parse.MemberExpr:
		variant = f.Member.Name
		if obj, ok := f.Object.(*parse.IdentExpr); ok {
			tdSym = c.cr.Refs[obj]
		}
	}
	if variant != "JsonNumber" || tdSym == nil {
		return false
	}
	td, ok := tdSym.Decl.(*parse.TypeDecl)
	if !ok || td.Name.Name != "JsonValue" || tdSym.File == nil {
		return false
	}
	if _, ok := td.Body.(*parse.UnionTypeBody); !ok {
		return false
	}
	if filePackageName(tdSym.File) != "Json" {
		return false
	}
	return filePackageName(c.file) != "Json"
}

// filePackageName is the last name component of the file's package
// declaration, "" when it declares none.
func filePackageName(f *parse.File) string {
	if f == nil {
		return ""
	}
	for _, d := range f.Decls {
		if p, ok := d.(*parse.PackageDecl); ok && len(p.Name) > 0 {
			return p.Name[len(p.Name)-1].Name
		}
	}
	return ""
}

// ruleJsonNumber judges one construction call.
func (c *checker) ruleJsonNumber(call *parse.CallExpr) {
	if !c.jsonNumberCtor(call) || len(call.Args) != 1 {
		return
	}
	arg := call.Args[0]
	if arg.Name.Name != "" && arg.Name.Name != "value" {
		return // an unknown field: the constructor-argument rule reports it
	}
	text, ok := c.staticStringText(arg.Value, 0)
	if !ok {
		c.errorf(parse.NodeSpan(arg.Value), "E_UNPROVEN",
			"JsonNumber(value = ...) needs text proven to be a JSON number (RFC 8259 section 6): this text is not a literal; build it with Json.number(text), which returns a Result (R-20-JSON-8)")
		return
	}
	if !validJSONNumber(text) {
		c.errorf(parse.NodeSpan(arg.Value), "E_UNPROVEN",
			"JsonNumber(value = %q) is not a JSON number (RFC 8259 section 6): an optional minus, an integer part without a leading zero, an optional fraction and an optional exponent (R-20-JSON-8)", text)
	}
}

// staticStringText is the text of a plain string literal, or of a string
// constant initialised by one.
func (c *checker) staticStringText(e parse.Expr, depth int) (string, bool) {
	if depth > 8 {
		return "", false
	}
	switch x := e.(type) {
	case *parse.StringLiteral:
		if x.IsFmt || x.IsTriple || len(x.Text) < 2 {
			return "", false
		}
		for _, p := range x.Parts {
			if p.IsExpr {
				return "", false
			}
		}
		inner := x.Text[1 : len(x.Text)-1]
		return strings.ReplaceAll(inner, `""`, `"`), true
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym == nil || sym.Kind != SymConstant {
			return "", false
		}
		if cd, ok := sym.Decl.(*parse.ConstDecl); ok && cd.Init != nil {
			return c.staticStringText(cd.Init, depth+1)
		}
	}
	return "", false
}

// validJSONNumber matches s against RFC 8259 section 6:
// [-] (0 | [1-9][0-9]*) [. [0-9]+] [(e|E) [+|-] [0-9]+], the whole of s.
func validJSONNumber(s string) bool {
	i, n := 0, len(s)
	digits := func() int {
		start := i
		for i < n && s[i] >= '0' && s[i] <= '9' {
			i++
		}
		return i - start
	}
	if i < n && s[i] == '-' {
		i++
	}
	if i >= n {
		return false
	}
	if s[i] == '0' {
		i++
	} else if s[i] >= '1' && s[i] <= '9' {
		digits()
	} else {
		return false
	}
	if i < n && s[i] == '.' {
		i++
		if digits() == 0 {
			return false
		}
	}
	if i < n && (s[i] == 'e' || s[i] == 'E') {
		i++
		if i < n && (s[i] == '+' || s[i] == '-') {
			i++
		}
		if digits() == 0 {
			return false
		}
	}
	return i == n
}
