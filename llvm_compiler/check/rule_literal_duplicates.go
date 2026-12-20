package check

import (
	"strconv"
	"strings"

	"bravac/parse"
)

// ruleLiteralDuplicates (finding #423, R-07-LIT-11): two elements of a
// `Set` literal, or two keys of a `Map` literal, that are equal
// compile-time constants are E_DUPLICATE_KEY — almost always a typo the
// compiler can see. Constants here: integer / real / string literals,
// named numbers (folded), Boolean and enumeration literals (bare or
// qualified). Computed duplicates are run-time behaviour (R-07-LIT-12 /
// -13), handled by the lowering.
func (c *checker) ruleLiteralDuplicates(call *parse.CallExpr) {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || (id.Name.Name != "Set" && id.Name.Name != "Map") {
		return
	}
	isMap := id.Name.Name == "Map"
	seen := map[string]bool{}
	for _, a := range call.Args {
		var key string
		var span parse.Span
		switch {
		case isMap && a.KeyExpr != nil:
			key, ok = c.constKey(a.KeyExpr)
			span = parse.NodeSpan(a.KeyExpr)
		case isMap && (a.KeyText || a.Name.Name != ""):
			key, ok = literalKeyText(a), true
			span = a.Name.Span
		case !isMap && a.Name.Name == "":
			key, ok = c.constKey(a.Value)
			span = parse.NodeSpan(a.Value)
		default:
			ok = false
		}
		if !ok {
			continue
		}
		if seen[key] {
			what := "element"
			if isMap {
				what = "key"
			}
			c.errorf(span, "E_DUPLICATE_KEY",
				"duplicate constant %s in a %s literal (R-07-LIT-11)", what, id.Name.Name)
			return
		}
		seen[key] = true
	}
}

// literalKeyText normalises a Map literal's token key (`"a" = …`,
// `1 = …`, `Monday = …`) for comparison.
func literalKeyText(a parse.Argument) string {
	t := a.Name.Name
	if t != "" && (t[0] >= '0' && t[0] <= '9') {
		if strings.ContainsAny(t, ".eE") {
			return "r:" + strings.ReplaceAll(t, "_", "")
		}
		return "i:" + strconv.FormatInt(parseIntLit(t), 10)
	}
	return "n:" + t
}

// constKey folds e to a comparable constant key; ok=false when e is not
// a compile-time constant this rule decides.
func (c *checker) constKey(e parse.Expr) (string, bool) {
	switch x := e.(type) {
	case *parse.StringLiteral:
		if x.IsFmt {
			return "", false
		}
		return "s:" + x.Text, true
	case *parse.BoolLit:
		if x.Val {
			return "n:TRUE", true
		}
		return "n:FALSE", true
	case *parse.IdentExpr:
		sym := c.cr.Refs[x]
		if sym == nil || sym.Kind != SymConstant {
			return "", false
		}
		// A typed package constant (`LOW: Small = 3`) is a named
		// constant: its folded initialiser is its key (R-07-LIT-11;
		// finding #1147). Cycles are E_RECURSION (R-12-CONST-3); the
		// depth bound keeps this fold total regardless.
		if cd, ok := sym.Decl.(*parse.ConstDecl); ok && cd.Typ != nil && cd.Init != nil {
			if c.constKeyDepth > 32 {
				return "", false
			}
			c.constKeyDepth++
			defer func() { c.constKeyDepth-- }()
			return c.constKey(cd.Init)
		}
		if td, ok := sym.Decl.(*parse.TypeDecl); ok {
			if _, isEnum := td.Body.(*parse.EnumType); isEnum {
				return "n:" + x.Name.Name, true
			}
			return "", false
		}
	case *parse.MemberExpr:
		if obj, ok := x.Object.(*parse.IdentExpr); ok {
			if sym := c.cr.Refs[obj]; sym != nil && sym.Kind == SymType && sym.Type != nil && sym.Type.Kind == TkEnum {
				return "n:" + x.Member.Name, true
			}
		}
		return "", false
	}
	used := false
	if v, ok := c.staticRat(e, &used, 0); ok {
		if v.IsInt() {
			return "i:" + v.Num().String(), true
		}
		return "q:" + v.RatString(), true
	}
	return "", false
}
