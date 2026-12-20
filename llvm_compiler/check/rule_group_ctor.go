package check

import "bravac/parse"

// ruleGroupCtor enforces the group construction rules of §4.1 (findings
// #433 and earlier):
//
//   - R-04-NAMED-1 (E_FUNCTION_FORM): construction names every member it
//     supplies; a positional argument is rejected (ruling R7).
//   - R-04-TEMPLATE-1 / -3 (E_FUNCTION_FORM): `Group(from t, m = v, ...)`
//     copies t with changes; `from` comes first and at least one member
//     is named. (The template's type, R-04-TEMPLATE-2, is
//     ruleGroupTemplate's.)
//   - R-04-DEF-3 / R-04-OPT_NONE-1 (E_GROUP_MISSING_FIELD): without a
//     template, every member with no declared default is supplied — an
//     `@T` member included, which has no automatic default.
func (c *checker) ruleGroupCtor(call *parse.CallExpr) {
	if call == nil {
		return
	}
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok {
		return
	}
	gd := c.lookupGroupDecl(id.Name.Name)
	if gd == nil {
		return
	}
	template, named := false, 0
	for i, a := range call.Args {
		switch {
		case a.From && i == 0:
			template = true
		case a.From:
			c.errorf(call.Span, "E_FUNCTION_FORM",
				"`from` names the template and comes first in a construction of %s (R-04-TEMPLATE-1)",
				gd.Name.Name)
			return
		case a.Name.Name == "":
			c.errorf(call.Span, "E_FUNCTION_FORM",
				"a construction of group %s names every member it supplies (`member = value`); a positional argument is not allowed — copy with changes is `%s(from template, member = value)` (R-04-NAMED-1)",
				gd.Name.Name, gd.Name.Name)
			return
		default:
			named++
		}
	}
	if template {
		if named == 0 {
			c.errorf(call.Span, "E_FUNCTION_FORM",
				"`%s(from …)` names no member to change; an unchanged copy is the template itself (R-04-TEMPLATE-3)",
				gd.Name.Name)
		}
		return // the template supplies every member not named
	}
	given := callerNamedArgs(call)
	for _, f := range gd.Fields {
		if f.Default != nil {
			continue
		}
		if !given[f.Name.Name] {
			if _, isRef := f.Typ.(*parse.RefType); isRef {
				c.errorf(call.Span, "E_GROUP_MISSING_FIELD",
					"group constructor %q omits the optional member %q, which has no declared default; supply it or declare `= NONE` (R-04-OPT_NONE-1)",
					gd.Name.Name, f.Name.Name)
				return
			}
			c.errorf(call.Span, "E_GROUP_MISSING_FIELD",
				"group constructor %q omits required field %q",
				gd.Name.Name, f.Name.Name)
			return
		}
	}
}

// lookupGroupDecl resolves a bare type name to a GroupDecl, or nil if
// the name does not refer to a group.
func (c *checker) lookupGroupDecl(name string) *parse.GroupDecl {
	// a group named like its package (`Time` after `use Time`): the
	// package symbol stands for that group (namesakeType)
	sym := namesakeType(c.scope.Lookup(name))
	if sym == nil || sym.Decl == nil {
		return nil
	}
	gd, _ := sym.Decl.(*parse.GroupDecl)
	return gd
}
