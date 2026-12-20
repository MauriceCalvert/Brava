package core

import (
	"bravac/check"
	"bravac/parse"
)

// projectionType: the type of a chain's projection `e` over elements of type
// elem, for the forms with no obligation (as the checker reads them): `it`, the
// chain's binder, a field of the element, or a field of `it` / the binder.
func (t *translator) projectionType(recv parse.Expr, e parse.Expr, elem *check.TypeInfo) *check.TypeInfo {
	binder := ""
	if bid, _, _, _, ok := t.queryBinder(recv); ok && bid != nil {
		binder = bid.Name.Name
	}
	field := func(name string) *check.TypeInfo {
		if elem.Kind != check.TkGroup && elem.Kind != check.TkClass {
			return nil
		}
		for _, f := range elem.Fields {
			if f.Name == name {
				return f.Type
			}
		}
		return nil
	}
	isElem := func(id *parse.IdentExpr) bool {
		return id.Name.Name == "it" || (binder != "" && id.Name.Name == binder)
	}
	switch x := e.(type) {
	case *parse.IdentExpr:
		if isElem(x) {
			return elem
		}
		return field(x.Name.Name)
	case *parse.MemberExpr:
		if id, ok := x.Object.(*parse.IdentExpr); ok && isElem(id) {
			return field(x.Member.Name)
		}
	}
	return nil
}
