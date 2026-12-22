package check

import "bravac/parse"

// typeNameAttrType is the type of `E'first` / `E'last` of an enumeration
// (finding #417) and of the attributes of a type parameter in the body of
// its function: `U'first` and `U'last` are values of U, `U'symbol` is the
// String a formatted quantity of U's instance ends with (R-17-NUMBER-9,
// R-17-FORMAT-6). nil for any other attribute.
func (c *checker) typeNameAttrType(x *parse.AttrExpr) *TypeInfo {
	if et := enumTypeAttr(c.cr, x, "first", "last"); et != nil {
		return et
	}
	id, ok := x.X.(*parse.IdentExpr)
	if !ok {
		return nil
	}
	sym := c.cr.Refs[id]
	if sym == nil || sym.Kind != SymTypeParam {
		return nil
	}
	switch x.Attr.Name {
	case "symbol":
		return typeString
	case "first", "last":
		return sym.Type
	}
	return nil
}
