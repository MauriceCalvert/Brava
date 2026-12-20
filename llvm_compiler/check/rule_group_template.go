package check

import "bravac/parse"

// ruleGroupTemplate enforces R-04-TEMPLATE-2 / §4.1.2: the
// constructor-with-template form `Group(template, field = ...)`
// requires the template to be a value of the same group type. A
// template of a different group is rejected with E_TYPE.
func (c *checker) ruleGroupTemplate(call *parse.CallExpr) {
	if call == nil || len(call.Args) == 0 {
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
	first := call.Args[0]
	if first.Name.Name != "" {
		return
	}
	if len(call.Args) == 1 {
		return // no named-arg overrides means it's not the template form
	}
	tt := c.cr.TypeOf[first.Value]
	if tt == nil || tt.Kind == TkBad {
		return
	}
	if tt.Kind != TkGroup && tt.Kind != TkClass {
		return // first positional is a raw field value, not a template
	}
	// A group declared in another package: its TypeInfo is the one the
	// constructor's name resolves to (R-04-TEMPLATE-1).
	if sym := c.cr.Refs[id]; sym != nil && sym.Type != nil && sym.Type == tt {
		return
	}
	declSym, _ := c.cr.DeclForType(tt).(*parse.GroupDecl)
	if declSym == gd {
		return
	}
	// An instance of a parameterised group (`Bounded(Quantity)`) has no
	// Symbol of its own; compare its generic base with the target
	// (R-04-PARAM-3, finding #461).
	if base := c.cr.GenericBase(tt); base != nil {
		if bd, _ := c.cr.DeclForType(base).(*parse.GroupDecl); bd == gd {
			return
		}
	}
	if DisplayName(c.cr, tt) == gd.Name.Name {
		return
	}
	c.errorf(call.Span, "E_TYPE",
		"template for group %q must be a %q value; got %q",
		gd.Name.Name, gd.Name.Name, c.typeName(tt))
}
