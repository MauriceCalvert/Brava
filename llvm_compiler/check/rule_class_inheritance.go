package check

import "bravac/parse"

// ruleClassInheritance enforces R-07-DEF-2 / §7: there is no class
// inheritance. A class declaration whose `is` clause names another
// class (rather than a contract) is rejected with E_INHERITANCE.
func (c *checker) ruleClassInheritance(d *parse.ClassDecl) {
	if d == nil || len(d.Impls) == 0 {
		return
	}
	for _, ie := range d.Impls {
		name := simpleTypeName(ie)
		if name == "" {
			continue
		}
		sym := c.scope.Lookup(name)
		if sym == nil || sym.Type == nil {
			continue
		}
		if sym.Type.Kind == TkClass {
			c.errorf(parse.NodeSpan(ie), "E_INHERITANCE", // the `is` target (#620)
				"class %q cannot inherit from class %q; only contracts may follow `is`",
				d.Name.Name, name)
			return
		}
	}
}
