package check

import "bravac/parse"

// checkKeyImpure enforces R-06-HASH-8 (finding #1315): a class's
// `equality_key` / `order_key` is a pure function with `panics none`,
// because derived `==` and `<` evaluate it once for each operand and must
// stay an equivalence and a total order. It runs after computePurity and
// computePanic, whose results it reads.
func (c *checker) checkKeyImpure() {
	var visit func(d parse.Node)
	visit = func(d parse.Node) {
		switch x := d.(type) {
		case *parse.PackageDecl:
			for _, m := range x.Decls {
				visit(m)
			}
		case *parse.ClassDecl:
			if x.External {
				return
			}
			for _, name := range []string{"equality_key", "order_key"} {
				fd := classMethod(x, name)
				if fd == nil || fd.Body == nil {
					continue
				}
				if pure, known := c.cr.PurityOf[fd]; known && !pure {
					c.errorf(fd.Name.Span, "E_KEY_IMPURE",
						"%s of class %q is impure; a key projection is a pure function of its argument (R-06-HASH-8)",
						name, x.Name.Name)
					continue
				}
				if len(c.cr.PanicOf[fd]) > 0 {
					c.errorf(fd.Name.Span, "E_KEY_IMPURE",
						"%s of class %q can panic; a key projection is `panics none` (R-06-HASH-8)",
						name, x.Name.Name)
				}
			}
		}
	}
	for _, d := range c.file.Decls {
		visit(d)
	}
}
