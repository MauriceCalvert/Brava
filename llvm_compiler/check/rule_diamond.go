package check

import "bravac/parse"

// ruleDiamond enforces R-06-DIAMOND-1 / §6.3.1: when a class
// implements two contracts that both supply a default for the same
// function name, the class must override the function. The rule
// fires on a ClassDecl whose Impls includes two or more contracts
// with overlapping default sets that the class does not declare
// itself.
func (c *checker) ruleDiamond(d *parse.ClassDecl) {
	if d == nil || len(d.Impls) < 2 {
		return
	}
	provided := classDeclMethodNames(d)
	contracts := classDeclContracts(d, c.cr)
	if len(contracts) < 2 {
		return
	}
	seen := make(map[string][]*TypeInfo)
	for _, ct := range contracts {
		for name, src := range c.cr.Contracts.Defaults[ct] {
			if provided[name] {
				continue
			}
			seen[name] = append(seen[name], src)
		}
	}
	for name, srcs := range seen {
		uniq := dedupTypeInfo(srcs)
		if len(uniq) < 2 {
			continue
		}
		c.errorf(parse.NodeSpan(d.Impls[0]), "E_NAME_AMBIGUOUS", // the contract list (#620)
			"class %q implements multiple contracts that default %q; override it explicitly",
			d.Name.Name, name)
		return
	}
}

// classDeclMethodNames mirrors classMethodNames but operates on the
// parse.ClassDecl directly so it works before TypeInfo wiring.
func classDeclMethodNames(d *parse.ClassDecl) map[string]bool {
	out := make(map[string]bool)
	for _, m := range d.Public {
		if fd, ok := m.(*parse.FunctionDecl); ok {
			out[fd.Name.Name] = true
		}
	}
	for _, m := range d.Private {
		if fd, ok := m.(*parse.FunctionDecl); ok {
			out[fd.Name.Name] = true
		}
	}
	return out
}

// classDeclContracts resolves d.Impls into the *TypeInfo entries the
// contract table is keyed by.
func classDeclContracts(d *parse.ClassDecl, cr *CheckResult) []*TypeInfo {
	if len(d.Impls) == 0 {
		return nil
	}
	pkg := classPackageScope(d, cr)
	out := make([]*TypeInfo, 0, len(d.Impls))
	for _, ie := range d.Impls {
		if ti := resolveContractRef(ie, pkg, cr); ti != nil {
			out = append(out, ti)
		}
	}
	return out
}
