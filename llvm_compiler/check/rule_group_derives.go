package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleGroupDerives enforces the built-in contract derivation rules
// for group types (R-04-CONTRACT-3 / -4 / -7). When a group declares
// `is Equatable` or `is Comparable(...)`, every member listed must
// itself satisfy the contract:
//
//   - Equatable forbids approximate-real members (R-04-CONTRACT-4).
//   - Comparable forbids Boolean members (R-04-CONTRACT-3,
//     R-04-CONTRACT-7) — Boolean is Equatable but not Comparable
//     per §6 built-in contract satisfaction.
//
// The rule predicate is structural: it walks the group's Derives
// clause, identifies each contract by name, and checks each member's
// type kind.
func (c *checker) ruleGroupDerives(d *parse.GroupDecl) {
	if d == nil || d.Derives == nil {
		return
	}
	sym := c.cr.Symbols[d]
	if sym == nil || sym.Type == nil {
		return
	}
	for _, item := range d.Derives.Contracts {
		name := derivedContractName(item)
		switch name {
		case "Equatable":
			c.checkEquatableMembers(d, sym.Type.Fields)
		case "Comparable":
			c.checkComparableMembers(d, item, sym.Type.Fields)
		}
	}
}

// derivedContractName returns the bare name of the contract a
// DerivesItem refers to ("Comparable", "Equatable", ...) or the
// empty string if the contract expression is something more exotic
// (parameterised, qualified).
func derivedContractName(item parse.DerivesItem) string {
	nt, ok := item.Contract.(*parse.NamedType)
	if !ok || len(nt.Name) == 0 {
		return ""
	}
	return nt.Name[len(nt.Name)-1].Name
}

// checkEquatableMembers fires when any member of the group is an
// IEEE-float real type — float types are not Equatable.
func (c *checker) checkEquatableMembers(d *parse.GroupDecl, fields []Field) {
	for _, f := range fields {
		if isApprox(f.Type) {
			c.errorf(groupFieldSpan(d, f.Name), "E_FLOAT_EQUALITY",
				"group %q derives Equatable but member %q is float; float types are not Equatable",
				d.Name.Name, f.Name)
			return
		}
		// Finding #417(b) / R-04-CONTRACT-3: a nested GROUP member must
		// itself derive Equatable — the derivation otherwise has no
		// member equality to delegate to, and the old lowering silently
		// pointer-compared the nested member.
		if f.Type != nil && f.Type.Kind == TkGroup {
			if !c.groupTypeDerives(f.Type, "Equatable") {
				c.errorf(groupFieldSpan(d, f.Name), "E_TYPE",
					"group %q derives Equatable but group member %q does not derive Equatable (every member must satisfy the listed contract, §4)",
					d.Name.Name, f.Name)
				return
			}
		}
	}
}

// groupTypeDerives reports whether ti's declaring GroupDecl lists the
// named contract in its derives clause. Unknown symbols (imported
// groups whose decl is not in this CheckResult) stay permissive.
func (c *checker) groupTypeDerives(ti *TypeInfo, contract string) bool {
	sym := c.cr.SymbolForType(ti)
	if sym == nil {
		return true
	}
	gd, ok := sym.Decl.(*parse.GroupDecl)
	if !ok {
		return true
	}
	if gd.Derives == nil {
		return false
	}
	for _, item := range gd.Derives.Contracts {
		if derivedContractName(item) == contract {
			return true
		}
	}
	return false
}

// checkComparableMembers fires when any of the named members has a
// type that is not Comparable. The set of non-Comparable built-ins
// is just Boolean per §6 (approximate real *is* Comparable but not
// Equatable). When the Comparable clause carries an explicit field
// list, only those fields are checked; otherwise every field is.
func (c *checker) checkComparableMembers(d *parse.GroupDecl, item parse.DerivesItem, fields []Field) {
	want := comparableFieldNames(item)
	for _, f := range fields {
		if len(want) > 0 && !want[f.Name] {
			continue
		}
		if !typeIsComparable(f.Type) {
			c.errorf(groupFieldSpan(d, f.Name), "E_TYPE",
				"group %q derives Comparable but member %q (%s) is not Comparable",
				d.Name.Name, f.Name, c.typeName(f.Type))
			return
		}
		// R-04-CONTRACT-7: a nested GROUP member listed in the clause
		// must itself derive Comparable — a group has no operations, so
		// derivation is the only way it satisfies the contract.
		if f.Type != nil && f.Type.Kind == TkGroup && !c.groupTypeDerives(f.Type, "Comparable") {
			c.errorf(groupFieldSpan(d, f.Name), "E_TYPE",
				"group %q derives Comparable but group member %q does not derive Comparable (every listed member must satisfy the contract, §4)",
				d.Name.Name, f.Name)
			return
		}
	}
}

// comparableFieldNames returns the set of field names listed in a
// `Comparable(field1, field2, ...)` derivation. Empty when the clause
// has no explicit list.
func comparableFieldNames(item parse.DerivesItem) map[string]bool {
	if len(item.Fields) == 0 {
		return nil
	}
	out := make(map[string]bool, len(item.Fields))
	for _, id := range item.Fields {
		out[id.Name] = true
	}
	return out
}

// isApprox reports whether a TypeInfo is an approximate-real type.
func isApprox(ti *TypeInfo) bool {
	return IsApproximate(ti)
}

// typeIsComparable reports whether a built-in type satisfies the
// Comparable contract (§6). Boolean is the only built-in that does
// not. Approximate-real IS Comparable.
func typeIsComparable(ti *TypeInfo) bool {
	if ti == nil {
		return true // unknown — be permissive
	}
	if ti.Kind == TkBoolean {
		return false
	}
	// An optional `@T` is neither Equatable nor Comparable: the §6.4
	// table lists no reference type, and `?` is the only test of one
	// (R-08-CHECK-5; finding #1005).
	if ti.Kind == TkRef {
		return false
	}
	// A range value has no order (R-06-BUILTIN-1, findings #1075, #1085).
	if IsRangeValue(ti) {
		return false
	}
	// R-02-ENUM-5 (#431): an enumeration is Comparable only when declared so.
	if ti.Kind == TkEnum && !ti.EnumComparable {
		return false
	}
	return true
}

// typeKindName returns a short name for diagnostic messages, using
// the same structural fallback that DisplayName falls back to when no
// Symbol is bound.
func typeKindName(ti *TypeInfo) string {
	return kindDisplayName(ti)
}

// ruleGroupEquality rejects `==` / `<>` on a group that does not list
// `Equatable` after `is` (finding #579). A group gets its `==` only by
// that declaration (R-04-CONTRACT-1, R-06-HASH-2), and groups are not
// among the types that satisfy Equatable without one (R-06-BUILTIN-1);
// the operators are otherwise undefined on it (R-04-CONTRACT-10).
func (c *checker) ruleGroupEquality(bin *parse.BinaryExpr) {
	if bin == nil || !isEqualityOp(bin.Op) {
		return
	}
	for _, side := range []parse.Expr{bin.Left, bin.Right} {
		t := c.narrowedExprType(side)
		if t == nil {
			continue
		}
		op := "=="
		if bin.Op == scan.SLASHEQ {
			op = "<>"
		}
		name := DisplayName(c.cr, t)
		switch {
		case t.Kind == TkGroup && !c.groupTypeDerives(t, "Equatable"):
			c.errorf(bin.Span, "E_CONTRACT_MISSING",
				"`%s` needs an Equatable operand; group %s does not list Equatable (write `group %s is Equatable`) (R-04-CONTRACT-10)",
				op, name, name)
			return
		case t.Kind == TkClass && !c.classTypeListsEquatable(t):
			c.errorf(bin.Span, "E_CONTRACT_MISSING",
				"`%s` needs an Equatable operand; class %s does not list Equatable (write `class %s is Equatable`) (R-07-CONTRACT-3)",
				op, name, name)
			return
		}
	}
}

// classTypeListsEquatable reports whether the class ti satisfies
// Equatable: its `is` clause names Equatable, directly or through a
// listed contract that composes it (finding #599). Classes are not
// among the types that satisfy Equatable by definition
// (R-06-BUILTIN-1); a class has `==` and `<>` exactly when it lists
// Equatable (R-06-HASH-1, R-07-CONTRACT-3). Brava has no reference
// identity (§17 Memory.ref_equals), so the operators are otherwise
// undefined on it. External classes (the compiler-provided
// collections) carry built-in equality and are not judged here.
func (c *checker) classTypeListsEquatable(ti *TypeInfo) bool {
	return c.classTypeListsContract(ti, "Equatable")
}

// classTypeListsContract reports whether the class ti lists the standard
// contract name (Equatable, Comparable) in its `is` clause, directly or
// through a listed contract that composes it. External classes carry
// their built-in contracts and are not judged here.
func (c *checker) classTypeListsContract(ti *TypeInfo, name string) bool {
	sym := c.cr.SymbolForType(ti)
	if sym == nil {
		if name == "Iterable" && ti != nil && ti.Kind == TkClass && len(ti.ContractNames) > 0 {
			// a class of an imported package: its declaration is not in
			// this unit; its `is` list closed over composed contracts
			// travels on the type (finding #1282). File.OsName lists
			// Equatable only, so it is no Iterable and binds to no String.
			for _, n := range ti.ContractNames {
				if n == name {
					return true
				}
			}
			return false
		}
		return true
	}
	cd, ok := sym.Decl.(*parse.ClassDecl)
	if !ok || cd.External {
		return true
	}
	seen := map[*TypeInfo]bool{}
	var reaches func(k *TypeInfo) bool
	reaches = func(k *TypeInfo) bool {
		if k == nil || seen[k] {
			return false
		}
		seen[k] = true
		if k == c.cr.BuiltinContracts[name] || DisplayName(c.cr, k) == name {
			return true
		}
		if c.cr.Contracts != nil {
			for _, b := range c.cr.Contracts.Bases[k] {
				if reaches(b) {
					return true
				}
			}
		}
		return false
	}
	for _, ie := range cd.Impls {
		if nt, ok := ie.(*parse.NamedType); ok && len(nt.Name) > 0 &&
			nt.Name[len(nt.Name)-1].Name == name {
			return true
		}
	}
	for _, k := range classContracts(cd, c.cr) {
		if reaches(k) {
			return true
		}
	}
	return false
}

// groupFieldSpan is the span of the member declaration named name — the
// offending member a derived-contract diagnostic reports (#620) — or the
// group declaration when it is not found.
func groupFieldSpan(d *parse.GroupDecl, name string) parse.Span {
	for _, fd := range d.Fields {
		if fd.Name.Name == name {
			return fd.Name.Span
		}
	}
	return d.Span
}
