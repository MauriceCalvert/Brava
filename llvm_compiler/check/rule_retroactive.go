package check

import "bravac/parse"

// ruleRetroactive enforces R-06-RETRO-1 / R-07-PARAM-3 / §6.5: a
// generic type whose parameter is constrained by contract C may
// only be instantiated with a type that declares C at its own
// declaration site. Built-in types never declare a user contract,
// so instantiations like `JsonBox(String)` are rejected when
// JsonBox's parameter requires `JsonSerializable`.
func (c *checker) ruleRetroactive(typ parse.TypeExpr, span parse.Span) {
	pt, ok := typ.(*parse.ParamType)
	if !ok || len(pt.Args) == 0 {
		return
	}
	base := c.resolveTypeName(pt.Base)
	if base == nil {
		return
	}
	required := genericConstraintNames(c.cr, base)
	if len(required) == 0 {
		return
	}
	for i, arg := range pt.Args {
		if i >= len(required) {
			break
		}
		need := required[i]
		if need == "" {
			continue
		}
		argTI := c.resolveTypeName(arg)
		if !typeDeclaresContract(c.cr, argTI, need) {
			c.errorf(parse.NodeSpan(arg), "E_CONTRACT_MISSING", // the type argument (#620)
				"type %q does not declare contract %q",
				simpleTypeName(arg), need)
			return
		}
	}
}

// genericConstraintNames returns the source-declared contract name for
// each type parameter of base, or "" for unconstrained parameters.
// Built-in generics (List, Map, Set) have no source-declared
// constraints and produce an empty slice.
func genericConstraintNames(cr *CheckResult, base *TypeInfo) []string {
	switch d := cr.DeclForType(base).(type) {
	case *parse.ClassDecl:
		return paramConstraintNames(d.Params)
	case *parse.GroupDecl:
		return paramConstraintNames(d.Params)
	}
	return nil
}

// paramConstraintNames pulls the constraint contract name from each
// type-parameter declaration. Unconstrained params produce "".
func paramConstraintNames(params []parse.TypeParam) []string {
	if len(params) == 0 {
		return nil
	}
	out := make([]string, len(params))
	for i, p := range params {
		if p.Constraint == nil {
			continue
		}
		nt, ok := p.Constraint.(*parse.NamedType)
		if !ok || len(nt.Name) == 0 {
			continue
		}
		out[i] = nt.Name[len(nt.Name)-1].Name
	}
	return out
}

// typeDeclaresContract reports whether the type information for an
// argument advertises the named contract. A class declares a
// contract by listing it in `is C1, C2`; a group via its derives
// clause; a built-in via the standard set (e.g. String is
// Equatable, Comparable, Formattable but not user contracts).
func typeDeclaresContract(cr *CheckResult, arg *TypeInfo, name string) bool {
	if arg == nil || name == "" {
		return false
	}
	if isBuiltinContractFor(arg, name) {
		return true
	}
	if arg.Kind == TkSequence && (name == "Equatable" || name == "Comparable") {
		// a List is Equatable / Comparable when its elements are, a group
		// or class element by its own declaration, to any depth (R-17-LIST-5,
		// R-17-LIST-9; finding #1580)
		if el := seqElementType(arg); el != nil && el.Kind != TkBad && el.Kind != TkTypeParam {
			return typeDeclaresContract(cr, el, name)
		}
	}
	if arg.Kind == TkClass {
		for _, n := range arg.ContractNames {
			if n == name {
				return true
			}
		}
	}
	switch d := cr.DeclForType(arg).(type) {
	case *parse.ClassDecl:
		for _, ie := range d.Impls {
			if simpleTypeName(ie) == name {
				return true
			}
		}
	case *parse.GroupDecl:
		if d.Derives == nil {
			return false
		}
		for _, di := range d.Derives.Contracts {
			if simpleTypeName(di.Contract) == name {
				return true
			}
		}
	}
	return false
}

// isBuiltinContractFor reports whether a built-in type satisfies a
// built-in contract. Only the universally-true cases are encoded
// here; anything user-defined falls through to the source-decl path.
func isBuiltinContractFor(arg *TypeInfo, contract string) bool {
	if arg.Kind == TkSequence && (contract == "Equatable" || contract == "Comparable") {
		// a List is Equatable / Comparable when its elements are
		// (R-17-LIST-5, R-17-LIST-9); a String is List(CodePoint)
		if el := seqElementType(arg); el != nil && el.Kind != TkBad && el.Kind != TkTypeParam {
			return isBuiltinContractFor(el, contract)
		}
	}
	switch contract {
	case "Equatable":
		switch arg.Kind {
		case TkBoolean, TkIntegral, TkCountable, TkChar,
			TkByte, TkRange, TkEnum, TkDecimal:
			// (a delta type is exact: equal by value, FX8)
			return true
		case TkReal:
			// The bare `Real` typeReal singleton remains Equatable
			// (untyped float literals must work as Map keys / `==`
			// operands); named `digits N a..b` types do not.
			return !IsApproximate(arg)
		}
	case "Comparable":
		if modularOf(arg) != nil {
			// a circle has no order, whatever its numeric kind (R-02-MOD-8)
			return false
		}
		switch arg.Kind {
		case TkIntegral, TkCountable, TkChar, TkByte,
			TkRange, TkReal, TkDecimal:
			return true
		case TkEnum:
			// R-02-ENUM-5 (#431): `<` is opt-in on an enumeration.
			return arg.EnumComparable
		}
	case "Formattable":
		return true
	}
	return false
}

// classContractClosure names every contract class d satisfies: its `is`
// list plus, transitively, the contracts those compose (R-06-COMPOSE-1:
// a class satisfying MotorVehicle, `contract MotorVehicle is Vehicle`,
// satisfies Vehicle too). Contracts are looked up by name from scope.
func classContractClosure(d *parse.ClassDecl, scope *Scope) []string {
	var out []string
	seen := map[string]bool{}
	var add func(te parse.TypeExpr)
	add = func(te parse.TypeExpr) {
		name := simpleTypeName(te)
		if name == "" || seen[name] {
			return
		}
		seen[name] = true
		out = append(out, name)
		if scope == nil {
			return
		}
		nt, ok := te.(*parse.NamedType)
		if !ok || len(nt.Name) == 0 {
			return
		}
		for _, sym := range scope.LookupAll(name) {
			if cd, ok := sym.Decl.(*parse.ContractDecl); ok {
				for _, b := range cd.Bases {
					add(b)
				}
				break
			}
		}
	}
	for _, ie := range d.Impls {
		add(ie)
	}
	return out
}
