package check

import "bravac/parse"

// logicPanicGroups / fatalPanicGroups are the catalogue groups whose
// class (R-15-CAT-6) makes them uncatchable, so a `panics` clause may not
// list them: logic panics are proven absent, fatal panics end the process.
var logicPanicGroups = map[string]bool{
	"RangeOverflow": true, "DivisionByZero": true, "IndexOutOfRange": true,
	"EmptyCollection": true, "StepZero": true, "AssertError": true,
}

// LogicPanicGroup reports the name of the logic-class catalogue group
// (R-15-CAT-6) whose value form ti is, or "" when ti is none: the proof
// layer treats an explicit `panic` of such a value as an obligation.
func LogicPanicGroup(ti *TypeInfo) string {
	if ti == nil {
		return ""
	}
	for n, vf := range panicCatalogueValueForms() {
		if vf == ti && logicPanicGroups[n] {
			return n
		}
	}
	return ""
}

// IsLogicPanicGroup reports whether name is a logic-class catalogue group
// (R-15-CAT-6).
func IsLogicPanicGroup(name string) bool { return logicPanicGroups[name] }

var fatalPanicGroups = map[string]bool{"ForeignFault": true, "KillTimeout": true}

// rulePanicsClause enforces R-11-SEPARATE-3 (E_PANICS_CLAUSE) and
// R-11-SEPARATE-4 / R-12-IMPL-8 (E_SEPARATE_GENERIC):
//
//   - an `is separate` slot states its panic set in a mandatory `panics`
//     clause — `panics none` or `panics A | B` naming catchable types
//     (resource-class catalogue groups and user payload types); a logic-
//     or fatal-class group may not be listed, and `panics any` is
//     legal only on a function type;
//   - a `panics A | B` list (or `panics any`) on any other function
//     declaration is rejected; the empty `panics none` is accepted on
//     any function (grammar `panics_clause`, §16.8);
//   - a slot is monomorphic: no parameter or return is a generic
//     placeholder (`a: T: Comparable`).
func (c *checker) rulePanicsClause(fd *parse.FunctionDecl) {
	pc := fd.Panics
	if !fd.IsSeparate {
		if pc == nil {
			return
		}
		// The empty clause `panics none` is accepted on any function
		// (grammar `panics_clause`; the §16.8 export case); the list form
		// and `panics any` belong to slots and function types.
		if pc.None {
			return
		}
		c.errorf(pc.Span, "E_PANICS_CLAUSE",
			"function %q lists panic types in a `panics` clause but is not `is separate`: only a separate slot states "+
				"its panic set as a list; every other function's panic set is inferred (R-11-SEPARATE-3)", fd.Name.Name)
		return
	}
	if generic := separateGenericParam(fd); generic != "" {
		c.errorf(fd.Span, "E_SEPARATE_GENERIC",
			"`is separate` slot %q is generic (%s): a slot is monomorphic and takes concrete types only, "+
				"since a link-time provider cannot supply a body per instantiation (R-11-SEPARATE-4, R-12-IMPL-8)",
			fd.Name.Name, generic)
	}
	if pc == nil {
		c.errorf(fd.Span, "E_PANICS_CLAUSE",
			"`is separate` slot %q has no `panics` clause: write `panics none` or `panics A | B` "+
				"after the return type (R-11-SEPARATE-3)", fd.Name.Name)
		return
	}
	if pc.Any {
		c.errorf(pc.Span, "E_PANICS_CLAUSE",
			"`panics any` is legal only on a function type; `is separate` slot %q must list its panic types (R-11-SEPARATE-3)",
			fd.Name.Name)
		return
	}
	for _, t := range pc.Types {
		nt, ok := t.(*parse.NamedType)
		if !ok || len(nt.Name) == 0 {
			c.errorf(parse.NodeSpan(t), "E_PANICS_CLAUSE",
				"a `panics` clause lists panic types by name (R-11-SEPARATE-3)")
			continue
		}
		leaf := nt.Name[len(nt.Name)-1].Name
		switch {
		case logicPanicGroups[leaf]:
			c.errorf(parse.NodeSpan(t), "E_PANICS_CLAUSE",
				"`panics` lists %s, a logic-class panic: logic panics are proven absent and are never catchable (R-11-SEPARATE-3, R-15-CAT-6)", leaf)
		case fatalPanicGroups[leaf]:
			c.errorf(parse.NodeSpan(t), "E_PANICS_CLAUSE",
				"`panics` lists %s, a fatal-class panic: fatal faults are never catchable (R-11-SEPARATE-3, R-15-CAT-6)", leaf)
		case len(nt.Name) == 1 && c.scope != nil && c.scope.Lookup(leaf) == nil:
			c.errorf(parse.NodeSpan(t), "E_PANICS_CLAUSE",
				"`panics` lists %q, which names no panic type in scope (R-11-SEPARATE-3)", leaf)
		}
	}
}

// separateGenericParam returns a description of the first generic
// placeholder in a slot's signature, or "".
func separateGenericParam(fd *parse.FunctionDecl) string {
	for _, p := range fd.Params {
		if p.Typ == nil {
			return "parameter " + p.Name.Name + " is a type parameter"
		}
		if ct, ok := p.Typ.(*parse.ConstrainedType); ok {
			return "parameter " + p.Name.Name + " has the type parameter " + ct.Name.Name
		}
	}
	return ""
}

// SlotPanicTypes returns the leaf names a slot's `panics` clause lists
// (nil for `panics none` or no clause). Used by the provider conformance
// check (R-12-IMPL-7).
func SlotPanicTypes(fd *parse.FunctionDecl) []string {
	if fd == nil || fd.Panics == nil {
		return nil
	}
	var out []string
	for _, t := range fd.Panics.Types {
		if nt, ok := t.(*parse.NamedType); ok && len(nt.Name) > 0 {
			out = append(out, nt.Name[len(nt.Name)-1].Name)
		}
	}
	return out
}
