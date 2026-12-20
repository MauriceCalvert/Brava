package check

import "bravac/parse"

// Formattable operands (finding #568; R-03-FSTR-2, R-06-BUILTIN-1). An
// interpolation `{x}` uses a String as it is and inserts `to_string`
// for a Formattable value. The built-in Formattable types are the
// scalar ones R-06-BUILTIN-1 lists — integers, ranges, enumerations,
// CodePoint, String, the reals, Boolean — and a group or class is
// Formattable when it declares the contract (R-06-BUILTIN-3). A List,
// Set or Map is not: its interpolation, and the prelude `to_string` of
// it, is E_CONTRACT_MISSING. A List of a CodePoint subset is a String
// (R-02-SUBSET-3) and formats as one.

// notFormattableCollection reports whether ti is a built-in collection
// that R-06-BUILTIN-1 does not make Formattable.
func notFormattableCollection(ti *TypeInfo) bool {
	if ti == nil || IsText(ti) {
		return false
	}
	switch ti.Kind {
	case TkSequence:
		el := seqElementType(ti)
		return el == nil || el.Kind != TkChar
	case TkSet, TkCollection:
		return true
	}
	return false
}

// notFormattableUnion reports whether ti is a union that R-06-BUILTIN-1
// does not make Formattable: one with a data variant or a member type. A
// discrete union (only unit variants) is an enumeration and is Formattable.
func notFormattableUnion(ti *TypeInfo) bool {
	if ti == nil || ti.Kind != TkUnion {
		return false
	}
	for _, uc := range ti.Cases {
		if uc.Member || len(uc.Fields) > 0 {
			return true
		}
	}
	return false
}

// ruleFormattableOperand reports E_CONTRACT_MISSING when the value e,
// formatted by an interpolation or the prelude `to_string` (what names
// the use), is a collection, a union with data, or a group or class that
// does not declare Formattable.
func (c *checker) ruleFormattableOperand(e parse.Expr, what string) {
	ti := c.cr.TypeOf[e]
	if notFormattableUnion(ti) {
		c.errorf(parse.NodeSpan(e), "E_CONTRACT_MISSING",
			"%s of a %s: a union with data variants is not Formattable (R-03-FSTR-2, R-06-BUILTIN-1); format it in a `case` over its variants",
			what, c.bindTypeName(ti))
		return
	}
	if notFormattableCollection(ti) {
		c.errorf(parse.NodeSpan(e), "E_CONTRACT_MISSING",
			"%s of a %s: a collection is not Formattable (R-03-FSTR-2, R-06-BUILTIN-1); format its elements, e.g. with a loop or `join`",
			what, c.bindTypeName(ti))
		return
	}
	if ti != nil && (ti.Kind == TkClass || ti.Kind == TkGroup) && !c.formattableTI(ti) {
		// A group or class is Formattable only when it lists the
		// contract after `is` (R-06-BUILTIN-3); Formattable is never
		// derived (finding #2291: a class that is not was accepted and
		// the lowerer panicked).
		c.errorf(parse.NodeSpan(e), "E_CONTRACT_MISSING",
			"%s of a %s: the type does not declare Formattable (R-03-FSTR-2, R-06-BUILTIN-3); declare `is Formattable` with a `to_string`, or format its fields",
			what, c.bindTypeName(ti))
	}
}

// rulePreludeToString applies ruleFormattableOperand to the argument of
// a `to_string(x)` call that no declared overload claims: the prelude
// form, which formats x as an interpolation does.
func (c *checker) rulePreludeToString(call *parse.CallExpr) {
	id, ok := call.Func.(*parse.IdentExpr)
	if !ok || id.Name.Name != "to_string" || len(call.Args) != 1 {
		return
	}
	if ov := c.cr.Overload[call]; ov != nil && ov.Decl != nil {
		return
	}
	if sym := c.cr.Refs[id]; sym != nil && sym.Decl != nil && c.cr.Overload[call] == nil {
		// A declared to_string the checker did not resolve: leave it.
		if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && len(fd.Params) == 1 {
			if pt := sym.Type; pt != nil && len(pt.Params) == 1 && c.bindCompatible(call.Args[0].Value, c.cr.TypeOf[call.Args[0].Value], pt.Params[0]) {
				return
			}
		}
	}
	c.ruleFormattableOperand(call.Args[0].Value, "to_string")
}
