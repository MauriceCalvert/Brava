package check

import "bravac/parse"

// ruleAttrExpr validates tick-attribute expressions per §2.9.
//
//   - `Count'first`, `Count'last`, `Count'count`, `Count'range` are
//     a compile error (R-02-ATTR-6, R-02-COUNT-9): Count has no
//     useful storable bound, so its scalar attributes do not exist.
//   - `expr'name` and `expr'ordinal` are valid only when the operand
//     is a literal enum variant (R-02-ATTR-8, R-02-ATTR-10). On a
//     value-typed expression, use the `Discrete.image` /
//     `Discrete.ordinal` package calls instead.
//   - `T'count` is a compile error when T is a real type — discrete-
//     type cardinality has no meaning on a real (R-02-ATTR-5).
//
// legalAttrNames is the closed §2.9 attribute set. 'bits is the
// Hardware width attribute (§17.27).
var legalAttrNames = map[string]bool{
	"first": true, "last": true, "range": true, "count": true,
	"digits": true, "name": true, "ordinal": true, "bits": true,
	"try":  true, // T'try(x), R-02-ATTR-12 (rule_try_attr.go)
	"code": true, // m'code, T'code(n), R-02-CODE-3 (rule_enum_glyph.go)
	// U'unit is a unit operand, erased before this pass (unit_erase.go);
	// one left over is not on a type parameter without a unit clause.
	"symbol": true, // U'symbol, a type parameter's format suffix (R-17-NUMBER-9)
}

func (c *checker) ruleAttrExpr(e *parse.AttrExpr) {
	if e == nil {
		return
	}
	// Finding #424: an unknown attribute name (`Mon'image`) silently
	// lowered to garbage (vZero or a segfaulting shape). The attribute
	// family is closed — reject anything outside it.
	if !legalAttrNames[e.Attr.Name] {
		c.errorf(e.Span, "E_ATTR",
			"unknown attribute '%s; the attribute set is 'first 'last 'range 'count 'digits 'name 'ordinal 'bits 'code 'try, and 'symbol on a type parameter (for a runtime value's name use Discrete.image; 'unit is the unit operand of a type parameter without a unit clause, R-02-UNIT-12)",
			e.Attr.Name)
		return
	}
	if e.Attr.Name == "symbol" && !c.isTypeParamName(e.X) {
		c.errorf(e.Span, "E_ATTR",
			"'symbol is defined on a type parameter, in the body of its function (R-17-NUMBER-9): a type's own unit is written by name")
		return
	}
	if id, ok := e.X.(*parse.IdentExpr); ok && id.Name.Name == "Count" {
		switch e.Attr.Name {
		case "first", "last", "count", "range":
			c.errorf(e.Span, "E_ATTR",
				"'%s is not defined on Count; commit to a named bounded subtype first",
				e.Attr.Name)
			return
		}
	}
	// R-02-COUNT-9 / R-02-ATTR-6: Integral has no bounds, so its scalar
	// attributes do not exist. The legacy alias `Integer` and the library
	// spelling `UniversalInteger` name the same type. Without this the
	// lowerer folded `Integral'first` to 0 while the prover (correctly)
	// models Integral as unbounded.
	if c.isIntegralTypeName(e.X) {
		switch e.Attr.Name {
		case "first", "last", "count", "range":
			c.errorf(e.Span, "E_ATTR",
				"'%s is not defined on Integral, which has no bounds (R-02-COUNT-9); commit to a named range type first",
				e.Attr.Name)
			return
		}
	}
	if e.Attr.Name == "count" && c.isRealType(e.X) {
		c.errorf(e.Span, "E_ATTR",
			"'count is only defined on discrete types, not on real types")
		return
	}
	if e.Attr.Name == "count" && c.isStringType(e.X) {
		c.errorf(e.Span, "E_ATTR",
			"'count is not defined on String; String is unbounded in length")
		return
	}
	if (e.Attr.Name == "name" || e.Attr.Name == "ordinal") && c.isRuntimeValue(e.X) {
		c.errorf(e.Span, "E_ATTR",
			"'%s is only valid on a literal enum variant; for a runtime value use Discrete.%s",
			e.Attr.Name, e.Attr.Name)
	}
}

// isTypeParamName reports whether e names a type parameter.
func (c *checker) isTypeParamName(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym := c.cr.Refs[id]
	return sym != nil && sym.Kind == SymTypeParam
}

// isIntegralTypeName reports whether e names the built-in unbounded
// Integral (spelled `Integral`, `Integer` or `UniversalInteger`), not a
// user type that shadows the name nor a wide or word range.
func (c *checker) isIntegralTypeName(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	switch id.Name.Name {
	case "Integral", "Integer", "UniversalInteger":
	default:
		return false
	}
	sym := c.cr.Refs[id]
	if sym == nil {
		return true
	}
	return sym.Kind == SymType && sym.Type == typeIntegral
}

// isRealType reports whether the operand resolves to a real type
// (either approximate or exact-decimal). The check follows an
// IdentExpr through Refs to its type symbol.
func (c *checker) isRealType(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil || sym.Kind != SymType {
		return false
	}
	if sym.Type == nil {
		return false
	}
	return sym.Type.Kind == TkReal || sym.Type.Kind == TkDecimal
}

// isStringType reports whether the operand is the built-in String
// type name (not an instance of String). Used to reject `String'count`
// which is meaningless: String is unbounded in length.
func (c *checker) isStringType(e parse.Expr) bool {
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	if id.Name.Name != "String" {
		return false
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil {
		// Unresolved bare name `String` — still treat as the type.
		return true
	}
	return sym.Kind == SymType
}

// isRuntimeValue reports whether e is a read of a runtime binding —
// a parameter, local, or field — as opposed to a literal access to
// a constant (e.g. an enum or union variant). The check is
// conservative: only IdentExpr nodes that resolve to a SymVariable
// count; unresolved names and constants are treated as "not a
// runtime value" so the 'name rule does not over-reject names the
// resolver hasn't registered (e.g. bare union variants).
func (c *checker) isRuntimeValue(e parse.Expr) bool {
	if m, ok := e.(*parse.MemberExpr); ok {
		// A field read (`status.state`) is a run-time value; `Pkg.Variant`
		// and `Type.Variant` name a literal (finding #1075: a field's
		// 'name read as 0).
		obj, ok := m.Object.(*parse.IdentExpr)
		if !ok {
			return true
		}
		sym := c.cr.Refs[obj]
		return sym != nil && (sym.Kind == SymVariable || sym.Kind == SymParameter)
	}
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return false
	}
	sym, ok := c.cr.Refs[id]
	if !ok || sym == nil {
		return false
	}
	return sym.Kind == SymVariable || sym.Kind == SymParameter
}
