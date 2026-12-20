package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleSeqOrderComparable enforces R-17-LIST-9 / §17.1.1: the ordering
// operators `<` `>` `<=` `>=` on a List require the element type to
// satisfy Comparable. `List(E: Comparable)` orders lexicographically
// over the natural element order; a List whose element is not
// Comparable has no element order to lift, so the comparison is
// rejected (E_CONTRACT_MISSING) rather than silently lowered to a
// meaningless i64-slot compare.
//
// The checker types every comparison as Boolean and resolves operator
// dispatch only in the lowerer (there is no general operator-to-
// constraint check), so this dedicated rule supplies the element
// constraint the same way ruleApproxEquality supplies the float `==`
// ban. Equality (`==` / `<>`) is intentionally not covered here — its
// element constraint (Equatable) is a separate surface.
func (c *checker) ruleSeqOrderComparable(bin *parse.BinaryExpr) {
	if bin == nil {
		return
	}
	switch bin.Op {
	case scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
	default:
		return
	}
	lt := c.cr.TypeOf[bin.Left]
	if lt == nil || lt.Kind != TkSequence {
		return
	}
	elem := seqElementType(lt)
	if elem == nil {
		return
	}
	if typeDeclaresContract(c.cr, elem, "Comparable") {
		return
	}
	c.errorf(bin.Span, "E_CONTRACT_MISSING",
		"ordering operators on a List require the element type to satisfy Comparable; %q does not",
		DisplayName(c.cr, elem))
}

// seqElementType returns the element TypeInfo of a sequence TypeInfo.
// The resolver records the type argument in Elem for some shapes and in
// Params[0] for parameterised instantiations, so check both (mirrors
// the lowerer's setElemType).
func seqElementType(ti *TypeInfo) *TypeInfo {
	if ti == nil {
		return nil
	}
	if ti.Elem != nil {
		return ti.Elem
	}
	if len(ti.Params) >= 1 {
		return ti.Params[0]
	}
	return nil
}
