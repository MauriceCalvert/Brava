package check

import (
	"bravac/parse"
	"bravac/scan"
)

// ruleUnionOp enforces R-05-NARROW-1 / §5.3.1 together with the
// 2026-06-07 operator decision (finding #277): the only operator valid
// directly on a union value is equality (`==` / `<>`). Every other
// operator requires narrowing the value to a specific variant via
// `case … when` first — a union value is a tagged box, and ordering /
// arithmetic across heterogeneous variants has no defined meaning.
//
// Equality is admitted when every member is Equatable (R-05-NARROW-1,
// R-05-CONTRACT-3): the lowerer compares the tags, then the payloads
// with each member's own equality (lower/union_eq.go). An approximate
// (`digits`) member, or a group that does not derive Equatable, has no
// equality and is rejected. A member whose own equality the lowerer
// does not compose (a class, a nested List, a Map or Set, a reference)
// is rejected rather than miscompiled — narrow first.
//
// Before #277 this rule gated on isComparisonOp and only checked the
// approximate-variant case. Until 2026-11-18 equality was limited to
// integer-scalar payloads (the tag + one i64 slot compare).
func (c *checker) ruleUnionOp(bin *parse.BinaryExpr) {
	if bin == nil {
		return
	}
	lt := c.unionOperandType(bin.Left)
	rt := c.unionOperandType(bin.Right)
	if lt == nil && rt == nil {
		return
	}
	if !isEqualityOp(bin.Op) {
		c.errorf(bin.Span, "E_UNION_OP_INCOMPLETE",
			"only equality (== / <>) is available directly on a union value; "+
				"narrow with `case … when` to use other operators (R-05-NARROW-1)")
		return
	}
	for _, ut := range []*TypeInfo{lt, rt} {
		if ut == nil {
			continue
		}
		if why := c.unionEqUnsupported(ut, map[*TypeInfo]bool{}); why != "" {
			c.errorf(bin.Span, "E_UNION_OP_INCOMPLETE",
				"equality on union %s requires every member to be Equatable: %s; "+
					"narrow with `case … when` first (R-05-NARROW-1)", c.typeName(ut), why)
			return
		}
	}
}

// unionOperandType returns e's (narrowing-aware) type when it is a
// union with resolved cases, else nil. Inside a `when M` arm the
// subject narrows to the member, so the member's own operators apply.
func (c *checker) unionOperandType(e parse.Expr) *TypeInfo {
	ti := c.narrowedExprType(e)
	if ti == nil || ti.Kind != TkUnion || len(ti.Cases) == 0 {
		return nil
	}
	return ti
}

// unionEqUnsupported returns "" when every member (every payload field
// of a variant) of union ut has an equality the lowerer composes, else
// a reason naming the offending member.
func (c *checker) unionEqUnsupported(ut *TypeInfo, seen map[*TypeInfo]bool) string {
	if seen[ut] {
		return ""
	}
	seen[ut] = true
	for _, uc := range ut.Cases {
		if uc.Member {
			if why := c.payloadEqUnsupported(uc.Type, seen); why != "" {
				return "member " + uc.Name + " " + why
			}
			continue
		}
		for _, f := range uc.Fields {
			if why := c.payloadEqUnsupported(f.Type, seen); why != "" {
				return "field " + uc.Name + "." + f.Name + " " + why
			}
		}
	}
	return ""
}

// payloadEqUnsupported mirrors lower.(*lowerer).emitPayloadEq.
func (c *checker) payloadEqUnsupported(ti *TypeInfo, seen map[*TypeInfo]bool) string {
	if ti == nil || ti.Kind == TkBad {
		return "has an unresolved type"
	}
	if isApprox(ti) {
		return "is approximate (IEEE-float), which has no canonical equality"
	}
	switch ti.Kind {
	case TkRange, TkIntegral, TkCountable, TkByte, TkBoolean, TkEnum, TkChar,
		TkDecimal:
		return ""
	case TkGroup:
		if !c.groupTypeDerives(ti, "Equatable") {
			return "is a group that does not derive Equatable"
		}
		return ""
	case TkUnion:
		if len(ti.Cases) == 0 {
			return "is a union whose members are not visible here"
		}
		if why := c.unionEqUnsupported(ti, seen); why != "" {
			return "(" + why + ")"
		}
		return ""
	case TkSequence:
		var et *TypeInfo
		if ti.Elem != nil {
			et = ti.Elem
		} else if len(ti.Params) > 0 {
			et = ti.Params[0]
		}
		if et != nil {
			switch et.Kind {
			case TkRange, TkIntegral, TkCountable, TkByte, TkBoolean, TkEnum, TkChar:
				return ""
			case TkSequence, TkSet, TkCollection, TkUnion, TkDecimal:
				// a List of Lists, Sets, Maps or unions compares
				// element-wise, each element by its own equality, to any
				// depth (R-17-LIST-5; finding #1580)
				if c.payloadEqUnsupported(et, seen) == "" {
					return ""
				}
			case TkGroup:
				if c.groupTypeDerives(et, "Equatable") {
					return ""
				}
			}
		}
		return "is a List whose elements' equality is not supported inside a union (implementation limit)"
	case TkSet, TkCollection:
		// a Set or Map compares by content (R-17-SET-5, R-17-MAP-6): its
		// elements, or keys and values, each by their own equality
		for _, part := range []*TypeInfo{seqElementType(ti), ti.Key, ti.Value} {
			if part == nil {
				continue
			}
			if why := c.payloadEqUnsupported(part, seen); why != "" {
				return "is a collection whose elements' equality is not supported inside a union (" + why + ")"
			}
		}
		if ti.Kind == TkCollection && ti.Key == nil && len(ti.Params) > 1 {
			for _, part := range ti.Params {
				if why := c.payloadEqUnsupported(part, seen); why != "" {
					return "is a collection whose elements' equality is not supported inside a union (" + why + ")"
				}
			}
		}
		return ""
	}
	return "has no equality supported inside a union (implementation limit)"
}

// isEqualityOp reports whether op is one of Brava's two equality
// operators: `==` (EQEQ) or `<>` (SLASHEQ, the sole inequality operator).
func isEqualityOp(op scan.TokenKind) bool {
	return op == scan.EQEQ || op == scan.SLASHEQ
}
