package core

import (
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// cyclicEnumCall gives the calls that count steps on a cyclic enumeration
// (R-02-CYCLIC-1, R-17-DISC-5; finding #2635 item 5) their results: all are
// total, so a call carries no obligation, and the result is the range its
// definition guarantees. `ahead(a, to = b)` is in 0..n-1 and
// `nearest(a, to = b)` in the centred residues, n being the member count of
// the enumeration (the period); `within` is a Boolean; `advance(v, k)` is a
// value of v's type, whatever k is.
func (t *translator) cyclicEnumCall(c *parse.CallExpr, short string) (T, bool) {
	if op := t.cr.ModularOps[c]; op != nil && op.Enum != nil {
		n := int64(len(op.Enum.EnumNames))
		if n == 0 {
			return nil, false
		}
		switch short {
		case "within":
			return eOpaque(tyBoolean, t.childTerms(c), "within on a cyclic enumeration", "", true), true
		case "ahead":
			return eOpaque(tyRange("", big.NewInt(0), big.NewInt(n-1)), t.childTerms(c), "ahead on a cyclic enumeration", "", true), true
		case "nearest":
			hi := n / 2
			return eOpaque(tyRange("", big.NewInt(hi-n+1), big.NewInt(hi)), t.childTerms(c), "nearest on a cyclic enumeration", "", true), true
		}
		return nil, false
	}
	if short == "advance" && len(c.Args) == 2 {
		if at := t.typeOf(c.Args[0].Value); at != nil && check.WrapsAtEnds(at) {
			return eOpaque(t.ty(at, c), t.childTerms(c), "advance on a type that wraps", "", true), true
		}
	}
	return nil, false
}
