package check

import "bravac/parse"

// checkSubscriptStore types the value (and a Map's key) of a subscript
// store against the collection (finding #561). `s[i] = v` is
// `s = "[]="(s, i, v)` with `v: T` for a List(T) (§17.1.1), and
// `m[k] = v` is `m = put(m, k, v)` with `k: K`, `v: V` for a Map(K, V)
// (R-17-MAP-2): a value or key of another type is E_TYPE, as for any
// binding (R-02-CONV-1). lt is the type checkExpr gave the target; a
// precise element type was already bound by the caller.
func (c *checker) checkSubscriptStore(ix *parse.IndexExpr, rhs parse.Expr, lt *TypeInfo) {
	if _, isRange := ix.Index.(*parse.RangeExpr); isRange {
		return
	}
	at := c.cr.TypeOf[ix.Array]
	if at == nil {
		return
	}
	var elem, key *TypeInfo
	switch at.Kind {
	case TkSequence:
		if c.isGatherIndex(ix.Index) {
			return
		}
		elem = seqElementType(at)
	case TkCollection:
		key, elem = at.Key, at.Value
		if key == nil && len(at.Params) >= 1 {
			key = at.Params[0]
		}
		if elem == nil && len(at.Params) >= 2 {
			elem = at.Params[1]
		}
		if it := c.cr.TypeOf[ix.Index]; it != nil && it.Kind == TkSequence && !IsText(it) {
			return // a gather subscript (a String index is one key)
		}
	default:
		return
	}
	if key != nil && key.Kind != TkTypeParam {
		c.checkBinding(ix.Index, key, "map key")
	}
	if elem == nil || elem.Kind == TkTypeParam {
		return
	}
	if lt != nil && lt.Kind != TkBad {
		return // the caller bound the value to the precise element type
	}
	c.checkBinding(rhs, elem, "element store")
}
