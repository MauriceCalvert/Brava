package check

import "bravac/parse"

// ruleRangeSubscript enforces R-09-IDX-1 and R-09-RANGE-2 (findings
// #443, #437): `[]` means exactly one element — one List position
// (strings included) or one Map key. Rejected with E_INDEX:
//
//   - a Range subscripted (`r[2]`): a Range is iterable, never indexable;
//     the k-th member is `r'first + k - 1` (#443);
//   - a range as the index (`items[2..8]`): write `slice(items, 2..8)`
//     (R-09-IDX-12);
//   - a List, Set, Range or Iterable as the index (`items[List(1, 5)]`):
//     write `items.at(keys)` (R-09-IDX-13) — unless the subscripted value
//     is a Map whose keys are themselves such values.
//
// `slice(...)` and `.at(...)` reach here as IndexExprs marked Via by the
// parser and are not checked by this rule.
func (c *checker) ruleRangeSubscript(ix *parse.IndexExpr) {
	if ix.Via == "slice" {
		c.ruleSliceShape(ix)
		return
	}
	if ix.Via != "" {
		return
	}
	if id, ok := ix.Array.(*parse.IdentExpr); ok && isRangeTypeExpr(declaredTypeExpr(c.cr, id)) {
		c.errorf(ix.Span, "E_INDEX",
			"%q is a Range, which is iterable but not indexable (R-09-RANGE-2); `[]` takes a List position or a Map key — the k-th member is %s'first + k - 1",
			id.Name.Name, id.Name.Name)
		return
	}
	if _, ok := ix.Index.(*parse.RangeExpr); ok {
		c.errorf(ix.Span, "E_INDEX",
			"`[]` takes one index or key, not a range; take a contiguous run with slice(xs, a..b) (R-09-IDX-1, R-09-IDX-12)")
		return
	}
	if c.isSelectionIndex(ix) {
		c.errorf(ix.Span, "E_INDEX",
			"`[]` takes one index or key, not a collection of them; select several with xs.at(keys) (R-09-IDX-1, R-09-IDX-13)")
	}
}

// isSelectionIndex reports whether ix's index is a collection or range
// of positions/keys rather than one position or key.
func (c *checker) isSelectionIndex(ix *parse.IndexExpr) bool {
	multi := false
	if id, ok := ix.Index.(*parse.IdentExpr); ok {
		te := declaredTypeExpr(c.cr, id)
		multi = isRangeTypeExpr(te) || isIterableTypeExpr(te)
	}
	idxTy := c.cr.TypeOf[ix.Index]
	if !multi && idxTy != nil {
		switch idxTy.Kind {
		case TkSequence, TkSet:
			multi = true
		}
	}
	if !multi {
		return false
	}
	// A Map keyed by collections takes a collection as its one key.
	if arrTy := c.cr.TypeOf[ix.Array]; arrTy != nil && arrTy.Kind == TkCollection {
		keyTy := arrTy.Key
		if keyTy == nil && len(arrTy.Params) > 0 {
			keyTy = arrTy.Params[0]
		}
		if keyTy == nil || idxTy == nil {
			return false
		}
		if keyTy.Kind == idxTy.Kind {
			// A List of the key type is a selection, not one key: a
			// List(String) over a Map(String, V) (finding #1692). Any
			// other index of the key's kind is the one key.
			return c.sameKeyShape(collectionElem(idxTy), keyTy, 0)
		}
	}
	return true
}

func isRangeTypeExpr(te parse.TypeExpr) bool {
	pt, ok := te.(*parse.ParamType)
	if !ok {
		return false
	}
	nt, ok := pt.Base.(*parse.NamedType)
	return ok && len(nt.Name) == 1 && nt.Name[0].Name == "Range"
}

// ruleSliceShape enforces R-09-IDX-12 (finding #1312): the run of a List
// or String is `slice(xs, a..b)`, of positions; the run of a Set or Map is
// `slice(m, lo, hi)`, two keys of the key type, inclusive.
func (c *checker) ruleSliceShape(ix *parse.IndexExpr) {
	arrTy := c.cr.TypeOf[ix.Array]
	if arrTy == nil {
		return
	}
	keyed := arrTy.Kind == TkSet || arrTy.Kind == TkCollection
	_, isRange := ix.Index.(*parse.RangeExpr)
	switch {
	case keyed && !ix.KeyPair:
		c.errorf(ix.Span, "E_INDEX",
			"the slice of a Set or Map takes two keys of the key type, `slice(m, lo, hi)`, inclusive, not a range (R-09-IDX-12)")
	case !keyed && ix.KeyPair && (arrTy.Kind == TkSequence || IsText(arrTy)):
		c.errorf(ix.Span, "E_INDEX",
			"the slice of a List or String takes a range of positions, `slice(xs, a..b)` (R-09-IDX-12)")
	case keyed && ix.KeyPair && !isRange:
		c.errorf(ix.Span, "E_INDEX", "slice(m, lo, hi) takes two keys (R-09-IDX-12)")
	default:
		// The ordered operations hand the order to the program, so they
		// need a key with `<`: an enumeration not declared Comparable has
		// a storage order and no `<` (R-07-BACKING-4, #2680).
		if keyed && ix.KeyPair && isRange {
			key := arrTy.Key
			if key == nil && len(arrTy.Params) >= 1 {
				key = arrTy.Params[0]
			}
			if arrTy.Kind == TkSet {
				key = collectionElem(arrTy)
			}
			if key != nil && key.Kind == TkEnum && !key.EnumComparable {
				c.errorf(ix.Span, "E_CONTRACT_MISSING",
					"slice(m, lo, hi) needs a key with `<`, and %s is an enumeration not declared Comparable; its storage order is declaration order and no operator (R-07-BACKING-4)",
					c.typeName(key))
			}
		}
	}
}

// collectionElem is the element type of a List or Set type, nil when it
// has none recorded.
func collectionElem(t *TypeInfo) *TypeInfo {
	if t == nil {
		return nil
	}
	if t.Elem != nil {
		return t.Elem
	}
	if len(t.Params) >= 1 {
		return t.Params[0]
	}
	return nil
}

// sameKeyShape reports whether a and b are the same key type: the same kind
// and display name, and for a List or Set the same element, to any depth.
func (c *checker) sameKeyShape(a, b *TypeInfo, depth int) bool {
	if a == nil || b == nil || depth > 8 || a.Kind != b.Kind || c.typeName(a) != c.typeName(b) {
		return false
	}
	if a.Kind == TkSequence || a.Kind == TkSet {
		ea, eb := collectionElem(a), collectionElem(b)
		return ea == nil || eb == nil || c.sameKeyShape(ea, eb, depth+1)
	}
	return true
}
