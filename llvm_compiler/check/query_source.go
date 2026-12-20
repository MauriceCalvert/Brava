package check

import "bravac/parse"

// A Query function (§17.2) takes any Iterable: "LINQ-style operations on
// any Iterable type". Its declarations name the source `List(T)`; a
// source that is not a List — a Set, a range value, an object of an
// Iterable class, a String, a Map (its KeyValue(K, V) entries, R-17-MAP-9)
// — binds that parameter as the List of its elements, in its iteration
// order, which the lowering materialises where the source meets the call
// (FX7 #1190, FX8). querySourceView is the List type such a source stands
// for at the parameter.

// querySourceView returns List(E), E the element type of e's value, when
// e is an Iterable source that is not a List (a yield stream included:
// the checker types its call by the yield type); nil otherwise.
func (c *checker) querySourceView(e parse.Expr, at *TypeInfo) *TypeInfo {
	if at == nil || at.Kind == TkBad || at.Kind == TkTypeParam || at.Kind == TkContract {
		return nil
	}
	if call, ok := e.(*parse.CallExpr); ok {
		if fd := c.calleeDecl(call); fd != nil && fd.Yields {
			// A yield stream is the List of its yield type (R-11-YIELD-1);
			// the checker types the call by that type.
			if el := c.collElemOf(e); el != nil && el.Kind != TkBad {
				return &TypeInfo{Kind: TkSequence, Elem: el, Params: []*TypeInfo{el}}
			}
			return nil
		}
	}
	v := LibraryCollectionView(at)
	var el *TypeInfo
	switch {
	case v.Kind == TkSequence:
		return nil
	case v.Kind == TkCollection:
		k, val := mapKeyValue(v)
		if k == nil || val == nil || k.Kind == TkBad || val.Kind == TkBad {
			return nil
		}
		el = c.keyValueType([]*TypeInfo{k, val})
		if el != nil {
			if c.cr.MapEntries == nil {
				c.cr.MapEntries = map[parse.Expr]*TypeInfo{}
			}
			c.cr.MapEntries[e] = el
		}
	case v.Kind == TkSet, IsText(v), IsRangeValue(v), v.Kind == TkClass:
		el = c.collElemOf(e)
	}
	if el == nil || el.Kind == TkBad {
		return nil
	}
	return &TypeInfo{Kind: TkSequence, Elem: el, Params: []*TypeInfo{el}}
}

// isQuerySourceParam reports a `List(T)` parameter of a Query function.
func isQuerySourceParam(cand *Symbol, pt *TypeInfo) bool {
	if pt == nil || cand == nil || !InCorePackage(cand, "Query") {
		return false
	}
	v := LibraryCollectionView(pt)
	return v != nil && v.Kind == TkSequence
}

// callArgType is the type argument i of call has at cand's parameter pt:
// its own, or the List a Query source stands for (querySourceView).
func (c *checker) callArgType(call *parse.CallExpr, i int, cand *Symbol, pt *TypeInfo) *TypeInfo {
	a := call.Args[i].Value
	at := c.cr.TypeOf[a]
	if isQuerySourceParam(cand, pt) {
		if v := c.querySourceView(a, at); v != nil {
			return v
		}
	}
	return at
}
