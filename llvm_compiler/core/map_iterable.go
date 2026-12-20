package core

import (
	"bravac/check"
	"bravac/parse"
)

// mapIterable supports the Map-backed Iterable of concrete Collections.KeyValue
// entries. The slot holds the source snapshot and each loop starts its own
// iterator. Other producers require separate representations.
func (t *translator) mapIterable(ti *check.TypeInfo) (source, entry *check.TypeInfo) {
	if t.proof || !check.IsIterableContract(t.cr, ti) {
		return nil, nil
	}
	entry = ti.Params[0]
	if entry == nil || entry.Kind != check.TkGroup || entry.GenericName != "KeyValue" ||
		len(entry.Params) != 2 || hasTypeParam(entry, map[*check.TypeInfo]bool{}) {
		return nil, nil
	}
	return &check.TypeInfo{Kind: check.TkCollection, Key: entry.Params[0], Value: entry.Params[1]}, entry
}

func (t *translator) mapIterableName(entry *check.TypeInfo) string {
	return "Iterable(KeyValue(" + t.argName(entry.Params[0]) + "," + t.argName(entry.Params[1]) + "))"
}

func (t *translator) bindMapIterable(e parse.Expr, entry *check.TypeInfo) T {
	src := t.typeOf(e)
	if _, other := t.mapIterable(src); other != nil {
		return t.expr(e)
	}
	if src != nil && src.Kind == check.TkCollection {
		if call, ok := e.(*parse.CallExpr); ok && t.isYieldCall(call) {
			t.unsupported(e, "a lazy yield producer in a Map-backed Iterable slot")
			return bad
		}
		return eRecord(t.mapIterableName(entry), []string{"source"}, []T{t.expr(e)})
	}
	t.unsupported(e, "a non-Map producer in a Map-backed Iterable slot")
	return bad
}

// queryToListSource returns the source of Query's explicit collection terminal.
func (t *translator) queryToListSource(c *parse.CallExpr) parse.Expr {
	if t.proof || !positionalArgs(c) {
		return nil
	}
	var value parse.Expr
	switch callee := c.Func.(type) {
	case *parse.IdentExpr:
		if callee.Name.Name == "to_list" && len(c.Args) == 1 {
			value = c.Args[0].Value
		}
	case *parse.MemberExpr:
		if callee.Member.Name == "to_list" && len(c.Args) == 0 {
			value = callee.Object
		}
	}
	if value == nil || !t.hasLibPkg("Query") || !t.queryOrderBuiltin(c) {
		return nil
	}
	return value
}

// mapIterableMaterializer leaves ordinary iteration and slot bindings Map-backed.
func (t *translator) mapIterableMaterializer(c *parse.CallExpr) (parse.Expr, *check.TypeInfo, *check.TypeInfo) {
	value := t.queryToListSource(c)
	if value == nil {
		return nil, nil, nil
	}
	source, entry := t.mapIterable(t.typeOf(value))
	return value, source, entry
}
