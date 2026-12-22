package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// Collections operations with no core primitive (finding #1390): a persistent update of
// a Map, Set or List, and the views of a Map, are generated functions over the core's
// iterator, which visits a Map's or Set's entries in ascending key order and a List's in
// order (R-07-COLL-4), so each result is built in the order the library defines.

// libraryOp translates the call c of the bodiless Collections function `name`, or reports
// ok false for a call the table does not hold.
func (t *translator) libraryOp(c *parse.CallExpr, name string) (T, bool) {
	if t.proof || len(c.Args) == 0 {
		return nil, false
	}
	if name == "merge" && len(c.Args) == 3 && c.Args[2].Name.Name == "resolve" {
		return t.mergeResolve(c)
	}
	for _, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			return nil, false
		}
	}
	if name == "String.from_code_point" && len(c.Args) == 1 {
		// the text of one code point; a literal in 0..0x10_FFFF (a run-time argument would
		// need the range panic of the library)
		if n, ok := intLit(c.Args[0].Value); ok && n.Sign() >= 0 && n.Cmp(big.NewInt(0x10FFFF)) <= 0 {
			return t.cpText(eVal(valInt(n))), true
		}
		return nil, false
	}
	at := t.typeOf(c.Args[0].Value)
	if at == nil {
		return nil, false
	}
	args := make([]T, len(c.Args))
	for i, a := range c.Args {
		args[i] = t.expr(a.Value)
	}
	if at.Kind == check.TkSequence && !t.proof && (name == "prepend" && len(args) == 2 || name == "insert" && len(args) == 3) {
		// the element added to a List of optionals is promoted (R-08-PROMOTE-1)
		if et := typeArg(at, at.Elem, 0); et != nil && et.Kind == check.TkRef {
			i := len(args) - 1
			if xt := t.typeOf(c.Args[i].Value); xt != nil && xt.Kind != check.TkRef {
				args[i] = promoted(args[i])
			}
		}
	}
	if len(args) == 1 && check.IsRangeValue(at) && rangeValueElemOK(at.Elem) {
		switch name {
		case "to_list":
			result := &check.TypeInfo{Kind: check.TkSequence, Elem: at.Elem}
			return eCall(t.rangeListFn(at, result, c), args), true
		case "to_set":
			if t.keyOrdered(at.Elem) {
				result := &check.TypeInfo{Kind: check.TkSet, Elem: at.Elem}
				return eCall(t.rangeSetFn(at, result, c), args), true
			}
		}
	}
	if name == "to_list" && len(args) == 1 {
		if ifd, elem := t.iterableDecl(at); elem != nil {
			// a user Iterable class as the List of what its `iterator` generator yields
			if core, ok := t.callee(ifd); ok {
				return eCall(core+"'all", args), true
			}
		}
	}
	// A bounded Set or Map and its unbounded counterpart use the same
	// immutable Core value. Growth is checked at operations on the source
	// type, and the counterpart's checked type carries no capacity.
	if len(args) == 1 && check.IsBounded(at) &&
		(at.Kind == check.TkSet && name == "to_set" || at.Kind == check.TkCollection && name == "to_map") &&
		!t.holdsReleasable(at) {
		if rt := t.typeOf(c); rt != nil && rt.Kind == at.Kind && !check.IsBounded(rt) {
			t.ty(at, c)
			return args[0], true
		}
	}
	switch at.Kind {
	case check.TkCollection:
		kt, vt := typeArg(at, at.Key, 0), typeArg(at, at.Value, 1)
		if !t.keyOrdered(kt) {
			return nil, false
		}
		mt := t.ty(at, c)
		switch {
		case name == "remove" && len(args) == 2:
			return eCall(t.mapFilterFn(at, c), args), true
		case name == "merge" && len(args) == 2:
			return eCall(t.mapMergeFn(at, c), args), true
		case name == "keys" && len(args) == 1:
			ks := eCall(t.mapViewFn(at, kt, vt, true, c), args)
			if rt := t.typeOf(c); rt != nil && rt.Kind == check.TkSequence {
				// the checker reads the keys as the List of them where a List is expected: in ascending order
				return eCall(t.setListFn(&check.TypeInfo{Kind: check.TkSet, Elem: kt}, c), []T{ks}), true
			}
			return ks, true
		case name == "values" && len(args) == 1:
			return eCall(t.mapViewFn(at, kt, vt, false, c), args), true
		case name == "clear" && len(args) == 1:
			return eCall(t.emptyOf("Map", mt, c), nil), true
		case name == "slice" && len(args) == 3:
			return eCall(t.keySliceFn(at, c), args), true
		}
	case check.TkSet:
		et := typeArg(at, at.Elem, 0)
		if !t.keyOrdered(et) {
			return nil, false
		}
		switch {
		case name == "remove" && len(args) == 2:
			return eCall(t.setOpFn(at, "remove", c), args), true
		case name == "merge" && len(args) == 2:
			return eCall(t.setOpFn(at, "merge", c), args), true
		case name == "intersect" && len(args) == 2:
			return eCall(t.setOpFn(at, "intersect", c), args), true
		case name == "difference" && len(args) == 2:
			return eCall(t.setOpFn(at, "difference", c), args), true
		case name == "clear" && len(args) == 1:
			return eCall(t.emptyOf("Set", t.ty(at, c), c), nil), true
		case name == "slice" && len(args) == 3:
			return eCall(t.keySliceFn(at, c), args), true
		case name == "to_list" && len(args) == 1:
			// a Set (or BoundedSet) as the List of its elements in ascending order (R-17-BOUNDED-2)
			return eCall(t.setListFn(at, c), args), true
		}
	case check.TkSequence:
		switch {
		case name == "remove" && len(args) == 2 && t.intOperand(c.Args[1].Value):
			return ePrim("remove", args...), true
		case name == "merge" && len(args) == 2:
			return eCall(t.listMergeFn(at, c), args), true
		case name == "prepend" && len(args) == 2:
			return eCall(t.listPrependFn(at, c), args), true
		case name == "insert" && len(args) == 3 && t.intOperand(c.Args[1].Value):
			return eCall(t.listInsertFn(at, c), args), true
		case name == "to_list" && len(args) == 1:
			// a bounded List, or a List, as the plain List of its elements (R-17-BOUNDED-2)
			return args[0], true
		case name == "contains" && len(args) == 2 && t.primEqual(typeArg(at, at.Elem, 0)):
			return eCall(t.listContainsFn(at, c), args), true
		case name == "clear" && len(args) == 1:
			return eCall(t.emptyOf("List", t.ty(at, c), c), nil), true
		case name == "index_of" && len(args) == 2 && t.primEqual(typeArg(at, at.Elem, 0)):
			return eCall(t.listIndexOfFn(at, c), args), true
		case name == "first_position" && len(args) == 1:
			return eCall(t.listEndPositionFn(at, c, true), args), true
		case name == "last_position" && len(args) == 1:
			return eCall(t.listEndPositionFn(at, c, false), args), true
		case name == "sort" && len(args) == 1 && (t.keyOrdered(typeArg(at, at.Elem, 0)) || t.orderKeyForType(typeArg(at, at.Elem, 0)) != ""):
			return eCall(t.listSortFn(at, c), args), true
		}
	}
	return nil, false
}

// nextFn: the generated `next'lib'K(mutable it: Iter(E), mutable item: @E)` of an element
// type, advancing the iterator as the `for` loop's helper does.
func (t *translator) nextFn(et T) string {
	enc, _ := Encode(et)
	name := fmt.Sprintf("next'lib'%x", hashOf(string(enc)))
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name,
			[]T{param("it", tyIter(et), true), param("item", tyOpt(et), true)}, nil, nil, nil,
			[]T{sAssign("item", ePrim("iterNext", eVar("it"))),
				sAssign("it", ePrim("iterAdvance", eVar("it")))}))
	}
	return name
}

// eachOf: the statements that bind the elements of the collection variable src, of element
// type et, one by one to the variable binder and run body.
func (t *translator) eachOf(src string, et T, binder string, body []T) []T {
	next := t.nextFn(et)
	itName, item := "it__"+src+binder, "item__"+src+binder
	return []T{
		sDecl(itName, tyIter(et), ePrim("iterOf", eVar(src))),
		sDecl(item, tyOpt(et), eVal(valNone)),
		sWhile(eVal(valBool(true)), nil, []T{
			sLoanCall(next, []T{argLoan(itName), argLoan(item)}),
			sCase(eVar(item), []T{patNone, patSome(binder)}, [][]T{{sExit}, body}),
		}),
	}
}

// emptyOf: the generated function returning the empty collection of the type ty.
func (t *translator) emptyOf(kind string, ty T, at parse.Node) string {
	enc, _ := Encode(ty)
	name := fmt.Sprintf("empty'%s'%x", kind, hashOf(string(enc)))
	if !t.genDone[name] {
		t.genDone[name] = true
		var lit T = eVal(valList(nil))
		var ensure []T
		switch kind {
		case "Map":
			lit = eVal(valMap(nil))
			ensure = []T{ePrim("eq", ePrim("count", eVar("result")), eVal(valInt(big.NewInt(0))))}
		case "Set":
			lit = eVal(valSet(nil))
		}
		t.gen = append(t.gen, fn(name, nil, ty, nil, ensure, []T{sRet(lit)}))
	}
	return name
}

// mapFilterFn: `remove'M(m, k)`: the entries of m but k's (no panic when k is absent).
func (t *translator) mapFilterFn(mt *check.TypeInfo, at parse.Node) string {
	name := t.helperName("remove", mt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	kt, vt := t.ty(typeArg(mt, mt.Key, 0), at), t.ty(typeArg(mt, mt.Value, 1), at)
	mty := t.ty(mt, at)
	body := []T{sDecl("r", mty, eVal(valMap(nil)))}
	body = append(body, t.eachOf("m", tyEntry(kt, vt), "e", []T{
		sCond(ePrim("ne", eField(eVar("e"), "key"), eVar("k")),
			[]T{sAssign("r", ePrim("insert", eVar("r"), eField(eVar("e"), "key"), eField(eVar("e"), "value")))}, nil),
	})...)
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("m", mty, false), param("k", kt, false)}, mty, nil, nil, body))
	return name
}

// mapMergeFn: `merge'M(a, b)`: a with b's entries put over it (b wins, R-17-MAP-7).
func (t *translator) mapMergeFn(mt *check.TypeInfo, at parse.Node) string {
	name := t.helperName("merge", mt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	kt, vt := t.ty(typeArg(mt, mt.Key, 0), at), t.ty(typeArg(mt, mt.Value, 1), at)
	mty := t.ty(mt, at)
	body := []T{sDecl("r", mty, eVar("a"))}
	body = append(body, t.eachOf("b", tyEntry(kt, vt), "e", []T{
		sAssign("r", ePrim("insert", eVar("r"), eField(eVar("e"), "key"), eField(eVar("e"), "value"))),
	})...)
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("a", mty, false), param("b", mty, false)}, mty, nil, nil, body))
	return name
}

// mapViewFn: `keys'M(m)` (a Set of the keys) or `values'M(m)` (a List of the values in key
// order).
func (t *translator) mapViewFn(mt, kt, vt *check.TypeInfo, keys bool, at parse.Node) string {
	name := t.helperName("values", mt)
	if keys {
		name = t.helperName("keys", mt)
	}
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	k, v := t.ty(kt, at), t.ty(vt, at)
	mty := t.ty(mt, at)
	var rty T
	var step T
	var seed T
	if keys {
		rty, seed = tySet(k), eVal(valSet(nil))
		step = sAssign("r", ePrim("insert", eVar("r"), eField(eVar("e"), "key")))
	} else {
		rty, seed = tyList(v), eVal(valList(nil))
		step = sAssign("r", ePrim("append", eVar("r"), eField(eVar("e"), "value")))
	}
	body := []T{sDecl("r", rty, seed)}
	body = append(body, t.eachOf("m", tyEntry(k, v), "e", []T{step})...)
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("m", mty, false)}, rty, nil, nil, body))
	return name
}

// setOpFn: `remove'S`, `merge'S` (union), `intersect'S` and `difference'S` of two Sets.
func (t *translator) setOpFn(st *check.TypeInfo, op string, at parse.Node) string {
	name := t.helperName(op, st)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	et := t.ty(typeArg(st, st.Elem, 0), at)
	sty := t.ty(st, at)
	e := eVar("e")
	var params []T
	var body []T
	switch op {
	case "remove":
		params = []T{param("a", sty, false), param("x", et, false)}
		body = append([]T{sDecl("r", sty, eVal(valSet(nil)))},
			t.eachOf("a", et, "e", []T{
				sCond(ePrim("ne", e, eVar("x")), []T{sAssign("r", ePrim("insert", eVar("r"), e))}, nil)})...)
	case "merge":
		params = []T{param("a", sty, false), param("b", sty, false)}
		body = append([]T{sDecl("r", sty, eVar("a"))},
			t.eachOf("b", et, "e", []T{sAssign("r", ePrim("insert", eVar("r"), e))})...)
	case "intersect":
		params = []T{param("a", sty, false), param("b", sty, false)}
		body = append([]T{sDecl("r", sty, eVal(valSet(nil)))},
			t.eachOf("a", et, "e", []T{
				sCond(ePrim("contains", eVar("b"), e), []T{sAssign("r", ePrim("insert", eVar("r"), e))}, nil)})...)
	default: // difference
		params = []T{param("a", sty, false), param("b", sty, false)}
		body = append([]T{sDecl("r", sty, eVal(valSet(nil)))},
			t.eachOf("a", et, "e", []T{
				sCond(ePrim("contains", eVar("b"), e), nil, []T{sAssign("r", ePrim("insert", eVar("r"), e))})})...)
	}
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, params, sty, nil, nil, body))
	return name
}

// mergeResolve translates `merge(a, b, resolve = f)` of two plain Maps and a function f of the
// program (R-17-MAP-4): every key of a and b, a key of both with `f(key, value_in_a, value_in_b)`.
func (t *translator) mergeResolve(c *parse.CallExpr) (T, bool) {
	for _, a := range c.Args {
		if a.Mutable || a.KeyExpr != nil {
			return nil, false
		}
	}
	if c.Args[0].Name.Name != "" || c.Args[1].Name.Name != "" {
		return nil, false
	}
	mt := t.typeOf(c.Args[0].Value)
	if mt == nil || mt.Kind != check.TkCollection || check.IsBounded(mt) || t.holdsReleasable(mt) || !t.keyOrdered(typeArg(mt, mt.Key, 0)) {
		return nil, false
	}
	fid, ok := c.Args[2].Value.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym := t.cr.Refs[fid]
	if sym == nil {
		return nil, false
	}
	fd, isFn := sym.Decl.(*parse.FunctionDecl)
	if !isFn {
		return nil, false
	}
	core, isCore := t.callee(fd)
	if !isCore {
		return nil, false
	}
	name := t.helperName("merge_resolve", mt) + "'" + core
	if !t.genDone[name] {
		t.genDone[name] = true
		kt, vt := t.ty(typeArg(mt, mt.Key, 0), c), t.ty(typeArg(mt, mt.Value, 1), c)
		mty := t.ty(mt, c)
		k, v := eField(eVar("e"), "key"), eField(eVar("e"), "value")
		body := []T{sDecl("r", mty, eVar("a"))}
		body = append(body, t.eachOf("b", tyEntry(kt, vt), "e", []T{
			sCond(ePrim("contains", eVar("a"), k),
				[]T{sAssign("r", ePrim("insert", eVar("r"), k, eCall(core, []T{k, ePrim("mapAt", eVar("a"), k), v})))},
				[]T{sAssign("r", ePrim("insert", eVar("r"), k, v))}),
		})...)
		body = append(body, sRet(eVar("r")))
		t.gen = append(t.gen, fn(name, []T{param("a", mty, false), param("b", mty, false)}, mty, nil, nil, body))
	}
	return eCall(name, []T{t.expr(c.Args[0].Value), t.expr(c.Args[1].Value)}), true
}

// keySliceFn: `slice'C(c, lo, hi)`, the elements of a Set or the entries of a Map whose key k has
// lo <= k <= hi, in ascending order (R-09-IDX-12); lo > hi gives the empty collection and nothing
// panics. The core's order on a key is the declared one (keyOrdered).
func (t *translator) keySliceFn(ct *check.TypeInfo, at parse.Node) string {
	name := t.helperName("slice", ct)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	cty := t.ty(ct, at)
	inRange := func(k T) T {
		return ePrim("and", ePrim("le", eVar("lo"), k), ePrim("le", k, eVar("hi")))
	}
	var kt T
	var body []T
	if ct.Kind == check.TkSet {
		kt = t.ty(typeArg(ct, ct.Elem, 0), at)
		body = append([]T{sDecl("r", cty, eVal(valSet(nil)))},
			t.eachOf("c", kt, "e", []T{
				sCond(inRange(eVar("e")), []T{sAssign("r", ePrim("insert", eVar("r"), eVar("e")))}, nil)})...)
	} else {
		kt = t.ty(typeArg(ct, ct.Key, 0), at)
		vt := t.ty(typeArg(ct, ct.Value, 1), at)
		k := eField(eVar("e"), "key")
		body = append([]T{sDecl("r", cty, eVal(valMap(nil)))},
			t.eachOf("c", tyEntry(kt, vt), "e", []T{
				sCond(inRange(k), []T{sAssign("r", ePrim("insert", eVar("r"), k, eField(eVar("e"), "value")))}, nil)})...)
	}
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("c", cty, false), param("lo", kt, false), param("hi", kt, false)}, cty, nil, nil, body))
	return name
}

// listMergeFn: `merge'L(a, b)`: a followed by b's elements.
func (t *translator) listMergeFn(lt *check.TypeInfo, at parse.Node) string {
	name := t.helperName("merge", lt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	et := t.ty(typeArg(lt, lt.Elem, 0), at)
	lty := t.ty(lt, at)
	body := []T{sDecl("r", lty, eVar("a"))}
	body = append(body, t.eachOf("b", et, "e", []T{sAssign("r", ePrim("append", eVar("r"), eVar("e")))})...)
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("a", lty, false), param("b", lty, false)}, lty, nil, nil, body))
	return name
}

// listPrependFn: `prepend'L(s, e)`: e, then s's elements.
func (t *translator) listPrependFn(lt *check.TypeInfo, at parse.Node) string {
	name := t.helperName("prepend", lt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	et := t.ty(typeArg(lt, lt.Elem, 0), at)
	lty := t.ty(lt, at)
	body := []T{
		sDecl("r", lty, eVal(valList(nil))),
		sAssign("r", ePrim("append", eVar("r"), eVar("x"))),
	}
	body = append(body, t.eachOf("s", et, "e", []T{sAssign("r", ePrim("append", eVar("r"), eVar("e")))})...)
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("s", lty, false), param("x", et, false)}, lty, nil, nil, body))
	return name
}

var _ = big.NewInt

// mapEntriesFn: `mapentries'M(m)`, the key-value entries of the Map m in ascending key order as a List.
func (t *translator) mapEntriesFn(mt *check.TypeInfo, et T, at parse.Node) string {
	entry := tyEntry(t.ty(typeArg(mt, mt.Key, 0), at), t.ty(typeArg(mt, mt.Value, 1), at))
	if et == nil {
		et = entry
	}
	enc, _ := Encode(et)
	name := t.helperName("mapentries", mt) + fmt.Sprintf("'%x", hashOf(string(enc)))
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	lty := tyList(et)
	// the iteration yields the core's `KeyValue` record; the instance's element is the checker's
	// KeyValue group, a record of its own name with the same two fields
	var elem T = eVar("e")
	if m, ok := et.(map[string]T); ok {
		if r, ok := m["record"].(map[string]T); ok {
			if rn, ok := r["name"].(string); ok && rn != "KeyValue" {
				elem = eRecord(rn, []string{"key", "value"}, []T{eField(eVar("e"), "key"), eField(eVar("e"), "value")})
			}
		}
	}
	body := []T{sDecl("r", lty, eVal(valList(nil)))}
	body = append(body, t.eachOf("m", entry, "e", []T{sAssign("r", ePrim("append", eVar("r"), elem))})...)
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("m", t.ty(mt, at), false)}, lty, nil, nil, body))
	return name
}

// listIndexOfFn: `index_of'L(s, e)`, the first position of e in s, or NONE (R-17-LIST-9).
func (t *translator) listIndexOfFn(lt *check.TypeInfo, at parse.Node) string {
	name := t.helperName("index_of", lt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	et := t.ty(typeArg(lt, lt.Elem, 0), at)
	lty := t.ty(lt, at)
	one := eVal(valInt(big.NewInt(1)))
	position := tyRange("", big.NewInt(1), maxLength)
	index := eVar("i")
	body := []T{
		sDecl("i", tyIntegral, one),
		sWhile(ePrim("le", index, ePrim("count", eVar("s"))), []T{ePrim("le", one, index)}, []T{
			sCond(ePrim("eq", ePrim("index", eVar("s"), index), eVar("e")), []T{sRet(promoted(index))}, nil),
			sAssign("i", ePrim("add", index, one)),
		}),
		sRet(eVal(valNone)),
	}
	t.gen = append(t.gen, fn(name, []T{param("s", lty, false), param("e", et, false)}, tyOpt(position), nil, nil, body))
	return name
}

// endpointPositionDecl keeps the named List binding on a direct endpoint
// position in run mode. General calls still use the value-only result type.
func (t *translator) endpointPositionDecl(d *parse.TypedVarDecl, init parse.Expr) (T, T, bool) {
	if t.proof || d.CtorField || t.cr.ReassignedLocals[d] {
		return nil, nil, false
	}
	if _, optional := d.Typ.(*parse.RefType); !optional {
		return nil, nil, false
	}
	ty := posTy(d.Typ)
	call, ok := init.(*parse.CallExpr)
	if ty == nil || !ok || len(call.Args) != 1 || !positionalArgs(call) {
		return nil, nil, false
	}
	owner, ok := call.Args[0].Value.(*parse.IdentExpr)
	if !ok {
		return nil, nil, false
	}
	list := t.typeOf(owner)
	ownerSym := t.cr.Refs[owner]
	if list == nil || list.Kind != check.TkSequence || check.IsBounded(list) ||
		ownerSym == nil || (ownerSym.Kind != check.SymVariable && ownerSym.Kind != check.SymParameter) {
		return nil, nil, false
	}
	callee, name := t.calleeSym(call)
	fd := declFn(callee)
	if fd == nil || fd.Body != nil || t.libPkg[fd] != "Collections" {
		return nil, nil, false
	}
	switch name {
	case "first_position":
		return ty, ePrim("firstPos", eVar(local(owner.Name.Name))), true
	case "last_position":
		return ty, ePrim("lastPos", eVar(local(owner.Name.Name))), true
	default:
		return nil, nil, false
	}
}

// listEndPositionFn: `first_position'L(s)` / `last_position'L(s)`: position 1 / count(s) of a
// non-empty s, NONE of an empty one.
func (t *translator) listEndPositionFn(lt *check.TypeInfo, at parse.Node, first bool) string {
	prefix := "last_position"
	if first {
		prefix = "first_position"
	}
	name := t.helperName(prefix, lt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	lty := t.ty(lt, at)
	var pos T = ePrim("count", eVar("s"))
	if first {
		pos = eVal(valInt(big.NewInt(1)))
	}
	body := []T{
		sCond(ePrim("lt", ePrim("count", eVar("s")), eVal(valInt(big.NewInt(1)))), []T{sRet(eVal(valNone))}, nil),
		sRet(promoted(pos)),
	}
	t.gen = append(t.gen, fn(name, []T{param("s", lty, false)}, tyOpt(tyIntegral), nil, nil, body))
	return name
}

// boundedCheckFn: `bounded'check'B(x)`, x itself once its count is bound to the range
// 0..Capacity of the bounded type bt (R-17-BOUNDED-3: a RangeOverflow when it does not fit).
func (t *translator) boundedCheckFn(bt *check.TypeInfo, at parse.Node) string {
	ty := t.ty(bt, at)
	enc, _ := Encode(ty)
	name := fmt.Sprintf("bounded'check'%d'%x", bt.BoundedCap, hashOf(string(enc)))
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, []T{param("x", ty, false)}, ty, nil, nil, []T{
			sDecl("capacity", tyRange("", big.NewInt(0), big.NewInt(bt.BoundedCap)), ePrim("count", eVar("x"))),
			sRet(eVar("x")),
		}))
	}
	return name
}

// literalEnumSetList preserves the cardinality of an immutable Set
// whose checked members are enum literals. Its List view contains those
// members in the same ordinal order as the ordinary Set iterator.
func (t *translator) literalEnumSetList(e parse.Expr, st *check.TypeInfo) (T, bool) {
	elem := typeArg(st, st.Elem, 0)
	if check.IsBounded(st) || elem == nil || elem.Kind != check.TkEnum || elem.EnumSubset {
		return nil, false
	}
	id, ok := e.(*parse.IdentExpr)
	if !ok || t.rename[id.Name.Name] != "" {
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymVariable || sym.File != nil || sym.Mutable || t.cr.ReassignedLocals[sym.Decl] {
		return nil, false
	}
	decl, ok := sym.Decl.(*parse.TypedVarDecl)
	if !ok || decl.CtorField {
		return nil, false
	}
	init, ok := decl.Init.(*parse.CallExpr)
	if !ok || !positionalArgs(init) {
		return nil, false
	}
	ctor, _ := t.calleeSym(init)
	if ctor == nil || ctor.Kind != check.SymType {
		return nil, false
	}
	if name, _ := check.BuiltinTypeName(ctor.Type); name != "Set" {
		return nil, false
	}
	members := make([]bool, len(elem.EnumNames))
	for _, arg := range init.Args {
		var enumSymbol *check.Symbol
		switch member := arg.Value.(type) {
		case *parse.IdentExpr:
			enumSymbol = t.cr.Refs[member]
			if enumSymbol == nil || enumSymbol.Kind != check.SymConstant {
				return nil, false
			}
		case *parse.MemberExpr:
			qualifier, ok := member.Object.(*parse.IdentExpr)
			if !ok {
				return nil, false
			}
			enumSymbol = t.cr.Refs[qualifier]
			if enumSymbol == nil || enumSymbol.Kind != check.SymType {
				return nil, false
			}
		default:
			return nil, false
		}
		if !check.SameStaticType(enumSymbol.Type, elem) {
			return nil, false
		}
		decl, ok := enumSymbol.Decl.(*parse.TypeDecl)
		if !ok {
			return nil, false
		}
		if _, ok := decl.Body.(*parse.EnumType); !ok {
			return nil, false
		}
		ordinal := t.enumOrdinal(arg.Value, elem)
		if ordinal < 0 {
			return nil, false
		}
		members[ordinal] = true
	}
	values := make([]T, 0, len(init.Args))
	name := t.nameOf(elem)
	for i, present := range members {
		if present {
			values = append(values, valLit(name, i))
		}
	}
	return eVal(valList(values)), true
}

// setListFn: `setlist'S(s)`, the elements of the Set s in ascending order as a List.
func (t *translator) setListFn(st *check.TypeInfo, at parse.Node) string {
	name := t.helperName("setlist", st)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	elt := typeArg(st, st.Elem, 0)
	et := t.ty(elt, at)
	sty := t.ty(st, at)
	lty := tyList(et)
	body := []T{sDecl("r", lty, eVal(valList(nil)))}
	body = append(body, t.eachOf("s", et, "e", []T{sAssign("r", ePrim("append", eVar("r"), eVar("e")))})...)
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("s", sty, false)}, lty, nil, nil, body))
	return name
}

// sortInlineList uses the checked destination element type when the
// checker leaves the inline List literal's element type contextual.
func (t *translator) sortInlineList(c *parse.CallExpr, result *check.TypeInfo) (T, bool) {
	sym, name := t.calleeSym(c)
	if name != "sort" || !positionalArgs(c) || len(c.Args) != 1 {
		return nil, false
	}
	for _, resolved := range []*check.Symbol{sym, t.cr.MethodOverload[c], t.cr.CoreMethodOverload[c]} {
		if resolved == nil {
			continue
		}
		if fd := declFn(resolved); fd != nil && t.libPkg[fd] != "Collections" {
			return nil, false
		}
	}
	literal, ok := c.Args[0].Value.(*parse.CallExpr)
	if !ok || !positionalArgs(literal) {
		return nil, false
	}
	constructor, _ := t.calleeSym(literal)
	if constructor == nil || constructor.Kind != check.SymType || constructor.Name != "List" {
		return nil, false
	}
	if at := t.typeOf(literal); at != nil && (at.Kind != check.TkSequence || typeArg(at, at.Elem, 0) != nil) {
		return nil, false
	}
	elem := typeArg(result, result.Elem, 0)
	if elem == nil || (!t.keyOrdered(elem) && t.orderKeyForType(elem) == "") {
		return nil, false
	}
	saved, savedCall := t.hintColl, t.hintCollCall
	t.hintColl, t.hintCollCall = result, literal
	source := t.expr(literal)
	t.hintColl, t.hintCollCall = saved, savedCall
	return eCall(t.listSortFn(result, c), []T{source}), true
}

// listSortFn: `sort'L(s)`, the stable ascending copy of s (R-17-LIST-5): each element is placed
// before the first element of the result so far that is strictly greater, so equal elements
// keep their order.
func (t *translator) listSortFn(lt *check.TypeInfo, at parse.Node) string {
	name := t.helperName("sort", lt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	elt := typeArg(lt, lt.Elem, 0)
	lty := t.ty(lt, at)
	less := t.fieldLess(elt, eVar("e"), eVar("x"), at)
	body := append(t.stableSortBody("s", lty, t.ty(elt, at), less), sRet(eVar("r")))
	ensures := []T{ePrim("eq", ePrim("count", eVar("result")), ePrim("count", eVar("s")))}
	t.gen = append(t.gen, fn(name, []T{param("s", lty, false)}, lty, nil, ensures, body))
	return name
}

// stableSortBody scans each sorted prefix left to right and shifts its suffix
// after the first strictly greater element. Updates keep the length of the
// copied list, including any suffix that has not been visited yet.
func (t *translator) stableSortBody(src string, lty, et, less T) []T {
	one := eVal(valInt(big.NewInt(1)))
	source, result := eVar(src), eVar("r")
	index, position, cursor := eVar("sort_index"), eVar("sort_position"), eVar("sort_cursor")
	sameLength := ePrim("eq", ePrim("count", result), ePrim("count", source))
	validPosition := []T{ePrim("le", one, position), ePrim("le", position, index)}
	search := sWhile(ePrim("lt", position, index), validPosition, []T{
		sDecl("x", et, ePrim("index", result, position)),
		sCond(less, []T{sExit}, nil),
		sAssign("sort_position", ePrim("add", position, one)),
	})
	previous := ePrim("sub", cursor, one)
	shift := sWhile(ePrim("lt", position, cursor), []T{
		ePrim("le", position, cursor), ePrim("le", cursor, index), sameLength,
	}, []T{
		sAssign("r", ePrim("update", result, cursor, ePrim("index", result, previous))),
		sAssign("sort_cursor", previous),
	})
	return []T{
		sDecl("r", lty, source),
		sDecl("sort_index", tyIntegral, one),
		sWhile(ePrim("le", index, ePrim("count", source)), []T{ePrim("le", one, index), sameLength}, []T{
			sDecl("e", et, ePrim("index", source, index)),
			sDecl("sort_position", tyIntegral, one),
			search,
			sDecl("sort_cursor", tyIntegral, index),
			shift,
			sAssign("r", ePrim("update", result, position, eVar("e"))),
			sAssign("sort_index", ePrim("add", index, one)),
		}),
	}
}

// runSlice translates the slice `slice(xs, a..b)` of a List or String (R-17-LIST-13) in the run
// mode: the bounds are checked as the language does (`sliceCheck`: an empty range, b < a, is
// the empty result, R-09-IDX-12; a non-empty one is IndexOutOfRange unless 1 <= a and
// b <= count(xs)), and the result is the elements a..b, in order.
func (t *translator) runSlice(x parse.Node, arr parse.Expr, rg *parse.RangeExpr) T {
	at := t.typeOf(arr)
	if at != nil && (at.Kind == check.TkSet || at.Kind == check.TkCollection) && !check.IsBounded(at) && rg.Low != nil && rg.High != nil {
		// the key-range slice of a Set or Map: `slice(c, lo, hi)` (R-09-IDX-12)
		key := typeArg(at, at.Elem, 0)
		if at.Kind == check.TkCollection {
			key = typeArg(at, at.Key, 0)
		}
		if !t.keyOrdered(key) {
			t.unsupported(x, "a slice of a Set or Map whose key has no core order")
			return bad
		}
		return eCall(t.keySliceFn(at, x), []T{t.expr(arr), t.expr(rg.Low), t.expr(rg.High)})
	}
	if at == nil || at.Kind != check.TkSequence || check.IsBounded(at) || rg.Low == nil || rg.High == nil {
		t.unsupported(x, "a slice of anything but a List or String, or with an open bound")
		return bad
	}
	lt := t.ty(at, x)
	enc, _ := Encode(lt)
	name := fmt.Sprintf("slice'%x", hashOf(string(enc)))
	if !t.genDone[name] {
		t.genDone[name] = true
		one := eVal(valInt(big.NewInt(1)))
		body := []T{
			sDecl("ok", tyBoolean, ePrim("sliceCheck", eVar("xs"), eVar("lo"), eVar("hi"))),
			sDecl("r", lt, eVal(valList(nil))),
			sDecl("i", tyIntegral, eVar("lo")),
			sWhile(eVal(valBool(true)), nil, []T{
				sCond(ePrim("lt", eVar("hi"), eVar("i")), []T{sExit}, nil),
				sAssign("r", ePrim("append", eVar("r"), ePrim("index", eVar("xs"), eVar("i")))),
				sAssign("i", ePrim("add", eVar("i"), one)),
			}),
			sRet(eVar("r")),
		}
		t.gen = append(t.gen, fn(name, []T{param("xs", lt, false), param("lo", tyIntegral, false), param("hi", tyIntegral, false)}, lt, nil, nil, body))
	}
	return eCall(name, []T{t.expr(arr), t.expr(rg.Low), t.expr(rg.High)})
}

// primEqual: values of type ti are equal exactly when the core's `eq` says so (scalars, text
// and sequences of such), not by a user-defined `==`.
func (t *translator) primEqual(ti *check.TypeInfo) bool {
	if ti == nil {
		return false
	}
	switch ti.Kind {
	case check.TkRange, check.TkByte, check.TkIntegral, check.TkCountable, check.TkBoolean, check.TkChar,
		check.TkDecimal, check.TkReal:
		return true
	case check.TkEnum:
		return !ti.EnumSubset
	case check.TkSequence, check.TkRef:
		// a List, or an optional `@T` (NONE or `some v`), whose elements compare structurally
		return t.primEqual(typeArg(ti, ti.Elem, 0))
	case check.TkGroup:
		// a plain group whose equality is structural: no `Equatable` list leaving a field out
		if !t.plainGroup(ti) {
			return false
		}
		if eq, ok := t.derives(ti, "Equatable"); ok && len(eq) > 0 && len(eq) != len(ti.Fields) {
			return false
		}
		for _, f := range ti.Fields {
			if !t.primEqual(f.Type) {
				return false
			}
		}
		return true
	}
	return false
}

// listContainsFn: `contains'L(xs, v)`: v is one of xs's elements (R-17-LIST-8), a scan.
func (t *translator) listContainsFn(lt *check.TypeInfo, at parse.Node) string {
	enc, _ := Encode(t.ty(lt, at))
	name := fmt.Sprintf("contains'%x", hashOf(string(enc)))
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	et := t.ty(typeArg(lt, lt.Elem, 0), at)
	lty := t.ty(lt, at)
	body := []T{sDecl("r", tyBoolean, eVal(valBool(false)))}
	body = append(body, t.eachOf("xs", et, "e", []T{
		sCond(ePrim("eq", eVar("e"), eVar("v")), []T{sAssign("r", eVal(valBool(true)))}, nil)})...)
	body = append(body, sRet(eVar("r")))
	t.gen = append(t.gen, fn(name, []T{param("xs", lty, false), param("v", et, false)}, tyBoolean, nil, nil, body))
	return name
}

// helperName: the name of a generated helper `prefix'<hash of the core type>`: one per core
// type, whatever the display name of the Brava type is.
func (t *translator) helperName(prefix string, ti *check.TypeInfo) string {
	enc, _ := Encode(t.ty(ti, nil))
	return fmt.Sprintf("%s'%x", prefix, hashOf(string(enc)))
}

// listFillType recognises a provided List(T).fill call from its type
// receiver. The checker leaves the call itself without a result type.
func (t *translator) listFillType(c *parse.CallExpr) *check.TypeInfo {
	if t.proof || len(c.Args) != 2 || !positionalArgs(c) ||
		t.cr.Overload[c] != nil || t.cr.MethodOverload[c] != nil || t.cr.CoreMethodOverload[c] != nil || t.cr.ForeignMethods[c] != nil {
		return nil
	}
	member, ok := c.Func.(*parse.MemberExpr)
	if !ok || member.Member.Name != "fill" {
		return nil
	}
	receiver, ok := member.Object.(*parse.CallExpr)
	if !ok || len(receiver.Args) != 1 || !positionalArgs(receiver) {
		return nil
	}
	form := t.typeSymOf(receiver.Func)
	elem := t.typeSymOf(receiver.Args[0].Value)
	if elem == nil {
		elem = t.instanceTypeParamSym(receiver.Args[0].Value)
	}
	if form == nil || form.Name != "List" || elem == nil || elem.Type == nil {
		return nil
	}
	lt := t.typeOf(receiver)
	if (lt == nil || lt.Kind != check.TkSequence) && t.subst != nil && t.instanceTypeParamSym(receiver.Args[0].Value) != nil {
		// `List(T)` of a body translated per instance carries no type of its own
		lt = &check.TypeInfo{Kind: check.TkSequence, Elem: elem.Type}
	}
	if lt == nil || lt.Kind != check.TkSequence || check.IsBounded(lt) {
		return nil
	}
	if typeArg(lt, lt.Elem, 0) == nil {
		lt = &check.TypeInfo{Kind: check.TkSequence, Elem: elem.Type}
	}
	if t.holdsReleasable(lt) {
		return nil
	}
	return lt
}

// instanceTypeParamSym: for a type parameter named by e, in a generic instance being
// translated, a type symbol of the concrete type argument (`List(T).fill` of a body
// translated per instance); nil otherwise.
func (t *translator) instanceTypeParamSym(e parse.Expr) *check.Symbol {
	id, ok := e.(*parse.IdentExpr)
	if !ok || t.proof || t.subst == nil {
		return nil
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Kind != check.SymTypeParam || sym.Type == nil || sym.Type.Kind != check.TkTypeParam {
		return nil
	}
	ct := check.SubstituteInstance(t.cr, sym.Type, t.subst)
	if ct == nil || ct.Kind == check.TkTypeParam {
		return nil
	}
	return &check.Symbol{Name: sym.Name, Kind: check.SymType, Type: ct}
}

// listFillFn builds a List out of n copies of its already evaluated value.
// For a nonpositive count the loop is empty, as in the native runtime.
func (t *translator) listFillFn(lt *check.TypeInfo, at parse.Node) string {
	name := t.helperName("fill", lt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	lty := t.ty(lt, at)
	elem := t.ty(typeArg(lt, lt.Elem, 0), at)
	zero, one := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1)))
	t.gen = append(t.gen, fn(name, []T{param("n", tyIntegral, false), param("v", elem, false)}, lty, nil, nil, []T{
		sDecl("out", lty, eVal(valList(nil))),
		sDecl("i", tyIntegral, zero),
		sWhile(ePrim("lt", eVar("i"), eVar("n")), nil, []T{
			sAssign("out", ePrim("append", eVar("out"), eVar("v"))),
			sAssign("i", ePrim("add", eVar("i"), one)),
		}),
		sRet(eVar("out")),
	}))
	return name
}

// listInsertFn: `insert'L(s, i, e)`: e placed before the element at the 1-based position i
// (R-17-LIST-3); i is a position of s, 1..count(s) (IndexOutOfRange otherwise:
// `sliceCheck(s, i, i)`; inserting at the end is append, finding #2095).
func (t *translator) listInsertFn(lt *check.TypeInfo, at parse.Node) string {
	name := t.helperName("insert", lt)
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	et := t.ty(typeArg(lt, lt.Elem, 0), at)
	lty := t.ty(lt, at)
	one := eVal(valInt(big.NewInt(1)))
	body := []T{
		sDecl("ok", tyBoolean, ePrim("sliceCheck", eVar("s"), eVar("i"), eVar("i"))),
		sDecl("r", lty, eVal(valList(nil))),
		sDecl("j", tyIntegral, one),
		sWhile(eVal(valBool(true)), nil, []T{
			sCond(ePrim("lt", ePrim("count", eVar("s")), eVar("j")), []T{sExit}, nil),
			sCond(ePrim("eq", eVar("j"), eVar("i")), []T{sAssign("r", ePrim("append", eVar("r"), eVar("e")))}, nil),
			sAssign("r", ePrim("append", eVar("r"), ePrim("index", eVar("s"), eVar("j")))),
			sAssign("j", ePrim("add", eVar("j"), one)),
		}),
		sRet(eVar("r")),
	}
	t.gen = append(t.gen, fn(name, []T{param("s", lty, false), param("i", tyIntegral, false), param("e", et, false)}, lty, nil, nil, body))
	return name
}
