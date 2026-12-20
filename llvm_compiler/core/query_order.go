package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

type queryOrderLevel struct {
	key        parse.Expr
	descending bool
}

// queryOrder materializes a keyed ordering of a List into a List. A then_by
// chain applies stable passes from the least to the most significant key.
func (t *translator) queryOrder(c *parse.CallExpr, target *check.TypeInfo) (T, bool) {
	var source parse.Expr
	var levels []queryOrderLevel
	var binder string
	direct := false
	for {
		switch f := c.Func.(type) {
		case *parse.IdentExpr:
			if len(levels) != 0 || len(c.Args) != 2 ||
				f.Name.Name != "order_by" && f.Name.Name != "order_by_descending" {
				return nil, false
			}
			if !t.queryOrderBuiltin(c) {
				return nil, false
			}
			source = c.Args[0].Value
			levels = append(levels, queryOrderLevel{c.Args[1].Value, f.Name.Name == "order_by_descending"})
			direct = true
		case *parse.MemberExpr:
			if len(c.Args) != 1 || !t.queryOrderBuiltin(c) {
				return nil, false
			}
			name := f.Member.Name
			switch name {
			case "order_by", "order_by_descending":
				source = f.Object
			case "then_by", "then_by_descending":
			default:
				return nil, false
			}
			levels = append(levels, queryOrderLevel{c.Args[0].Value, name == "order_by_descending" || name == "then_by_descending"})
			if source == nil {
				inner, ok := f.Object.(*parse.CallExpr)
				if !ok {
					return nil, false
				}
				c = inner
				continue
			}
		default:
			return nil, false
		}
		break
	}
	if recv, ok := source.(*parse.CallExpr); ok && !direct {
		if src, alias, ok := t.fromBinder(recv); ok {
			source, binder = src, alias
		}
	}
	src := t.typeOf(source)
	if src == nil || src.Kind != check.TkSequence {
		return nil, false
	}
	elem := typeArg(src, src.Elem, 0)
	if elem == nil {
		return nil, false
	}
	from, _ := Encode(t.ty(src, source))
	to, _ := Encode(t.ty(target, source))
	if string(from) != string(to) {
		return nil, false
	}

	savedElement, savedAliases := t.dsl, t.dslAlias
	if binder != "" {
		t.dslAlias = map[string]bool{binder: true}
	}
	defer func() { t.dsl, t.dslAlias = savedElement, savedAliases }()

	types := make([]*check.TypeInfo, len(levels))
	for i, level := range levels {
		t.dsl = &dslElement{name: "a1", ty: elem}
		key := t.typeOf(level.key)
		t.dsl = savedElement
		if key == nil {
			return nil, false
		}
		if key.Kind != check.TkFunc {
			if direct || !t.readsElement(level.key) {
				return nil, false
			}
			key = &check.TypeInfo{Kind: check.TkFunc, Params: []*check.TypeInfo{elem}, Returns: []*check.TypeInfo{key}}
		}
		if len(key.Params) != 1 || len(key.Returns) != 1 || key.FnImpure || !t.keyOrdered(key.Returns[0]) {
			return nil, false
		}
		keyArg, _ := Encode(t.ty(key.Params[0], level.key))
		item, _ := Encode(t.ty(elem, level.key))
		if string(keyArg) != string(item) {
			return nil, false
		}
		types[i] = key
	}

	result := t.expr(source)
	for i, level := range levels {
		key, ok := t.dslArg(level.key, types[i])
		if !ok {
			key = t.exprAs(level.key, types[i])
		}
		result = eCall(t.keyedListSortFn(src, types[i], level), []T{result, key})
	}
	return result, true
}

func (t *translator) queryOrderBuiltin(c *parse.CallExpr) bool {
	for _, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			return false
		}
	}
	sym, _ := t.calleeSym(c)
	packages := t.libPkg
	if t.proof {
		packages = t.px.libPkg
	}
	for _, s := range []*check.Symbol{sym, t.cr.MethodOverload[c], t.cr.CoreMethodOverload[c]} {
		if s != nil {
			if fd := declFn(s); fd != nil && packages[fd] != "Query" {
				return false
			}
		}
	}
	return true
}

// keyedListSortFn calculates a key once per element, in source order, then
// sorts the saved key/payload pairs. Strict comparison preserves ties.
func (t *translator) keyedListSortFn(lt, kt *check.TypeInfo, level queryOrderLevel) string {
	at := level.key
	listTy, keyTy := t.ty(lt, at), t.fnValueTy(kt, at)
	sig, _ := Encode([]T{listTy, keyTy, level.descending})
	name := fmt.Sprintf("orderBy'%x", hashOf(string(sig)))
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	elem := t.ty(typeArg(lt, lt.Elem, 0), at)
	fieldNames := []string{"key", "value"}
	recName := name + "'entry"
	entry := tyRecord(recName, fieldNames, []T{t.ty(kt.Returns[0], at), elem})
	entries := tyList(entry)
	keyCall := ctor("callValue", map[string]T{"fn": eVar("key"), "args": list([]T{eVar("v")}),
		"impure": kt.FnImpure, "panics": t.fnPanics(kt)})
	one := eVal(valInt(big.NewInt(1)))
	limit := ePrim("count", eVar("s"))
	decoratedLength := ePrim("count", eVar("decorated"))
	body := []T{
		sDecl("decorated", entries, eVal(valList(nil))),
		sWhile(ePrim("lt", decoratedLength, limit), []T{ePrim("le", decoratedLength, limit)}, []T{
			sDecl("v", elem, ePrim("index", eVar("s"), ePrim("add", decoratedLength, one))),
			sAssign("decorated", ePrim("append", eVar("decorated"), eRecord(recName, fieldNames, []T{keyCall, eVar("v")}))),
		}),
	}
	a, b := eField(eVar("e"), "key"), eField(eVar("x"), "key")
	if level.descending {
		a, b = b, a
	}
	body = append(body, t.stableSortBody("decorated", entries, entry, t.fieldLess(kt.Returns[0], a, b, at))...)
	out, index := eVar("out"), eVar("out_index")
	sortedSize := ePrim("eq", ePrim("count", eVar("r")), limit)
	outSize := ePrim("eq", ePrim("count", out), limit)
	body = append(body,
		sDecl("out", listTy, eVar("s")),
		sDecl("out_index", tyIntegral, one),
		sWhile(ePrim("le", index, limit), []T{ePrim("le", one, index), sortedSize, outSize}, []T{
			sDecl("pair", entry, ePrim("index", eVar("r"), index)),
			sAssign("out", ePrim("update", out, index, eField(eVar("pair"), "value"))),
			sAssign("out_index", ePrim("add", index, one)),
		}),
		sRet(out),
	)
	ensures := []T{ePrim("eq", ePrim("count", eVar("result")), ePrim("count", eVar("s")))}
	t.gen = append(t.gen, fn(name, []T{param("s", listTy, false), param("key", keyTy, false)}, listTy, nil, ensures, body))
	return name
}
