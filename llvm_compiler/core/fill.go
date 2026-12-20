package core

// Run mode: `List(T).fill(count, value)` and `Map(K, V).fill(value)` (R-07-FILL-1..3), whose
// receiver is a type: the collection type is the declared type of the binding the call
// initialises. A List is built by a generated function that appends `value` `count` times; a
// Map by one that puts `value` at every key of the discrete key type (an enumeration, or an
// integer range of at most fillKeyLimit keys).

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// fillKeyLimit: the most keys of an integer range a Map `fill` writes out one by one.
const fillKeyLimit = 1 << 12

// fillCall: e is `List(T).fill(n, v)` or `Map(K, V).fill(v)` bound where the collection type ti
// is declared.
func (t *translator) fillCall(e parse.Expr, ti *check.TypeInfo) (T, bool) {
	c, ok := e.(*parse.CallExpr)
	if !ok || t.proof || ti == nil {
		return nil, false
	}
	m, ok := c.Func.(*parse.MemberExpr)
	if !ok || m.Member.Name != "fill" {
		return nil, false
	}
	recv, ok := m.Object.(*parse.CallExpr)
	if !ok {
		return nil, false
	}
	if id, ok := recv.Func.(*parse.IdentExpr); !ok || (id.Name.Name != "List" && id.Name.Name != "Map") {
		return nil, false
	}
	for _, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			return nil, false
		}
	}
	switch {
	case ti.Kind == check.TkSequence && len(c.Args) == 2:
		et := typeArg(ti, ti.Elem, 0)
		if et == nil {
			return nil, false
		}
		name := t.helperName("fill", ti)
		if !t.genDone[name] {
			t.genDone[name] = true
			lty, ety := t.ty(ti, e), t.ty(et, e)
			body := []T{
				sDecl("r", lty, eVal(valList(nil))),
				sDecl("i", tyIntegral, eVal(valInt(big.NewInt(1)))),
				sWhile(eVal(valBool(true)), nil, []T{
					sCond(ePrim("lt", eVar("n"), eVar("i")), []T{sExit}, nil),
					sAssign("r", ePrim("append", eVar("r"), eVar("x"))),
					sAssign("i", ePrim("add", eVar("i"), eVal(valInt(big.NewInt(1))))),
				}),
				sRet(eVar("r")),
			}
			t.gen = append(t.gen, fn(name, []T{param("n", tyIntegral, false), param("x", ety, false)}, lty, nil, nil, body))
		}
		return eCall(name, []T{t.expr(c.Args[0].Value), t.exprAs(c.Args[1].Value, et)}), true
	case ti.Kind == check.TkCollection && len(c.Args) == 1:
		kt, vt := typeArg(ti, ti.Key, 0), typeArg(ti, ti.Value, 1)
		if kt == nil || vt == nil {
			return nil, false
		}
		var keys []T
		switch {
		case kt.Kind == check.TkEnum && !kt.EnumSubset:
			for k := range kt.EnumNames {
				keys = append(keys, eVal(valLit(t.nameOf(kt), k)))
			}
		case isIntLike(kt):
			lo, hi, known := intTypeBounds(kt)
			if !known || new(big.Int).Sub(hi, lo).Cmp(big.NewInt(fillKeyLimit)) > 0 {
				t.unsupported(e, "a Map `fill` over more than %d keys (it writes each key out)", fillKeyLimit)
				return bad, true
			}
			for k := new(big.Int).Set(lo); k.Cmp(hi) <= 0; k.Add(k, big.NewInt(1)) {
				keys = append(keys, eVal(valInt(new(big.Int).Set(k))))
			}
		default:
			t.unsupported(e, "a Map `fill` over a key type that is neither an enumeration nor an integer range")
			return bad, true
		}
		name := t.helperName("fill", ti)
		if !t.genDone[name] {
			t.genDone[name] = true
			mty, vty := t.ty(ti, e), t.ty(vt, e)
			body := []T{sDecl("r", mty, eCall(t.emptyOf("Map", mty, e), nil))}
			for _, k := range keys {
				body = append(body, sAssign("r", ePrim("insert", eVar("r"), k, eVar("x"))))
			}
			body = append(body, sRet(eVar("r")))
			t.gen = append(t.gen, fn(name, []T{param("x", vty, false)}, mty, nil, nil, body))
		}
		return eCall(name, []T{t.exprAs(c.Args[0].Value, vt)}), true
	}
	return nil, false
}

var _ = fmt.Sprintf
