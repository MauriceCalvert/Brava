package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// queryTakeList materializes a concrete List prefix. Lazy producers keep
// their cursor translation.
func (t *translator) queryTakeList(c *parse.CallExpr, target *check.TypeInfo) (T, bool) {
	var name string
	switch f := c.Func.(type) {
	case *parse.IdentExpr:
		name = f.Name.Name
	case *parse.MemberExpr:
		name = f.Member.Name
	}
	if name != "take" {
		return nil, false
	}
	as, ok := t.callArgs(c)
	if !ok || len(as) != 2 || !t.queryOrderBuiltin(c) || !t.intOperand(as[1]) {
		return nil, false
	}
	src := t.typeOf(as[0])
	if src == nil || src.Kind != check.TkSequence || check.IsBounded(src) || check.IsText(src) || t.holdsReleasable(src) {
		return nil, false
	}
	listTy := t.ty(src, c)
	from, _ := Encode(listTy)
	to, _ := Encode(t.ty(target, c))
	if string(from) != string(to) {
		return nil, false
	}
	core := fmt.Sprintf("takeList'%x", hashOf(string(from)))
	if !t.genDone[core] {
		t.genDone[core] = true
		s, n, i, out := eVar("s"), eVar("n"), eVar("i"), eVar("out")
		zero, one := eVal(valInt(big.NewInt(0))), eVal(valInt(big.NewInt(1)))
		sourceLen, outLen, resultLen := ePrim("count", s), ePrim("count", out), ePrim("count", eVar("result"))
		next := ePrim("add", i, one)
		inv := []T{ePrim("le", zero, i), ePrim("le", i, n), ePrim("eq", outLen, i), ePrim("le", outLen, n), ePrim("le", outLen, sourceLen)}
		inv = append(inv, ePrim("le", n, sourceLen))
		body := []T{
			sCond(ePrim("le", sourceLen, n), []T{sRet(s)}, nil),
			sDecl("out", listTy, eVal(valList(nil))),
			sDecl("i", tyIntegral, zero),
			// Return under the length guard so the exact count is in scope.
			sWhile(eVal(valBool(true)), inv, []T{
				sCond(ePrim("le", n, outLen), []T{sRet(out)}, nil),
				sAssign("out", ePrim("append", out, ePrim("index", s, next))),
				sAssign("i", next),
			}),
			// Core checks the terminal return syntactically, even after this loop.
			sRet(out),
		}
		ens := []T{
			ePrim("le", resultLen, n),
			ePrim("le", resultLen, sourceLen),
			ePrim("or", ePrim("le", n, resultLen), ePrim("le", sourceLen, resultLen)),
		}
		t.gen = append(t.gen, fn(core, []T{param("s", listTy, false), param("n", tyRange("", big.NewInt(0), maxLength), false)}, listTy, nil, ens, body))
	}
	return eCall(core, []T{t.expr(as[0]), t.expr(as[1])}), true
}
