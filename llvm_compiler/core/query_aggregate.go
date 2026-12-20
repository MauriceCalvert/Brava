package core

import (
	"fmt"
	"math"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// realListQuery handles sums and means on concrete Lists. It invokes the
// projection once per element in source order and uses the native format.
func (t *translator) realListQuery(c *parse.CallExpr) (T, bool) {
	if t.proof {
		return nil, false
	}
	var source, key parse.Expr
	var name string
	switch fn := c.Func.(type) {
	case *parse.IdentExpr:
		if len(c.Args) != 2 {
			return nil, false
		}
		source, key, name = c.Args[0].Value, c.Args[1].Value, fn.Name.Name
	case *parse.MemberExpr:
		if len(c.Args) != 1 {
			return nil, false
		}
		source, key, name = fn.Object, c.Args[0].Value, fn.Member.Name
	default:
		return nil, false
	}
	if (name != "sum" && name != "average") || !t.hasLibPkg("Query") || !t.queryOrderBuiltin(c) {
		return nil, false
	}
	listType := t.typeOf(source)
	if listType == nil || listType.Kind != check.TkSequence {
		return nil, false
	}
	elem := typeArg(listType, listType.Elem, 0)
	if elem == nil {
		return nil, false
	}
	projection := t.typeOf(key)
	if projection == nil || projection.Kind != check.TkFunc {
		if !t.readsElement(key) {
			return nil, false
		}
		saved := t.dsl
		t.dsl = &dslElement{name: "a1", ty: elem}
		ret := t.typeOf(key)
		t.dsl = saved
		projection = &check.TypeInfo{Kind: check.TkFunc, Params: []*check.TypeInfo{elem}, Returns: []*check.TypeInfo{ret}}
	}
	if len(projection.Params) != 1 || len(projection.Returns) != 1 || projection.FnImpure {
		return nil, false
	}
	rt := projection.Returns[0]
	if rt == nil {
		return nil, false
	}
	acc, initial, ok := queryAccumulator(rt)
	if !ok {
		return nil, false
	}
	elemTy, listTy, fnTy := t.ty(elem, c), t.ty(listType, c), t.fnValueTy(projection, c)
	elemJSON, _ := Encode(elemTy)
	paramJSON, _ := Encode(t.ty(projection.Params[0], c))
	if string(elemJSON) != string(paramJSON) {
		return nil, false
	}
	sig, _ := Encode([]T{listTy, fnTy, name})
	helper := fmt.Sprintf("queryReal'%x", hashOf(string(sig)))
	if !t.genDone[helper] {
		t.genDone[helper] = true
		z := eVal(valInt(big.NewInt(0)))
		total := eVar("total")
		result := total
		var body []T
		if name == "average" {
			count := ePrim("count", eVar("source"))
			body = append(body, sCond(ePrim("eq", count, z), []T{sRaise("assertError")}, nil))
			result = t.queryMean(c, rt, count, total)
		}
		body = append(body, sDecl("total", acc, initial))
		call := ctor("callValue", map[string]T{"fn": eVar("projection"), "args": list([]T{eVar("element")}), "impure": false, "panics": t.fnPanics(projection)})
		body = append(body, t.eachOf("source", elemTy, "element", []T{sAssign("total", ePrim("add", total, call))})...)
		body = append(body, sRet(result))
		t.gen = append(t.gen, fn(helper, []T{param("source", listTy, false), param("projection", fnTy, false)}, t.ty(rt, c), nil, nil, body))
	}
	arg, ok := t.dslArg(key, projection)
	if !ok {
		arg = t.exprAs(key, projection)
	}
	return eCall(helper, []T{t.expr(source), arg}), true
}

// queryAccumulator uses the native accumulator's precision. The
// bounded inputs keep every intermediate within the numeric format,
// independently of the element count and callback order.
func queryAccumulator(rt *check.TypeInfo) (T, T, bool) {
	switch rt.Kind {
	case check.TkReal:
		lo, hi := floatBounds(rt)
		single := digitsOf(rt) <= 6
		max := maxF64
		if single {
			max = maxF32
		}
		bound := math.Max(math.Abs(math.Float64frombits(lo)), math.Abs(math.Float64frombits(hi)))
		if bound > math.Ldexp(math.Float64frombits(max), -34) {
			return nil, nil, false
		}
		return tyFloat("", digitsOf(rt), max|1<<63, max), eVal(valFlt(single, 0)), true
	case check.TkDecimal:
		if !rt.HasRealBounds {
			return nil, nil, false
		}
		lo, hi := rt.DecimalUnits()
		bound := new(big.Int).Abs(lo)
		if hi.Abs(hi).Cmp(bound) > 0 {
			bound = hi
		}
		bound.Lsh(bound, 32)
		if bound.BitLen() > 127 {
			return nil, nil, false
		}
		return tyDecimal("", rt.DecScale, new(big.Int).Neg(bound), bound), eVal(valDec(big.NewInt(0), rt.DecScale)), true
	}
	return nil, nil, false
}

func (t *translator) queryMean(c *parse.CallExpr, rt *check.TypeInfo, count, total T) T {
	// The conversions below are total for this nonnegative Count range.
	const maxCount = 1 << 32
	countType := &check.TypeInfo{Kind: check.TkRange, High: maxCount}
	if rt.Kind == check.TkDecimal {
		divisorType := &check.TypeInfo{Kind: check.TkDecimal, HasRealBounds: true, RealHigh: maxCount}
		divisor, _ := t.intToDecimalFn(c, countType, divisorType)
		places := num64(int64(rt.DecScale))
		return ctor("prim", map[string]T{
			"op":   ctor("roundDiv", map[string]T{"dividendPlaces": places, "divisorPlaces": num64(0), "places": places, "mode": "halfEven"}),
			"args": list([]T{total, eCall(divisor, []T{count})}),
		})
	}
	wide := &check.TypeInfo{Kind: check.TkReal, FloatDigits: 15}
	divisor, _ := t.intToFloatFn(c, countType, wide)
	n := eCall(divisor, []T{count})
	if digitsOf(rt) <= 6 {
		return t.fconv(ePrim("quot", t.fconv(total, wide), n), rt)
	}
	return ePrim("quot", total, n)
}
