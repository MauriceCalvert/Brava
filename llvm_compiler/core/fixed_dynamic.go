package core

import (
	"fmt"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

// fixedDynamic lowers the integer, delta, and digits formatter when places or the
// rounding mode is supplied at run time. Source arguments are evaluated once.
func (t *translator) fixedDynamic(c *parse.CallExpr, value, places, mode parse.Expr) (T, bool) {
	if len(c.Args) != 3 {
		return nil, false
	}
	vt, mt := t.typeOf(value), t.typeOf(mode)
	if mt == nil || mt.Kind != check.TkEnum || mt.EnumSubset || len(mt.EnumNames) == 0 {
		return nil, false
	}
	for _, member := range mt.EnumNames {
		if _, ok := roundModes[member]; !ok {
			return nil, false
		}
	}
	input, inputName := tyIntegral, "value"
	kind := kindOf(vt)
	switch kind {
	case nkDec:
		input = t.ty(vt, c)
	case nkFloat:
		input, inputName = fixedFloatWord(), "bits"
	default:
		if !t.intOperand(value) {
			return nil, false
		}
	}

	sym, _ := t.calleeSym(c)
	if sym == nil {
		return nil, false
	}
	fd := declFn(sym)
	if fd == nil {
		return nil, false
	}
	formal := t.crOf(fd).Symbols[fd]
	if formal == nil || formal.Type == nil || len(formal.Type.Params) != 3 {
		return nil, false
	}
	placeType := t.ty(formal.Type.Params[1], c)
	modeType := t.ty(mt, c)
	fields := map[parse.Expr]T{
		value:  param(inputName, input, false),
		places: param("places", placeType, false),
		mode:   param("mode", modeType, false),
	}
	var params []T
	var args []T
	for _, index := range t.sourcePerm(c) {
		arg := c.Args[index]
		p, ok := fields[arg.Value]
		if !ok || arg.Mutable || arg.From || arg.KeyExpr != nil {
			return nil, false
		}
		params = append(params, p)
		if kind == nkFloat && arg.Value == value {
			args = append(args, t.fixedFloatBits(value))
		} else {
			args = append(args, t.expr(arg.Value))
		}
	}
	key, _ := Encode(params)
	name := fmt.Sprintf("fixed_dynamic'%x", hashOf(string(key)))
	if !t.genDone[name] {
		t.genDone[name] = true
		body := t.fixedDynamicBody(c, vt, t.nameOf(mt), mt.EnumNames)
		t.gen = append(t.gen, fn(name, params, tyString, nil, nil, body))
	}
	return eCall(name, args), true
}

func (t *translator) fixedDynamicBody(c *parse.CallExpr, vt *check.TypeInfo, modeName string, modes []string) []T {
	num := func(i int64) T { return eVal(valInt(big.NewInt(i))) }
	one, ten := num(1), num(10)
	places, unit := eVar("places"), eVar("unit")
	negative, d := eVar("negative"), eVar("divisor")
	q, r := eVar("quotient"), eVar("remainder")
	power := func(p T) T { return ePrim("ipow", ten, p) }

	body := []T{sDecl("unit", tyIntegral, power(places))}
	if kindOf(vt) == nkFloat {
		body = append(body, fixedFloatQuotient(unit)...)
	} else {
		body = append(body, fixedDecimalQuotient(vt, places)...)
	}
	patterns, arms := make([]T, 0, len(modes)), make([][]T, 0, len(modes))
	for i, member := range modes {
		patterns = append(patterns, patLit(modeName, i))
		arms = append(arms, []T{sCond(fixedMagnitudeRoundsUp(roundModes[member], negative, q, r, d),
			[]T{sAssign("quotient", ePrim("add", q, one))}, nil)})
	}
	body = append(body, sCase(eVar("mode"), patterns, arms))
	return append(body, t.fixedMagnitudeText(c, places, unit, q, negative)...)
}

func fixedDecimalQuotient(vt *check.TypeInfo, places T) []T {
	num := func(i int64) T { return eVal(valInt(big.NewInt(i))) }
	zero, one, ten := num(0), num(1), num(10)
	negative, n, d := eVar("negative"), eVar("numerator"), eVar("divisor")
	power := func(p T) T { return ePrim("ipow", ten, p) }
	var natural int64
	value := eVar("value")
	if kindOf(vt) == nkDec {
		natural = int64(vt.DecScale)
		value = decimalUnitsExpr(value, vt.DecScale)
	}
	scale := num(natural)
	return []T{
		sDecl("numerator", tyIntegral, value),
		sDecl("negative", tyBoolean, ePrim("lt", n, zero)),
		sCond(negative, []T{sAssign("numerator", ePrim("neg", n))}, nil),
		sDecl("divisor", tyIntegral, one),
		sCond(ePrim("lt", places, scale),
			[]T{sAssign("divisor", power(ePrim("sub", scale, places)))},
			[]T{sAssign("numerator", ePrim("mul", n, power(ePrim("sub", places, scale))))}),
		sDecl("quotient", tyIntegral, ePrim("quot", n, d)),
		sDecl("remainder", tyIntegral, ePrim("rem", n, d)),
	}
}
