package core

import (
	"math/big"
	"strconv"

	"bravac/check"
	"bravac/parse"
)

// discreteIntegerParse translates parse and try_parse through one signed decimal scan.
func (t *translator) discreteIntegerParse(c *parse.CallExpr, op string) (T, bool) {
	if (op != "parse" && op != "try_parse") || len(c.Args) != 2 || !positionalArgs(c) {
		return nil, false
	}
	witness := t.typeSymOf(c.Args[0].Value)
	if witness == nil || witness.Type == nil || witness.Type.Kind != check.TkRange || witness.Type.BoundsUnresolved() {
		return nil, false
	}
	rt := witness.Type
	lo, hi, ok := intTypeBounds(rt)
	if !ok || !lo.IsInt64() || !hi.IsInt64() {
		return nil, false
	}

	// A canonical in-range literal is already a checked image. Keep
	// the decimal scan for dynamic inputs and the invalid-image panic.
	if literal, ok := c.Args[1].Value.(*parse.StringLiteral); op == "parse" && ok &&
		!literal.IsFmt && !literal.IsTriple && !check.IsRangeValue(rt) {
		spelling := parse.StringLiteralBody(literal.Text)
		value, err := strconv.ParseInt(spelling, 10, 64)
		if err == nil && strconv.FormatInt(value, 10) == spelling && lo.Int64() <= value && value <= hi.Int64() {
			return eVal(valInt(big.NewInt(value))), true
		}
	}

	if t.proof {
		return nil, false
	}

	ty := t.ty(rt, c)
	typeName := t.nameOf(rt)
	scan := t.discreteScanDecimal(typeName, ty, lo, hi)
	name := "discrete_" + op + "'" + typeName
	if !t.genDone[name] {
		t.genDone[name] = true
		answer := eVar("value")
		absent := sRaise("assertError")
		result := ty
		if op == "try_parse" {
			result = t.ty(t.typeOf(c), c)
			answer = eInject("Ok", eRecord("Ok", []string{"value"}, []T{answer}))
			message := t.textLit("not a decimal integer in the range of the type")
			absent = sRet(eInject("Err", eRecord("Err", []string{"error"}, []T{message})))
		}
		body := sCase(eCall(scan, []T{eVar("s")}), []T{patSome("value"), patNone},
			[][]T{{sRet(answer)}, {absent}})
		t.gen = append(t.gen, fn(name, []T{param("s", tyString, false)}, result, nil, nil, []T{body}))
	}
	return eCall(name, []T{t.expr(c.Args[1].Value)}), true
}

// discreteScanDecimal reads an optional minus and one or more ASCII digits.
// A prefix exceeding the bound on its side of zero ends the scan.
func (t *translator) discreteScanDecimal(typeName string, ty T, lo, hi *big.Int) string {
	name := "discrete_scan_decimal'" + typeName
	if t.genDone[name] {
		return name
	}
	t.genDone[name] = true
	num := func(n int64) T { return eVal(valInt(big.NewInt(n))) }
	s, n, i := eVar("s"), eVar("n"), eVar("i")
	acc, negative := eVar("acc"), eVar("negative")
	char, digit := eVar("ch"), eVar("digit")
	low, high := eVal(valInt(lo)), eVal(valInt(hi))
	reject := func(condition T) T {
		return sCond(condition, []T{sRet(eVal(valNone))}, nil)
	}
	scaled := ePrim("mul", acc, num(10))
	body := []T{
		sDecl("n", tyIntegral, ePrim("count", s)),
		reject(ePrim("eq", n, num(0))),
		sDecl("i", tyIntegral, num(1)),
		sDecl("negative", tyBoolean, ePrim("eq", ePrim("index", s, i), num(45))),
		sCond(negative, []T{sAssign("i", num(2))}, nil),
		reject(ePrim("lt", n, i)),
		sDecl("acc", tyIntegral, num(0)),
		sWhile(ePrim("le", i, n), []T{ePrim("le", num(1), i)}, []T{
			sDecl("ch", tyIntegral, ePrim("index", s, i)),
			reject(ePrim("or", ePrim("lt", char, num(48)), ePrim("lt", num(57), char))),
			sDecl("digit", tyIntegral, ePrim("sub", char, num(48))),
			sCond(negative,
				[]T{sAssign("acc", ePrim("sub", scaled, digit)), reject(ePrim("lt", acc, low))},
				[]T{sAssign("acc", ePrim("add", scaled, digit)), reject(ePrim("lt", high, acc))}),
			sAssign("i", ePrim("add", i, num(1))),
		}),
		reject(ePrim("or", ePrim("lt", acc, low), ePrim("lt", high, acc))),
		sDecl("value", ty, acc),
		sRet(promoted(eVar("value"))),
	}
	t.gen = append(t.gen, fn(name, []T{param("s", tyString, false)}, tyOpt(ty), nil, nil, body))
	return name
}
