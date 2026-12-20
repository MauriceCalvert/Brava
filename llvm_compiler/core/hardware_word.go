package core

import (
	"fmt"
	"math/big"
	"strings"

	"bravac/check"
	"bravac/parse"
)

var hardwareWordArity = map[string]int{
	"bit_and": 2, "bit_or": 2, "bit_xor": 2, "bit_not": 1,
	"shift_left": 2, "shift_right": 2, "rotate_left": 2, "rotate_right": 2,
	"wrap_add": 2, "wrap_sub": 2, "wrap_mul": 2,
	"bit": 2, "set_bit": 2, "clear_bit": 2, "toggle_bit": 2,
	"count_ones": 1, "count_zeros": 1, "count_leading_zeros": 1, "count_trailing_zeros": 1,
}

// hardwareWord recognizes the universe's fixed-width integer operations. A
// declaration of the same name belongs to its own package or unit.
func (t *translator) hardwareWord(c *parse.CallExpr, sym *check.Symbol, name string) (*check.TypeInfo, string) {
	if sym != nil && (sym.Kind != check.SymFunction || sym.Decl != nil) {
		return nil, ""
	}
	op := strings.TrimPrefix(name, "Hardware.")
	n, ok := hardwareWordArity[op]
	if !ok || len(c.Args) != n {
		return nil, ""
	}
	for _, a := range c.Args {
		if a.Name.Name != "" || a.Mutable || a.KeyExpr != nil {
			return nil, ""
		}
	}
	// Both provers bound the unsigned byte remainder and its signed
	// 32-bit counterpart after interpreting the high bit.
	word := t.typeOf(c.Args[0].Value)
	if word == nil || t.proof && (op != "wrap_add" || word.HardwareName != "Uint8" && word.HardwareName != "Int32") {
		return nil, ""
	}
	prefix := "Uint"
	if word.HwSigned {
		prefix = "Int"
	}
	switch word.HwBits {
	case 8, 16, 32, 64:
		if word.HardwareName == fmt.Sprintf("%s%d", prefix, word.HwBits) {
			return word, op
		}
	}
	return nil, ""
}

// fixedHardwarePower recognizes fixed-width words, whose digits
// are reduced before the result crosses an integer conversion.
func (t *translator) fixedHardwarePower(x *parse.BinaryExpr) *check.TypeInfo {
	word := t.typeOf(x.Left)
	if check.IsFixedHardwareInteger(word) {
		return word
	}
	return nil
}

func hardwareWordResult(word *check.TypeInfo, op string) *check.TypeInfo {
	switch {
	case op == "bit":
		return check.BuiltinTypes()["Boolean"]
	case strings.HasPrefix(op, "count_"):
		return check.BuiltinTypes()["Integral"]
	default:
		return word
	}
}

func (t *translator) hardwareWordCall(c *parse.CallExpr, sym *check.Symbol, name string) (T, bool) {
	word, op := t.hardwareWord(c, sym, name)
	if word == nil {
		return nil, false
	}
	args := make([]T, len(c.Args))
	for i, arg := range c.Args {
		args[i] = t.expr(arg.Value)
	}
	return t.hardwareWordOp(word, op, args, c), true
}

func (t *translator) hardwareWordOp(word *check.TypeInfo, op string, args []T, at parse.Node) T {
	fnName := fmt.Sprintf("hardware'%s'%s", op, word.HardwareName)
	if !t.genDone[fnName] {
		t.genDone[fnName] = true
		params := []T{param("a", tyIntegral, false)}
		if len(args) == 2 {
			paramType := tyIntegral
			if op == "wrap_pow" {
				maximum := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1))
				paramType = tyRange("", big.NewInt(0), maximum)
			}
			params = append(params, param("b", paramType, false))
		}
		result := t.ty(hardwareWordResult(word, op), at)
		if op == "wrap_pow" && hwUnsigned64(word) {
			maximum := new(big.Int).SetUint64(^uint64(0))
			result = tyRange("Hardware.Uint64", big.NewInt(0), maximum)
		}
		t.gen = append(t.gen, fn(fnName, params, result, nil, nil, hardwareWordBody(word, op)))
	}
	return eCall(fnName, args)
}

// hardwareWordBody operates on an unsigned word, then reads its resulting
// bit pattern as signed when the source type is signed. All divisors are
// positive and every bit index is reduced modulo the hardware width.
func hardwareWordBody(word *check.TypeInfo, op string) []T {
	n := func(v int) T { return eVal(valInt(big.NewInt(int64(v)))) }
	width, zero, one, two := n(word.HwBits), n(0), n(1), n(2)
	pow2 := func(e T) T { return ePrim("ipow", two, e) }
	size := pow2(width)
	u, b := eVar("u"), eVar("b")
	amt := ePrim("rem", b, width)
	low, high := pow2(amt), pow2(ePrim("sub", width, amt))
	body := []T{sDecl("u", tyIntegral, ePrim("rem", eVar("a"), size))}
	switch op {
	case "bit":
		bit := ePrim("rem", ePrim("quot", u, low), two)
		return append(body, sRet(ePrim("eq", bit, one)))
	case "count_ones", "count_zeros", "count_leading_zeros", "count_trailing_zeros":
		return append(body, hardwareCountBody(op, width, zero, one, two)...)
	}
	var r T
	switch op {
	case "bit_and", "bit_or", "bit_xor":
		body = append(body, hardwareBitwiseBody(op, size, zero, one, two)...)
		r = eVar("combined")
	case "bit_not":
		r = ePrim("sub", ePrim("sub", size, one), u)
	case "wrap_add":
		r = ePrim("add", u, b)
	case "wrap_sub":
		r = ePrim("sub", u, b)
	case "wrap_mul":
		r = ePrim("mul", u, b)
	case "wrap_pow":
		exponent, product := eVar("exponent"), eVar("product")
		body = append(body, sDecl("exponent", tyIntegral, b), sDecl("product", tyIntegral, one),
			sWhile(ePrim("lt", zero, exponent), nil, []T{
				sCond(ePrim("eq", ePrim("rem", exponent, two), one), []T{
					sAssign("product", ePrim("rem", ePrim("mul", product, u), size)),
				}, nil),
				sAssign("u", ePrim("rem", ePrim("mul", u, u), size)),
				sAssign("exponent", ePrim("quot", exponent, two)),
			}))
		r = product
	case "shift_left":
		r = ePrim("mul", u, low)
	case "shift_right":
		source := u
		if word.HwSigned {
			source = eVar("a")
		}
		r = ePrim("quot", source, low)
	case "rotate_left":
		r = ePrim("add", ePrim("rem", ePrim("mul", u, low), size), ePrim("quot", u, high))
	case "rotate_right":
		r = ePrim("add", ePrim("quot", u, low), ePrim("mul", ePrim("rem", u, low), high))
	case "set_bit", "clear_bit", "toggle_bit":
		bit := ePrim("rem", ePrim("quot", u, low), two)
		minusBit := ePrim("sub", one, bit)
		switch op {
		case "set_bit":
			r = ePrim("add", u, ePrim("mul", low, minusBit))
		case "clear_bit":
			r = ePrim("sub", u, ePrim("mul", low, bit))
		case "toggle_bit":
			r = ePrim("add", u, ePrim("mul", low, ePrim("sub", minusBit, bit)))
		}
	}
	body = append(body, sDecl("wordValue", tyIntegral, ePrim("rem", r, size)))
	if word.HwSigned {
		highBit := pow2(n(word.HwBits - 1))
		body = append(body, sCond(ePrim("le", highBit, eVar("wordValue")),
			[]T{sAssign("wordValue", ePrim("sub", eVar("wordValue"), size))}, nil))
	}
	return append(body, sRet(eVar("wordValue")))
}

// hardwareBitwiseBody combines the unsigned inputs one digit at a time.
func hardwareBitwiseBody(op string, size, zero, one, two T) []T {
	u, v, x, y := eVar("u"), eVar("v"), eVar("x"), eVar("y")
	weight, combined := eVar("weight"), eVar("combined")
	both := ePrim("mul", x, y)
	var bit T
	switch op {
	case "bit_and":
		bit = both
	case "bit_or":
		bit = ePrim("sub", ePrim("add", x, y), both)
	case "bit_xor":
		bit = ePrim("sub", ePrim("add", x, y), ePrim("mul", two, both))
	}
	return []T{
		sDecl("v", tyIntegral, ePrim("rem", eVar("b"), size)),
		sDecl("weight", tyIntegral, one),
		sDecl("combined", tyIntegral, zero),
		sWhile(eVal(valBool(true)), nil, []T{
			sCond(ePrim("and", ePrim("eq", u, zero), ePrim("eq", v, zero)), []T{sExit}, nil),
			sDecl("x", tyIntegral, ePrim("rem", u, two)),
			sDecl("y", tyIntegral, ePrim("rem", v, two)),
			sAssign("combined", ePrim("add", combined, ePrim("mul", bit, weight))),
			sAssign("weight", ePrim("mul", weight, two)),
			sAssign("u", ePrim("quot", u, two)),
			sAssign("v", ePrim("quot", v, two)),
		}),
	}
}

func hardwareCountBody(op string, width, zero, one, two T) []T {
	u, k := eVar("u"), eVar("count")
	bit := ePrim("rem", u, two)
	divide := sAssign("u", ePrim("quot", u, two))
	found := bit
	if op == "count_leading_zeros" || op == "count_trailing_zeros" {
		found = one
	}
	var advance []T
	if op == "count_trailing_zeros" {
		advance = append(advance, sCond(ePrim("eq", bit, one), []T{sExit}, nil))
	}
	advance = append(advance, sAssign("count", ePrim("add", k, found)), divide)
	result := k
	if op == "count_leading_zeros" || op == "count_zeros" {
		result = ePrim("sub", width, k)
	}
	body := []T{sDecl("count", tyIntegral, zero)}
	if op == "count_trailing_zeros" {
		body = append(body, sCond(ePrim("eq", u, zero), []T{sRet(width)}, nil))
	}
	loop := append([]T{sCond(ePrim("eq", u, zero), []T{sExit}, nil)}, advance...)
	return append(body, sWhile(eVal(valBool(true)), nil, loop), sRet(result))
}

// hardwareUint64Conversion binds the exact integer to the hardware range.
// The binding raises RangeOverflow if the integer is outside it.
func (t *translator) hardwareUint64Conversion(rt *check.TypeInfo, c *parse.CallExpr) T {
	name := "hardware'checkedUint64"
	if !t.genDone[name] {
		t.genDone[name] = true
		ty := t.ty(rt, c)
		t.gen = append(t.gen, fn(name, []T{param("x", tyIntegral, false)}, ty, nil, nil, []T{
			sDecl("wordValue", ty, eVar("x")), sRet(eVar("wordValue")),
		}))
	}
	return eCall(name, []T{t.expr(c.Args[0].Value)})
}
