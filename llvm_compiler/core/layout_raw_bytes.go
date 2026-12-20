package core

import (
	"math"
	"math/big"

	"bravac/check"
	"bravac/parse"
)

const byteBackedRawName = "Hardware.Raw'bytes"

func (t *translator) rawBytesType(at parse.Node) T {
	bytes := tyList(t.ty(check.BuiltinTypes()["Byte"], at))
	return tyRecord(byteBackedRawName, []string{"bytes", "bits"}, []T{bytes, tyIntegral})
}

func (t *translator) rawBytesConstructor(e parse.Expr) (*parse.CallExpr, bool) {
	c, ok := e.(*parse.CallExpr)
	if !ok || len(c.Args) < 1 || len(c.Args) > 2 || !positionalArgs(c) || check.HardwareRawOp(t.cr, c) != "Raw" {
		return nil, false
	}
	ti := check.AsList(t.typeOf(c.Args[0].Value))
	if ti == nil || ti.Kind != check.TkSequence {
		return nil, false
	}
	elem := typeArg(ti, ti.Elem, 0)
	return c, elem != nil && elem.Kind == check.TkByte
}

// rawBytesValue captures only the bytes the bit span occupies. The bits
// outside the span in its last byte remain unchanged.
func (t *translator) rawBytesValue(c *parse.CallExpr) T {
	byteList := tyList(t.ty(check.BuiltinTypes()["Byte"], c))
	bytes, bits := eVar("bytes"), eVar("bits")
	fullSize := ePrim("mul", ePrim("count", bytes), layoutInt(8))
	name := "raw'bytes"
	params := []T{param("bytes", byteList, false)}
	args := []T{t.expr(c.Args[0].Value)}
	body := []T{sRet(eRecord(byteBackedRawName, []string{"bytes", "bits"}, []T{bytes, fullSize}))}
	if len(c.Args) == 2 {
		name = "raw'sizedBytes"
		params = append(params, param("bits", tyRange("", big.NewInt(0), big.NewInt(math.MaxInt64)), false))
		args = append(args, t.expr(c.Args[1].Value))
		keep := eVar("keep")
		at := eVar("at")
		out := eVar("out")
		body = []T{
			sCond(ePrim("lt", fullSize, bits), []T{sRaise("indexOutOfRange")}, nil),
			sDecl("keep", tyIntegral, ePrim("quot", ePrim("add", bits, layoutInt(7)), layoutInt(8))),
			sDecl("out", byteList, eVal(valList(nil))),
			sDecl("at", tyIntegral, layoutInt(1)),
			sWhile(ePrim("le", at, keep), []T{ePrim("le", layoutInt(1), at)}, []T{
				sCase(ePrim("tryPos", bytes, at), []T{patSome("pos"), patNone}, [][]T{
					{sAssign("out", ePrim("append", out, ePrim("index", bytes, eVar("pos"))))},
					{sRaise("indexOutOfRange")},
				}),
				sAssign("at", ePrim("add", at, layoutInt(1))),
			}),
			sRet(eRecord(byteBackedRawName, []string{"bytes", "bits"}, []T{out, bits})),
		}
	}
	if !t.genDone[name] {
		t.genDone[name] = true
		t.gen = append(t.gen, fn(name, params, t.rawBytesType(c), nil, nil, body))
	}
	return eCall(name, args)
}

func rawFixedLayout(layout fixedLayout) bool {
	return layout.list == nil && layout.tagged == nil && layout.varint == nil && layout.optionalWidth == 0
}

func (t *translator) rawBytesInitializer(e parse.Expr) (T, bool) {
	if c, ok := t.rawBytesConstructor(e); ok {
		return t.rawBytesValue(c), true
	}
	if c, ok := e.(*parse.CallExpr); ok && check.HardwareRawOp(t.cr, c) == "encode" {
		return t.layoutEncode(c)
	}
	return nil, false
}

func (t *translator) rawBytesOperand(e parse.Expr) (T, bool) {
	if _, isCall := e.(*parse.CallExpr); isCall {
		return t.rawBytesInitializer(e)
	}
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Mutable || !check.IsHardwareRaw(sym.Type) {
		return nil, false
	}
	decl, ok := sym.Decl.(*parse.TypedVarDecl)
	if !ok || decl.CtorField || t.cr.ReassignedLocals[decl] {
		return nil, false
	}
	// A successfully translated declaration already captured the
	// bytes. Reading the binding must not translate its value again.
	init, ok := decl.Init.(*parse.CallExpr)
	if !ok {
		return nil, false
	}
	if _, ok := t.rawBytesConstructor(init); ok || check.HardwareRawOp(t.cr, init) == "encode" {
		return eVar(local(id.Name.Name)), true
	}
	return nil, false
}

func (t *translator) rawBytesCall(c *parse.CallExpr) (T, bool) {
	op := check.HardwareRawOp(t.cr, c)
	if (op != "to_bytes" && op != "bit_length") || len(c.Args) != 1 || !positionalArgs(c) {
		return nil, false
	}
	raw, ok := t.rawBytesOperand(c.Args[0].Value)
	if !ok {
		return nil, false
	}
	if op == "bit_length" {
		return eField(raw, "bits"), true
	}
	return eField(raw, "bytes"), true
}
