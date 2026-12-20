package core

import (
	"math/big"
	"slices"

	"bravac/check"
	"bravac/parse"
)

// runTypeAttr: `T'first` / `T'last` of a scalar type that is not an integer
// range (finding #1394): an enumeration (its first and last literal), a
// `digits` or `delta` type (its declared bounds), `CodePoint` and a glyph subset
// (their code points), Boolean. Each is a compile-time constant of T (R-02-ATTR-1,
// R-02-ATTR-3), the value `typeAttr` folds for an integer range.
func (t *translator) runTypeAttr(x *parse.AttrExpr) (T, bool) {
	id, ok := x.X.(*parse.IdentExpr)
	if !ok {
		return nil, false
	}
	sym := t.cr.Refs[id]
	if sym == nil || sym.Type == nil {
		return nil, false
	}
	ti := sym.Type
	switch {
	case sym.Kind == check.SymType:
	case sym.Kind == check.SymTypeParam && t.subst != nil && t.subst[id.Name.Name] != nil:
		ti = t.subst[id.Name.Name]
	default:
		return nil, false
	}
	a := x.Attr.Name
	if a != "first" && a != "last" {
		return nil, false
	}
	switch ti.Kind {
	case check.TkEnum:
		if ti.EnumSubset || len(ti.EnumNames) == 0 {
			return nil, false
		}
		k := 0
		if a == "last" {
			k = len(ti.EnumNames) - 1
		}
		return eVal(valLit(t.nameOf(ti), k)), true
	case check.TkBoolean:
		return eVal(valBool(a == "last")), true
	case check.TkChar:
		if ti.CharSubset {
			if a == "first" {
				return eVal(valInt(big.NewInt(ti.Low))), true
			}
			return eVal(valInt(big.NewInt(ti.High))), true
		}
		if a == "first" {
			return eVal(valInt(big.NewInt(0))), true
		}
		return eVal(valInt(big.NewInt(0x10FFFF))), true
	case check.TkReal:
		lo, hi := floatBounds(ti)
		bits := lo
		if a == "last" {
			bits = hi
		}
		return eVal(valFlt(digitsOf(ti) <= 6, bits)), true
	case check.TkDecimal:
		lo, hi := ti.DecimalUnits()
		u := lo
		if a == "last" {
			u = hi
		}
		return eVal(valDec(u, ti.DecScale)), true
	}
	return nil, false
}

// scalarAttrNumber folds attributes that the checker can leave untyped in
// a conversion: the declared precision or a member's ordinal or declared code.
func (t *translator) scalarAttrNumber(x *parse.AttrExpr) (*big.Int, bool) {
	switch x.Attr.Name {
	case "ordinal", "code":
		if _, ordinal, ok := t.enumAttrMember(x.X); ok {
			if x.Attr.Name == "ordinal" {
				return big.NewInt(int64(ordinal) + 1), true
			}
			if ti := t.typeOf(x.X); ti != nil && ordinal < len(ti.EnumCodes) {
				return big.NewInt(ti.EnumCodes[ordinal]), true
			}
		}
	case "digits":
		if sym := t.typeSymOf(x.X); sym != nil {
			if decl, ok := sym.Decl.(*parse.TypeDecl); ok {
				switch ty := decl.Body.(type) {
				case *parse.ApproxType:
					return intLit(ty.Digits)
				case *parse.ExactType:
					return intLit(ty.Digits)
				}
			}
		}
	}
	return nil, false
}

func (t *translator) enumAttrMember(e parse.Expr) (string, int, bool) {
	var name string
	var ty *check.TypeInfo
	switch x := e.(type) {
	case *parse.IdentExpr:
		if sym := t.cr.Refs[x]; sym != nil && sym.Kind == check.SymConstant {
			if _, member := sym.Decl.(*parse.TypeDecl); member {
				name, ty = sym.Name, sym.Type
			}
		}
	case *parse.MemberExpr:
		if sym := t.typeSymOf(x.Object); sym != nil {
			name, ty = x.Member.Name, sym.Type
		}
	}
	if ty == nil || ty.Kind != check.TkEnum || ty.EnumSubset {
		return "", 0, false
	}
	ordinal := slices.Index(ty.EnumNames, name)
	return name, ordinal, ordinal >= 0
}
