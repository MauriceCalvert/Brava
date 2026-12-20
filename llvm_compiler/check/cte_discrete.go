package check

import "bravac/parse"

// cteIsDiscreteFunc: fd is a function of package Discrete.
func cteIsDiscreteFunc(env *cteEnv, fd *parse.FunctionDecl) bool {
	if env.cr == nil || env.cr.Effects == nil {
		return false
	}
	for _, f := range env.cr.Effects.PackageFuncs["Discrete"][fd.Name.Name] {
		if f == fd {
			return true
		}
	}
	return false
}

// cteEnumVariants is the variant names of the enumeration type sym.
func cteEnumVariants(sym *Symbol) []string {
	td, ok := sym.Decl.(*parse.TypeDecl)
	if !ok {
		return nil
	}
	et, ok := td.Body.(*parse.EnumType)
	if !ok {
		return nil
	}
	names := make([]string, len(et.Variants))
	for i, v := range et.Variants {
		names[i] = v.Name
	}
	return names
}

// cteDiscreteCall evaluates a call of Discrete's operations (R-17-DISC-1) on
// an enumeration: `succ`, `pred`, `ordinal` (1-based), `image`, `count`,
// `val(T, n)` and `parse(T, s)`, a type named in the argument list read as
// the enumeration it names. For CodePoint, code is its Unicode scalar
// value. handled is false for any other call.
func cteDiscreteCall(env *cteEnv, x *parse.CallExpr, fd *parse.FunctionDecl) (cteValue, *cteError, bool) {
	name := fd.Name.Name
	switch name {
	case "succ", "pred", "ordinal", "image", "count", "val", "parse", "code":
	default:
		return cteValue{}, nil, false
	}
	var typeSym *Symbol
	var vals []cteValue
	for _, a := range x.Args {
		if a.Name.Name != "" && a.Name.Name != "of" {
			return cteValue{}, nil, false
		}
		if id, ok := a.Value.(*parse.IdentExpr); ok {
			if s := env.cr.Refs[id]; s != nil && s.Kind == SymType && s.Type != nil && s.Type.Kind == TkEnum {
				typeSym = s
				continue
			}
		}
		v, err := cteInterpret(env, a.Value)
		if err != nil {
			return cteValue{}, err, true
		}
		vals = append(vals, v)
	}
	switch name {
	case "code":
		if len(vals) != 1 || vals[0].kind != cvChar {
			return cteValue{}, nil, false
		}
		return cteInt(int64(vals[0].c)), nil, true
	case "succ", "pred", "ordinal", "image":
		if len(vals) != 1 || vals[0].kind != cvEnum {
			return cteValue{}, nil, false
		}
		v := vals[0]
		switch name {
		case "ordinal":
			return cteInt(v.i + 1), nil, true
		case "image":
			return cteString(v.s), nil, true
		}
		sym := cteEnumTypeNamed(env, v.typeName)
		if sym == nil {
			return cteValue{}, nil, false
		}
		names := cteEnumVariants(sym)
		j := v.i + 1
		if name == "pred" {
			j = v.i - 1
		}
		if j < 0 || j >= int64(len(names)) {
			return cteValue{}, ctePanicErr("RangeOverflow", "%s of %s out of range", name, v.s), true
		}
		return cteEnum(v.typeName, names[j], j), nil, true
	case "count":
		if typeSym == nil {
			return cteValue{}, nil, false
		}
		return cteInt(int64(len(cteEnumVariants(typeSym)))), nil, true
	case "val":
		if typeSym == nil || len(vals) != 1 || vals[0].kind != cvInt || vals[0].n != nil {
			return cteValue{}, nil, false
		}
		names := cteEnumVariants(typeSym)
		if vals[0].i < 1 || vals[0].i > int64(len(names)) {
			return cteValue{}, ctePanicErr("RangeOverflow", "val(%s, %d) out of range", typeSym.Name, vals[0].i), true
		}
		return cteEnum(typeSym.Name, names[vals[0].i-1], vals[0].i-1), nil, true
	case "parse":
		if typeSym == nil || len(vals) != 1 || vals[0].kind != cvString {
			return cteValue{}, nil, false
		}
		for i, n := range cteEnumVariants(typeSym) {
			if n == vals[0].s {
				return cteEnum(typeSym.Name, n, int64(i)), nil, true
			}
		}
		return cteValue{}, ctePanicErr("InvalidArgument", "parse(%s, %q): no such variant", typeSym.Name, vals[0].s), true
	}
	return cteValue{}, nil, false
}

// cteEnumTypeNamed finds the enumeration type of that name declared in the
// unit.
func cteEnumTypeNamed(env *cteEnv, name string) *Symbol {
	if env.cr == nil {
		return nil
	}
	for _, s := range env.cr.Symbols {
		if s != nil && s.Kind == SymType && s.Name == name && s.Type != nil && s.Type.Kind == TkEnum {
			return s
		}
	}
	return nil
}
