package check

import (
	"math/big"

	"bravac/parse"
)

// cteUniverseCall evaluates a call of a universe operation (a function the
// language provides with no declaration: `count`, `append`), by name or in
// method form, through cteCoreOp. handled is false when x is no such call
// or the operation is outside the model.
func cteUniverseCall(env *cteEnv, x *parse.CallExpr) (cteValue, *cteError, bool) {
	var name string
	var operands []parse.Expr
	// `Math.quotient(a, b)` / `Math.remainder(a, b)`: Euclidean (R-09-DIV-3)
	if m, ok := x.Func.(*parse.MemberExpr); ok && (m.Member.Name == "quotient" || m.Member.Name == "remainder") && len(x.Args) == 2 {
		if id, ok := m.Object.(*parse.IdentExpr); ok {
			if s := env.cr.Refs[id]; s != nil && s.Name == "Math" && (s.Kind == SymPackage || s.Kind == SymGateway) {
				var ops [2]cteValue
				for i, a := range x.Args {
					v, err := cteInterpret(env, a.Value)
					if err != nil {
						return cteValue{}, err, true
					}
					if v.kind != cvInt {
						return cteValue{}, cteErr(cteTypeMismatch, "cte: Math.%s of a non-integer", m.Member.Name), true
					}
					ops[i] = v
				}
				if ops[1].bigVal().Sign() == 0 {
					return cteValue{}, ctePanicErr("DivisionByZero", "Math.%s by zero", m.Member.Name), true
				}
				q, r := new(big.Int).DivMod(ops[0].bigVal(), ops[1].bigVal(), new(big.Int))
				if m.Member.Name == "quotient" {
					return cteBigInt(q), nil, true
				}
				return cteBigInt(r), nil, true
			}
		}
	}
	// `String.from_code_point(n)`: the one-glyph text of the code point n
	if m, ok := x.Func.(*parse.MemberExpr); ok && m.Member.Name == "from_code_point" && len(x.Args) == 1 && x.Args[0].Name.Name == "" {
		if id, ok := m.Object.(*parse.IdentExpr); ok {
			if s := env.cr.Refs[id]; s != nil && s.Kind == SymType && s.Name == "String" {
				v, err := cteInterpret(env, x.Args[0].Value)
				if err != nil {
					return cteValue{}, err, true
				}
				if v.kind != cvInt || v.n != nil || v.i < 0 || v.i > 0x10FFFF {
					return cteValue{}, cteErr(cteTypeMismatch, "cte: from_code_point of a non-code-point"), true
				}
				return cteString(string(rune(v.i))), nil, true
			}
		}
	}
	switch f := x.Func.(type) {
	case *parse.IdentExpr:
		sym := env.cr.Refs[f]
		if sym == nil || sym.Kind != SymFunction || sym.Decl != nil && !cteDebugCore(env, x, sym) {
			return cteValue{}, nil, false
		}
		name = f.Name.Name
	case *parse.MemberExpr:
		for _, target := range []*Symbol{env.cr.MethodOverload[x], env.cr.CoreMethodOverload[x], env.cr.Overload[x]} {
			if target != nil && !cteDebugCore(env, x, target) {
				return cteValue{}, nil, false
			}
		}
		if id, ok := f.Object.(*parse.IdentExpr); ok {
			if s := env.cr.Refs[id]; s != nil && (s.Kind == SymPackage || s.Kind == SymGateway || s.Kind == SymType) {
				return cteValue{}, nil, false
			}
		}
		name = f.Member.Name
		operands = append(operands, f.Object)
	default:
		return cteValue{}, nil, false
	}
	for _, a := range x.Args {
		if a.Name.Name != "" || a.KeyExpr != nil || a.Mutable || a.From {
			return cteValue{}, nil, false
		}
		operands = append(operands, a.Value)
	}
	vals := make([]cteValue, len(operands))
	given := make([]bool, len(operands))
	for i, e := range operands {
		v, err := cteInterpret(env, e)
		if err != nil {
			return cteValue{}, err, true
		}
		vals[i], given[i] = v, true
	}
	if len(vals) == 1 && vals[0].kind == cvEnum {
		// the universe's enumeration operations (R-17-DISC-1)
		switch name {
		case "image":
			return cteString(vals[0].s), nil, true
		case "ordinal":
			return cteInt(vals[0].i + 1), nil, true
		}
	}
	v, ok, err := cteCoreOp(env, name, vals, given)
	if !ok {
		return cteValue{}, nil, false
	}
	return v, err, true
}

// cteDebugCore reports a call, in a debugger evaluation, of a Core query
// whose body the run time provides (a declaration without a body):
// `get`, `contains`, `is_empty`, `first`, `last`, `abs`, `min`, `max`.
// cteCoreOp computes each with the Core's documented result.
func cteDebugCore(env *cteEnv, x *parse.CallExpr, sym *Symbol) bool {
	if !env.debugging() {
		return false
	}
	if target := env.cr.Overload[x]; target != nil {
		sym = target
	}
	switch sym.Name {
	case "get", "contains", "contains_key", "is_empty", "first", "last", "abs", "min", "max":
	default:
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	return ok && fd.Body == nil
}
