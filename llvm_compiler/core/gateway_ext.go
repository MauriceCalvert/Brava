package core

import (
	"fmt"

	"bravac/check"
	"bravac/parse"
)

// The `is external` bindings of a gateway (R-16-EXT-1, R-16-EXT-2) in the run mode. A call is one
// step of the gateway `Gateway.f` (rationale 27 section 7, 8): the answer is the oracle's, the
// guard refuses one that is not a value of the declared result type or breaks the binding's
// `ensure` (a ForeignFault, R-16-EXT-2), and every theorem holds for every answer. The
// binding's `ensure`, with `f'result` read as `result` and the parameters by name, is part of the
// gateway declaration. Several results are one record `Ret'Gateway.f` of `r1`, `r2`, ...

// gatewayNameOf: the binding ef's gateway step name `Gateway.f`.
func (t *translator) gatewayNameOf(ef *parse.ExternalFunction) string {
	if g := t.gwOf[ef]; g != "" {
		return g + "." + ef.Name.Name
	}
	if sym := t.cr.Symbols[ef]; sym != nil && sym.Scope != nil {
		if owner, ok := sym.Scope.Owner.(*parse.GatewayDecl); ok && len(owner.Name) != 0 {
			return owner.Name[len(owner.Name)-1].Name + "." + ef.Name.Name
		}
	}
	return ef.Name.Name
}

// externalCall translates a call of a gateway's `is external` binding.
func (t *translator) externalCall(c *parse.CallExpr, sym *check.Symbol) (T, bool) {
	if t.proof || sym == nil {
		return nil, false
	}
	ef, ok := sym.Decl.(*parse.ExternalFunction)
	if !ok {
		return nil, false
	}
	fs := t.cr.Symbols[ef]
	if fs == nil || fs.Type == nil || fs.Type.Kind != check.TkFunc || len(c.Args) != len(ef.Params) {
		t.unsupported(c, "a call of the gateway binding %s with no resolved signature", ef.Name.Name)
		return bad, true
	}
	args, ok := t.orderArgs(c, ef.Params)
	if !ok {
		return bad, true
	}
	var ps, es []T
	var pnames []string
	for i, a := range args {
		if a.Mutable || fs.Type.Params[i] == nil {
			t.unsupported(c, "a `mutable` argument of the gateway binding %s", ef.Name.Name)
			return bad, true
		}
		ps = append(ps, t.ty(fs.Type.Params[i], c))
		es = append(es, t.exprAs(a.Value, fs.Type.Params[i]))
		pnames = append(pnames, local(ef.Params[i].Name.Name))
	}
	var res T = "boolean"
	switch rs := fs.Type.Returns; {
	case len(rs) == 1 && rs[0] != nil && rs[0].Kind != check.TkUnit:
		res = t.ty(rs[0], c)
	case len(rs) > 1:
		fnames := make([]string, len(rs))
		ftys := make([]T, len(rs))
		for i, r := range rs {
			fnames[i] = fmt.Sprintf("r%d", i+1)
			ftys[i] = t.ty(r, c)
		}
		res = tyRecord("Ret'"+t.gatewayNameOf(ef), fnames, ftys)
	}
	name := t.gatewayNameOf(ef)
	enc, _ := Encode(map[string]T{"p": ps, "r": res})
	if t.gwSig == nil {
		t.gwSig = map[string]string{}
	}
	if old, seen := t.gwSig[name]; !seen {
		t.gwSig[name] = string(enc)
		var ens []T
		saved, savedRes := t.inEnsure, t.resFn
		t.inEnsure = true
		for _, e := range ef.Ensures {
			if _, isNone := e.(*parse.NoneLit); !isNone {
				ens = append(ens, t.expr(e))
			}
		}
		t.inEnsure, t.resFn = saved, savedRes
		t.userGws = append(t.userGws, gatewayEns(name, ps, pnames, res, ens))
	} else if old != string(enc) {
		t.unsupported(c, "the gateway binding %s called with two signatures", name)
		return bad, true
	}
	return eGateway(name, es...), true
}

// deterministicProvider admits a scalar return computed only from its
// parameters, literals, scalar conversions, and the supported Hardware
// word intrinsics. The checker does not summarize gateway body purity in
// PurityOf, so unknown source calls retain the original oracle boundary.
func (t *translator) deterministicProvider(fd *parse.FunctionDecl) bool {
	if len(fd.Body.Stmts) != 1 || len(fd.Locals) != 0 {
		return false
	}
	ret, ok := fd.Body.Stmts[0].(*parse.ReturnStmt)
	if !ok || len(ret.Values) != 1 {
		return false
	}
	known := false
	t.inUnitOf(fd, func() { known = t.providerScalarExpr(fd, ret.Values[0]) })
	return known
}

func (t *translator) providerScalarExpr(fd *parse.FunctionDecl, e parse.Expr) bool {
	switch x := e.(type) {
	case *parse.IntLiteral, *parse.BoolLit:
		return true
	case *parse.IdentExpr:
		sym := t.cr.Refs[x]
		return sym != nil && sym.Kind == check.SymParameter && sym.Decl == fd
	case *parse.CallExpr:
		if !positionalArgs(x) {
			return false
		}
		sym, name := t.calleeSym(x)
		word, _ := t.hardwareWord(x, sym, name)
		if word == nil {
			if sym == nil || sym.Kind != check.SymType || sym.Type == nil || len(x.Args) != 1 ||
				sym.Type.HardwareName != "" && sym.Type.HwBits == 0 {
				return false
			}
			switch sym.Type.Kind {
			case check.TkBoolean, check.TkByte, check.TkIntegral, check.TkRange:
			default:
				return false
			}
		}
		for _, arg := range x.Args {
			if !t.providerScalarExpr(fd, arg.Value) {
				return false
			}
		}
		return true
	default:
		return false
	}
}
