package check

import (
	"strings"

	"bravac/parse"
)

// R-11-OVERLOAD-3 (finding #3585): a call chooses among overloads that differ
// in the contract of a `type U: C` parameter by the type its argument names
// (`pick(to = Altitude)`): the overloads whose contract that type satisfies
// stay, and none is E_CONTRACT_MISSING. Inside a generic body the named type
// is a type parameter known only by its own contract; an overload is on offer
// when that contract is, or implies, the overload's (Approximate, Exact and
// Discrete each imply Numeric); a body whose contract implies none on offer is
// E_CONTRACT_MISSING at the call.

// impliedContracts are the built-in contracts a type parameter's contract
// brings with it.
var impliedContracts = map[string][]string{
	"Approximate": {"Numeric"}, "Exact": {"Numeric"}, "Discrete": {"Numeric"},
	"Comparable": {"Equatable"},
}

// filterContracts narrows the overloads by the contracts of their placeholders
// (R-07-PARAM-3) and of their `type` parameters (R-11-OVERLOAD-3, #3585).
func (c *checker) filterContracts(call *parse.CallExpr, cands []*Symbol) []*Symbol {
	return c.filterTypeArgContract(call, c.filterParamContract(call, cands))
}

// typeArgument is the type call names for the `type` parameter p of fd: the
// argument bound to it by name or position, read as a type name.
func (c *checker) typeArgument(call *parse.CallExpr, fd *parse.FunctionDecl, pi int) (parse.Expr, *Symbol) {
	for i, a := range call.Args {
		if a.Name.Name == fd.Params[pi].Name.Name || (a.Name.Name == "" && i == pi) {
			if id, ok := a.Value.(*parse.IdentExpr); ok {
				return a.Value, c.cr.Refs[id]
			}
			return a.Value, nil
		}
	}
	return nil, nil
}

// typeArgFits reports whether the type named by sym meets the contract
// constraint of cand's parameter: (fits, known). A type parameter fits when
// its own contract is or implies the constraint.
func (c *checker) typeArgFits(sym *Symbol, constraint string) (bool, bool) {
	if sym == nil || sym.Type == nil || (sym.Kind != SymType && sym.Kind != SymTypeParam) {
		return false, false
	}
	builtin := !strings.Contains(constraint, "#")
	plain := constraint
	if i := strings.Index(constraint, "#"); i >= 0 {
		plain = constraint[:i]
	}
	if sym.Type.Kind == TkTypeParam {
		have := c.typeParamContract(sym.Type.ParamName)
		if have == constraint {
			return true, true
		}
		for _, imp := range impliedContracts[have] {
			if imp == constraint {
				return true, true
			}
		}
		return false, true
	}
	if !builtin {
		return typeDeclaresContract(c.cr, sym.Type, plain), true
	}
	return c.contractHolds(sym.Type, constraint)
}

// filterTypeArgContract keeps the overloads whose `type U: C` parameters take
// the types the call names. With none left, E_CONTRACT_MISSING at the first
// such argument and the list unchanged.
func (c *checker) filterTypeArgContract(call *parse.CallExpr, cands []*Symbol) []*Symbol {
	if len(cands) < 2 {
		return cands
	}
	var keep []*Symbol
	var refused parse.Expr
	var shown string
	named := false
	for _, cand := range cands {
		fd, ok := cand.Decl.(*parse.FunctionDecl)
		if !ok {
			return cands
		}
		fits := true
		for pi, p := range fd.Params {
			if p.TypeParam == nil {
				continue
			}
			arg, sym := c.typeArgument(call, fd, pi)
			if arg == nil {
				continue
			}
			named = true
			constraint := builtinContract(cand.Scope, constraintName(p.TypeParam.Constraint))
			if ok, known := c.typeArgFits(sym, constraint); known && !ok {
				fits = false
				if refused == nil {
					refused, shown = arg, sym.Name
				}
			}
		}
		if fits {
			keep = append(keep, cand)
		}
	}
	if !named || len(keep) > 0 {
		if len(keep) == 0 {
			return cands
		}
		return keep
	}
	c.errorf(parse.NodeSpan(refused), "E_CONTRACT_MISSING",
		"no overload of %q takes %s: it satisfies none of the contracts its `type` parameter is declared with (R-11-OVERLOAD-3)",
		calleeName(call.Func), shown)
	return cands
}
