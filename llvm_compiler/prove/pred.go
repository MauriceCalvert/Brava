package prove

// Predicate calls in conditions and record fields (findings #803, #1338,
// #1340; Lean `flatX`, `callK`, `substE`, `predHdr`, `expandC1` in Proof.lean,
// soundness in PredFrag.lean).
//
// A predicate is a function of the program whose body is the single statement
// `return c`, with a Boolean result, no require, parameters whose binding
// returns the argument unchanged (idConf: ranges, Integral, decimals, Boolean,
// enumerations, and records of those, R-02-CONV-2), and c in the predicate
// fragment over its parameters (flatX: literals, enumeration literals
// included, the parameters, field reads, + - *, negation, comparisons, not,
// and, or, and a call of another predicate on arguments that are field paths
// over the parameters, to the depth predDepth; a predicate that calls itself
// runs out of the depth and is no predicate; a predicate another predicate
// calls has no ensure). A call of it whose arguments are field paths is read
// as c with each parameter replaced by its argument (callK), where a condition
// is assumed or proven: acheckAll, refineF, proveEnsures, reqAt1, callResult.
// The call itself is still analysed as a call by aexpr.

// idConf: a predicate's parameter type (Lean `Ty.idConf`): a scalar whose
// binding returns the value unchanged, an enumeration, or a record of such
// fields, a field that is itself a record included, to any depth.
func idConf(t *Ty) bool {
	if t == nil {
		return false
	}
	switch t.K {
	case TRange, TIntegral, TDecimal, TBoolean, TEnum:
		return true
	case TRecord:
		for _, f := range t.Fields {
			if !idConf(f.Ty) {
				return false
			}
		}
		return true
	}
	return false
}

// predDepth: how many predicates may nest (Lean `predDepth`).
const predDepth = 5

// isPath: a variable, or a field of a path, over the variables ok accepts
// (Lean `isPath`).
func isPath(ok func(string) bool, c *Expr) bool {
	switch c.K {
	case EVar:
		return ok(c.X)
	case EField:
		return isPath(ok, c.E)
	case EVal:
		// a literal argument (finding #814: `permitted(r, ArchiveLog)`)
		return c.V.K == VInt || c.V.K == VBool || c.V.K == VLit
	}
	return false
}

// substE: each variable replaced through sigma (a variable it does not name
// stays; the first entry of a name wins in the caller's map construction;
// Lean `substE`).
func substE(sigma map[string]*Expr, c *Expr) *Expr {
	switch c.K {
	case EVar:
		if y, ok := sigma[c.X]; ok {
			return y
		}
		return c
	case EField:
		n := *c
		n.E = substE(sigma, c.E)
		return &n
	case EPrim:
		if len(c.Args) == 1 || len(c.Args) == 2 {
			n := *c
			n.Args = make([]*Expr, len(c.Args))
			for i, a := range c.Args {
				n.Args[i] = substE(sigma, a)
			}
			return &n
		}
	}
	return c
}

// predHdr: the condition of a predicate's header, or nil (Lean `predHdr`).
// nested: another predicate calls it, so it has no ensure.
func predHdr(f *Fn, nested bool) *Expr {
	if f == nil || f.Result == nil || f.Result.K != TBoolean || len(f.Require) != 0 {
		return nil
	}
	if nested && len(f.Ensure) != 0 {
		return nil
	}
	if len(f.Body) != 1 || f.Body[0].K != SRet || f.Body[0].E == nil {
		return nil
	}
	for _, p := range f.Params {
		if !idConf(p.Ty) {
			return nil
		}
	}
	return f.Body[0].E
}

// flatX: the condition c over the parameters ps as a call-free fragment
// expression, a call read by kappa when each argument is a field path over ps;
// nil when c is outside the fragment (Lean `flatX`).
func flatX(kappa func(string, []*Expr) *Expr, ps map[string]bool, c *Expr) *Expr {
	switch c.K {
	case EVal:
		if c.V.K == VInt || c.V.K == VBool || c.V.K == VLit {
			return c
		}
	case EVar:
		if ps[c.X] {
			return c
		}
	case EField:
		if e := flatX(kappa, ps, c.E); e != nil {
			n := *c
			n.E = e
			return &n
		}
	case EPrim:
		switch len(c.Args) {
		case 1:
			if c.Op.Op == "neg" || c.Op.Op == "not" {
				if a := flatX(kappa, ps, c.Args[0]); a != nil {
					n := *c
					n.Args = []*Expr{a}
					return &n
				}
			}
		case 2:
			switch c.Op.Op {
			case "add", "sub", "mul", "lt", "le", "eq", "ne", "and", "or":
				a := flatX(kappa, ps, c.Args[0])
				if a == nil {
					return nil
				}
				b := flatX(kappa, ps, c.Args[1])
				if b == nil {
					return nil
				}
				n := *c
				n.Args = []*Expr{a, b}
				return &n
			}
		}
	case ECall:
		for _, a := range c.Args {
			if !isPath(func(x string) bool { return ps[x] }, a) {
				return nil
			}
		}
		return kappa(c.X, c.Args)
	}
	return nil
}

// callK: the call of the predicate g on arguments args (field paths over the
// caller's variables) as a call-free condition over those variables: g's
// condition, its calls read the same way to the depth d, each parameter
// replaced by its argument; nil when g is no such predicate (Lean `callK`).
func callK(p *Program, d int, nested bool, g string, args []*Expr) *Expr {
	if d == 0 {
		return nil
	}
	f := p.fn(g)
	c := predHdr(f, nested)
	if c == nil || len(f.Params) != len(args) {
		return nil
	}
	ps := map[string]bool{}
	sigma := map[string]*Expr{}
	for i, q := range f.Params {
		ps[q.Name] = true
		if _, dup := sigma[q.Name]; !dup {
			sigma[q.Name] = args[i]
		}
	}
	b := flatX(func(h string, as []*Expr) *Expr { return callK(p, d-1, true, h, as) }, ps, c)
	if b == nil {
		return nil
	}
	return substE(sigma, b)
}

// expandC: expandC1 at every operand of not, and, or (finding #802; Lean
// `expandC`, soundness `refineX_sound` in PredSound.lean): a predicate call
// nested in a Boolean combination is read as its condition there too.
func expandC(p *Program, c *Expr) *Expr {
	if c.K == EPrim {
		switch {
		case len(c.Args) == 1 && c.Op.Op == "not",
			len(c.Args) == 2 && (c.Op.Op == "and" || c.Op.Op == "or"):
			n := *c
			n.Args = make([]*Expr, len(c.Args))
			for i, a := range c.Args {
				n.Args[i] = expandC(p, a)
			}
			return &n
		}
	}
	return expandC1(p, c)
}

const maxPredicateCacheEntries = 4096

// expandC1: a call of a predicate of p whose arguments are field paths as the
// predicate's condition over those paths (callK); any other condition
// unchanged (Lean `expandC1`).
func expandC1(p *Program, c *Expr) *Expr {
	if p == nil || c.K != ECall {
		return c
	}
	if cached, ok := p.expandedPredicates[c]; ok {
		return cached
	}
	for _, a := range c.Args {
		if !isPath(func(string) bool { return true }, a) {
			return c
		}
	}
	result := callK(p, predDepth, false, c.X, c.Args)
	if result == nil {
		result = c
	}
	if len(p.expandedPredicates) < maxPredicateCacheEntries {
		if p.expandedPredicates == nil {
			p.expandedPredicates = make(map[*Expr]*Expr)
		}
		p.expandedPredicates[c] = result
	}
	return result
}

// setFieldAV: a record's fields with field f known as v (the first field of
// that name; Lean `setFieldAV`).
func setFieldAV(fs []AField, f string, v *AVal) []AField {
	out := append([]AField{}, fs...)
	for i, g := range out {
		if g.Name == f {
			out[i] = AField{g.Name, v}
			return out
		}
	}
	return out
}

// fieldLookup: what a record's abstraction knows of field f, and whether it
// has one (Lean `List.lookup` on the fields).
func fieldLookup(fs []AField, f string) (*AVal, bool) {
	for _, g := range fs {
		if g.Name == f {
			return g.V, true
		}
	}
	return nil, false
}
