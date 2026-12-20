package prove

import "strings"

func isInvariantCall(e *Expr, wrapper, source string) bool {
	return e.K == ECall && e.X == wrapper && len(e.Args) == 1 &&
		e.Args[0].K == EVar && e.Args[0].X == source
}

// invariantFieldBody checks a generated wrapper forwarding its fields
// unchanged, in order, to a predicate over those fields.
func invariantFieldBody(p *Program, wrapper string, t *Ty, fields []string) *Expr {
	if !strings.HasPrefix(wrapper, "group_invariant_of_") {
		return nil
	}
	definition := p.fn(wrapper)
	if definition == nil || len(definition.Params) != 1 {
		return nil
	}
	receiver := definition.Params[0]
	if receiver.Mutable || !receiver.Ty.Eq(t) {
		return nil
	}
	forward := predHdr(definition, false)
	if forward == nil || forward.K != ECall || len(forward.Args) != len(fields) {
		return nil
	}
	helper := p.fn(forward.X)
	if helper == nil || len(helper.Params) != len(fields) {
		return nil
	}
	ps := make(map[string]bool, len(fields))
	for i, name := range fields {
		arg, param := forward.Args[i], helper.Params[i]
		if param.Mutable || param.Name != name || arg.K != EField ||
			arg.X != name || arg.E == nil || arg.E.K != EVar || arg.E.X != receiver.Name {
			return nil
		}
		ps[name] = true
	}
	raw := predHdr(helper, true)
	if raw == nil {
		return nil
	}
	body := flatX(func(name string, args []*Expr) *Expr {
		return callK(p, predDepth-2, true, name, args)
	}, ps, raw)
	if body == nil || flatX(func(string, []*Expr) *Expr { return nil }, ps, body) == nil {
		return nil
	}
	return body
}

func invariantConjuncts(c *Expr, out []*Expr) []*Expr {
	if isPrim(c, "and", 2) {
		return invariantConjuncts(c.Args[1], invariantConjuncts(c.Args[0], out))
	}
	return append(out, c)
}

func clauseReads(c *Expr, out []string) []string {
	switch c.K {
	case EVar:
		return append(out, c.X)
	case EField:
		return clauseReads(c.E, out)
	case EPrim:
		for _, arg := range c.Args {
			out = clauseReads(arg, out)
		}
	}
	return out
}

// returnInvariantChecks builds the affected invariant clauses followed
// by the original other ensures, under the Lean checked-copy rule.
func (fc *pcx) returnInvariantChecks(t *Ty, returned *Expr) ([]*Expr, bool) {
	if t == nil || t.K != TRecord || returned.K != ERecord || len(fc.fn.Ensure) == 0 {
		return nil, false
	}
	first := fc.fn.Ensure[0]
	if !isInvariantCall(first, first.X, "result") {
		return nil, false
	}
	fields := make([]string, len(t.Fields))
	for i, f := range t.Fields {
		fields[i] = f.Name
	}
	body := invariantFieldBody(fc.prog, first.X, t, fields)
	if body == nil {
		return nil, false
	}
	assigned := assignedIn(fc.fn.Body)
	conjuncts := invariantConjuncts(body, nil)
	for _, p := range fc.fn.Params {
		// The wrapper checks idConf, which excludes handle-bearing types.
		if p.Mutable || !p.Ty.Eq(t) || contains(assigned, p.Name) {
			continue
		}
		required := false
		for _, req := range fc.fn.Require {
			if isInvariantCall(req, first.X, p.Name) {
				required = true
				break
			}
		}
		if !required {
			continue
		}
		copied := copiedFields(p.Name, t, returned)
		if len(copied) == 0 {
			continue
		}
		var affected []*Expr
		retained := false
		for _, leaf := range conjuncts {
			reads := clauseReads(leaf, nil)
			copiedAll := true
			for _, read := range reads {
				if !contains(copied, read) {
					copiedAll = false
					break
				}
			}
			if copiedAll {
				retained = retained || len(reads) > 0
			} else {
				affected = append(affected, leaf)
			}
		}
		if retained {
			sigma := make(map[string]*Expr, len(fields))
			for _, f := range fields {
				sigma[f] = &Expr{K: EField, X: f, E: &Expr{K: EVar, X: "result"}}
			}
			for i, leaf := range affected {
				affected[i] = substE(sigma, leaf)
			}
			return append(affected, fc.fn.Ensure[1:]...), true
		}
	}
	return nil, false
}

func (fc *pcx) proveReturnEnsures(fs Facts, kv *Val, st AState, result *AVal, rf Facts, t *Ty, returned *Expr) *Unproven {
	if checks, ok := fc.returnInvariantChecks(t, returned); ok {
		if err := fc.proveEnsuresFor(checks, fs, kv, st, result, rf); err == nil {
			return nil
		}
	}
	return fc.proveEnsures(fs, kv, st, result, rf)
}
