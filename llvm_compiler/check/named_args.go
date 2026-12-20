package check

import "bravac/parse"

// named_args.go — binding named arguments by name (R-11-NAMED-1,
// finding #498).
//
// Named arguments may be written in any order. Once a call's target is
// known, normaliseCallArgs rewrites the call's argument list into the
// callee's parameter order, so every later consumer — the checker's
// positional rules (the mutable-loan symmetry of R-00-MUTABLE-15, the
// overload scoring), and every lowering path of a call — binds argument
// i to parameter i. Before #498 the lowerer passed arguments in source
// order, so `f(h = 4, w = 3)` gave `w` the value 4. Argument evaluation
// order is not specified by chapter 9, so the reordering is unobservable
// except through the binding it fixes.

// namedArgSlots maps each argument of call to the index of the parameter
// of fd it binds to: a positional argument to its position, a named one
// to the parameter of that name. ok is false when a name matches no
// parameter, two arguments bind the same parameter, or an argument is
// not an ordinary (named or positional) argument.
//
// offset is the number of leading parameters bound outside call.Args —
// 1 for a method-style call `v.f(...)`, whose receiver is the first
// parameter — so positional argument i binds parameter i+offset.
func namedArgSlots(call *parse.CallExpr, fd *parse.FunctionDecl, offset int) (slots []int, ok bool) {
	slots = make([]int, len(call.Args))
	taken := make([]bool, len(fd.Params))
	for i, a := range call.Args {
		if a.KeyExpr != nil || a.KeyText || a.From {
			return nil, false
		}
		j := i + offset
		if a.Name.Name != "" {
			j = -1
			for k := offset; k < len(fd.Params); k++ {
				if fd.Params[k].Name.Name == a.Name.Name {
					j = k
					break
				}
			}
		}
		if j < 0 || j >= len(fd.Params) || taken[j] {
			return nil, false
		}
		taken[j] = true
		slots[i] = j
	}
	return slots, true
}

// namesFit reports whether every named argument of call names a
// distinct parameter of cand (R-11-NAMED-1: an overload without such a
// parameter is not a candidate).
func namesFit(call *parse.CallExpr, cand *Symbol) bool {
	fd, ok := cand.Decl.(*parse.FunctionDecl)
	if !ok {
		return true
	}
	_, ok = namedArgSlots(call, fd, 0)
	return ok
}

// filterNamesFit keeps the candidates whose parameters every named
// argument of call names. When none does, cands is returned unchanged so
// the existing diagnostics (and the auto-fit of signature-less stubs)
// still apply.
func filterNamesFit(call *parse.CallExpr, cands []*Symbol) []*Symbol {
	named := false
	for _, a := range call.Args {
		if a.Name.Name != "" && !a.KeyText {
			named = true
			break
		}
	}
	if !named {
		return cands
	}
	var out []*Symbol
	for _, c := range cands {
		if namesFit(call, c) {
			out = append(out, c)
		}
	}
	if len(out) == 0 {
		return cands
	}
	return out
}

// normaliseCallArgs reorders call.Args into the parameter order of the
// resolved callee target (see NormaliseArgs).
func normaliseCallArgs(call *parse.CallExpr, target *Symbol) {
	if call == nil || target == nil {
		return
	}
	if fd, ok := target.Decl.(*parse.FunctionDecl); ok && fd != nil {
		NormaliseArgs(call, fd, 0)
	}
}

// NormaliseArgs reorders call.Args into fd's parameter order, the first
// offset parameters being bound outside call.Args (a method receiver).
// A parameter left out between supplied ones takes its declared default
// (a stdlib declaration may still carry one; user parameters have none,
// R-11-NODEFAULT-1), written as a named argument; trailing omitted
// parameters are left to the lowerer's default filling, as before. A
// call whose names do not all bind is left alone for the diagnostics.
// The rewrite is idempotent.
func NormaliseArgs(call *parse.CallExpr, fd *parse.FunctionDecl, offset int) {
	if call == nil || fd == nil || len(call.Args) < 2 {
		return
	}
	slots, ok := namedArgSlots(call, fd, offset)
	if !ok {
		return
	}
	inOrder := true
	for i, j := range slots {
		if i+offset != j {
			inOrder = false
			break
		}
	}
	if inOrder {
		return
	}
	byParam := make([]*parse.Argument, len(fd.Params))
	last := -1
	for i, j := range slots {
		a := call.Args[i]
		byParam[j] = &a
		if j > last {
			last = j
		}
	}
	srcOf := make([]int, len(fd.Params))
	for i, j := range slots {
		srcOf[j] = i
	}
	out := make([]parse.Argument, 0, last+1)
	src := make([]int, 0, last+1)
	for j := offset; j <= last; j++ {
		if byParam[j] != nil {
			out = append(out, *byParam[j])
			src = append(src, srcOf[j])
			continue
		}
		if fd.Params[j].Default == nil {
			return // a gap with no default: leave the call for the arity rules
		}
		out = append(out, parse.Argument{
			Span:  call.Span,
			Name:  fd.Params[j].Name,
			Value: fd.Params[j].Default,
		})
		src = append(src, len(call.Args)+j) // a default runs after the written arguments
	}
	call.Args = out
	call.ArgSource = src
}

// resolveMethodCall picks the target of a method-style call `v.f(args)`
// of a user function whose first parameter takes the receiver v, a group
// or class value (finding #499). It records the pick in
// cr.MethodOverload, puts the arguments in parameter order (#498), and
// returns the call's result type, or nil when the call is not such a
// call. Candidates are the user functions named f visible from the call
// with one parameter more than the call has arguments; each is scored
// like a bare call (checkCallArity), the receiver included, so the
// overload whose first parameter is v's own type wins.
func (c *checker) resolveMethodCall(x *parse.CallExpr) *TypeInfo {
	mem, ok := x.Func.(*parse.MemberExpr)
	if !ok || c.scope == nil {
		return nil
	}
	if obj, ok := mem.Object.(*parse.IdentExpr); ok {
		if s := c.cr.Refs[obj]; s != nil && (s.Kind == SymPackage || s.Kind == SymType) {
			return nil
		}
	}
	recv := c.cr.TypeOf[mem.Object]
	if recv == nil {
		return nil
	}
	switch recv.Kind {
	case TkGroup, TkClass:
	case TkIntegral, TkCountable, TkRange, TkByte, TkBoolean, TkEnum, TkChar, TkReal, TkDecimal:
		// a scalar receiver: `v.twice()` is `twice(v)` of a user
		// function as well (R-11-ARITY-1, the method form's one rule)
	default:
		return nil
	}
	for _, f := range recv.Fields {
		if f.Name == mem.Member.Name {
			return nil // a function-valued field
		}
	}
	var best *Symbol
	bestScore := -1
	for _, cand := range dedupByDecl(c.scope.LookupAll(mem.Member.Name)) {
		if cand == nil || cand.Kind != SymFunction || cand.Type == nil || cand.Type.Kind != TkFunc {
			continue
		}
		fd, ok := cand.Decl.(*parse.FunctionDecl)
		if !ok || fd == nil || len(fd.Params) != len(x.Args)+1 || len(cand.Type.Params) != len(fd.Params) {
			continue
		}
		if _, user := c.cr.Symbols[fd]; !user {
			continue
		}
		slots, ok := namedArgSlots(x, fd, 1)
		if !ok {
			continue
		}
		score := methodArgScore(c, recv, cand.Type.Params[0])
		if score == 0 {
			continue
		}
		for i, j := range slots {
			score += methodArgScore(c, c.cr.TypeOf[x.Args[i].Value], cand.Type.Params[j])
		}
		if score > bestScore {
			best, bestScore = cand, score
		}
	}
	if best == nil {
		return nil
	}
	c.cr.MethodOverload[x] = best
	NormaliseArgs(x, best.Decl.(*parse.FunctionDecl), 1)
	if len(best.Type.Returns) == 1 {
		if rt := best.Type.Returns[0]; rt != nil && rt.Kind != TkTypeParam && rt.Kind != TkBad {
			return rt
		}
	}
	return nil
}

// methodArgScore scores one argument type against a parameter type the
// way checkCallArity does: the same declared type 3, the same kind 2,
// assignable 1, otherwise 0.
func methodArgScore(c *checker, at, pt *TypeInfo) int {
	switch {
	case at == nil || pt == nil:
		return 1
	case at.Kind != TkBad && c.sameNominal(at, pt):
		return 3
	case at.Kind == pt.Kind:
		return 2
	case assignable(at, pt):
		return 1
	}
	return 0
}
