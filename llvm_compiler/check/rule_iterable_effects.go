package check

import (
	"fmt"
	"strings"

	"bravac/parse"
)

// R-06-ITER-EFFECT-1 (finding #1294): an `Iterable(T)` carries the purity
// and panic set of the computation its advancing operation runs, as a
// function type does (R-11-FNTYPE-1/2). A value bound to an Iterable slot
// is checked against the slot's type where it is created: a lazy pipeline
// whose step functions are impure or can raise a catchable panic, and a
// yield function whose body is, fit only a slot whose type says so. A slot
// whose type states no effect is pure and `panics none`, the strictest
// type, so a consumer that advances it (a `for`, a terminal operation) is
// pure exactly when the iterable it is given is.

// iterableSlot reports whether to is an `Iterable(T)` slot (optionally
// behind a reference wrapper) and returns it unwrapped.
func (c *checker) iterableSlot(to *TypeInfo) (*TypeInfo, bool) {
	to = unwrapRef(to)
	if to != nil && (IsIterableContract(c.cr, to) ||
		(to.Kind == TkContract && len(to.Params) == 1 && to.GenericName == "Iterable")) {
		// GenericName: a slot imported from another unit names that unit's
		// own contract object
		return to, true
	}
	return nil, false
}

// checkIterableValue judges the lazy effects of the value e bound to the
// Iterable slot `to` against the effects the slot's type states.
func (c *checker) checkIterableValue(e parse.Expr, to *TypeInfo, what string) {
	v, desc, ok := c.lazyEffects(e)
	if !ok {
		// a value that is not itself lazy but whose type states effects
		// (a parameter `Iterable(Byte) impure`), or an object of a class
		// implementing Iterable (judged at creation, from its
		// `iterator` and `next`)
		if t := c.typedIterEffect(e); t != nil {
			if c.iterSlotAdvances {
				return // handed to a Core operation: it advances at the call
			}
			v, desc, ok = effectsOfType(c.cr, t), "the value, whose type", true
		} else if cv, cdesc, cok := c.classIterEffects(e); cok {
			v, desc, ok = cv, cdesc, true
		}
		if !ok {
			return
		}
	}
	if m := c.funcTypeMisfit(v, to); m != "" {
		c.errorf(parse.NodeSpan(e), "E_TYPE",
			"%s expects %s, which is %s, but %s advances with effects: %s (R-06-ITER-EFFECT-1)",
			what, c.bindTypeName(to), iterEffectText(to), desc, m)
	}
}

// lazyEffects returns the effects advancing the lazy value e performs and
// a description of its source. ok is false for a value that is not lazy
// (a collection, a range, a materialised result): its effects were run
// where it was made.
func (c *checker) lazyEffects(e parse.Expr) (v valueEffects, desc string, ok bool) {
	if view, isView := e.(*parse.IndexExpr); isView && view.Via == "at" {
		if inner, _, lazy := c.lazyEffects(view.Index); lazy {
			return inner, "the index stream of this at view", true
		}
		if t := c.typedIterEffect(view.Index); t != nil {
			return effectsOfType(c.cr, t), "the index stream of this at view", true
		}
		return c.classIterEffects(view.Index)
	}
	// a yield function's stream runs the function's body on every advance
	if call, isCall := e.(*parse.CallExpr); isCall {
		if fd := c.calleeDecl(call); fd != nil && fd.Yields {
			if sym := c.callTargetSym(call); sym != nil && sym.Kind == SymFunction {
				return c.effectsOfFunction(sym), fmt.Sprintf("the stream of yield function %q", fd.Name.Name), true
			}
			return v, "", false
		}
	}
	if !isPipelineExpr(e) {
		return v, "", false
	}
	// a lazy pipeline: each step's function expression runs on every
	// advance, and so does the pipeline it is built over
	merged := valueEffects{}
	seenP, seenR := map[string]bool{}, map[string]bool{}
	merge := func(w valueEffects) {
		merged.impure = merged.impure || w.impure
		merged.open = merged.open || w.open
		for _, n := range w.payloads {
			if !seenP[n] {
				seenP[n] = true
				merged.payloads = append(merged.payloads, n)
			}
		}
		for _, n := range w.resources {
			if !seenR[n] {
				seenR[n] = true
				merged.resources = append(merged.resources, n)
			}
		}
	}
	cur := e
	for {
		call, isCall := cur.(*parse.CallExpr)
		if !isCall || !isPipelineExpr(cur) {
			break
		}
		var recv parse.Expr
		args := call.Args
		switch f := call.Func.(type) {
		case *parse.MemberExpr:
			recv = f.Object
		case *parse.IdentExpr:
			if len(args) > 0 {
				recv = args[0].Value
				args = args[1:]
			}
		}
		for _, a := range args {
			merge(c.exprEffects(a.Value))
		}
		if recv == nil {
			break
		}
		if inner, _, lazy := c.lazyEffects(recv); lazy {
			merge(inner)
		} else if t := c.typedIterEffect(recv); t != nil {
			merge(effectsOfType(c.cr, t))
		} else if cv, _, cok := c.classIterEffects(recv); cok {
			merge(cv)
		}
		cur = recv
	}
	return merged, "this lazy pipeline", true
}

// exprEffects returns the effects evaluating e performs: the purity and
// catchable panics of every function it calls, and of every function
// value it calls through its type.
func (c *checker) exprEffects(e parse.Expr) valueEffects {
	var v valueEffects
	seenP, seenR := map[string]bool{}, map[string]bool{}
	add := func(w valueEffects) {
		v.impure = v.impure || w.impure
		v.open = v.open || w.open
		for _, n := range w.payloads {
			if !seenP[n] {
				seenP[n] = true
				v.payloads = append(v.payloads, n)
			}
		}
		for _, n := range w.resources {
			if !seenR[n] {
				seenR[n] = true
				v.resources = append(v.resources, n)
			}
		}
	}
	parse.Walk(e, func(n parse.Node) {
		call, ok := n.(*parse.CallExpr)
		if !ok {
			return
		}
		if vt := c.valueCallType(call); vt != nil {
			add(effectsOfType(c.cr, vt))
			return
		}
		if c.callImpureLeaf(call) {
			v.impure = true
		}
		sym := c.cr.Overload[call]
		if sym == nil {
			sym = c.callTargetSym(call)
		}
		if sym == nil || sym.Kind != SymFunction {
			return
		}
		if fd, ok := sym.Decl.(*parse.FunctionDecl); ok && fd != nil && fd.Body != nil {
			add(c.effectsOfFunction(sym))
		}
	})
	return v
}

// isEffectIterType reports whether ti is an Iterable(T) or Iterator(T)
// type: the types that carry effects besides a function type.
func (c *checker) isEffectIterType(ti *TypeInfo) bool {
	ti = unwrapRef(ti)
	if ti == nil || ti.Kind != TkContract || len(ti.Params) != 1 {
		return false
	}
	if IsIterableContract(c.cr, ti) || ti.GenericName == "Iterable" || ti.GenericName == "Iterator" {
		// GenericName: an instance imported from another unit, whose
		// contract object is that unit's own
		return true
	}
	base := ti
	if ti.InstanceOf != nil {
		base = ti.InstanceOf
	}
	return (c.cr.IteratorContract != nil && base == c.cr.IteratorContract) || DisplayName(c.cr, base) == "Iterator"
}

// typedIterEffect returns the effect-carrying Iterable/Iterator type of
// the value e, or nil when e's type states no effect.
func (c *checker) typedIterEffect(e parse.Expr) *TypeInfo {
	if e == nil {
		return nil
	}
	t := c.cr.TypeOf[e]
	if t == nil {
		t = c.cr.ExprTypes[e]
	}
	t = unwrapRef(t)
	if !c.isEffectIterType(t) || !(t.FnImpure || t.FnPanicsAny || len(t.FnPanics) > 0) {
		return nil
	}
	return t
}

// iterTypesOf returns the effect-carrying iterable types advanced when
// the value e is consumed: its own type, and the source of every lazy
// step it is built over.
func (c *checker) iterTypesOf(e parse.Expr) []*TypeInfo {
	var out []*TypeInfo
	for e != nil {
		if t := c.typedIterEffect(e); t != nil {
			out = append(out, t)
		}
		if view, ok := e.(*parse.IndexExpr); ok && view.Via == "at" {
			e = view.Index
			continue
		}
		if !isPipelineExpr(e) {
			break
		}
		call, ok := e.(*parse.CallExpr)
		if !ok {
			break
		}
		var recv parse.Expr
		switch f := call.Func.(type) {
		case *parse.MemberExpr:
			recv = f.Object
		case *parse.IdentExpr:
			if len(call.Args) > 0 {
				recv = call.Args[0].Value
			}
		}
		e = recv
	}
	return out
}

// iterEffectText renders the effects an Iterable/Iterator type states, for
// a diagnostic.
func iterEffectText(to *TypeInfo) string {
	out := "pure"
	if to.FnImpure {
		out = "impure"
	}
	switch {
	case to.FnPanicsAny:
		out += " and panics any"
	case len(to.FnPanics) > 0:
		out += " and panics " + strings.Join(to.FnPanics, " | ")
	default:
		out += " and panics none"
	}
	return out
}
