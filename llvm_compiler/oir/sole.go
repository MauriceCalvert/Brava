package oir

import (
	"strings"

	"bravac/parse"
)

// A rebinding through any function is in place (R-00-MUTABLE-18 rule 2,
// operator ruling 2026-12-18; finding #2285).
//
// In `x = f(…, x, …)`, where one argument of the call is the variable x
// itself and the call's result rebinds x, the old value of x has no use
// after the call: the binding drops it as the next thing it does. The
// builder then makes the call take that operand by move (Consume, with
// Takes: on the panic edge too, the callee has it, as an owned parameter
// is its callee's from the call) and records the parameter it fills
// (Instr.Sole). The emitter calls the callee's sole variant, emitted from
// the same body with that parameter owned (lower/sole.go): inside it the
// parameter is its value's holder, so when the caller's binding was the
// value's only holder, every update the body makes of it (an append, an
// element store, a template constructor from it, a nested rebinding
// through another function) finds the count 1 and is in place.
//
// Ownership stays the Insert pass's: a consumed operand still needed
// after the call (read on the panic edge by a handler, a loan
// parameter's value given back on a panic exit) is copied before the
// call, so the transfer is only ever of a reference nobody else needs.
// Whether the callee may take the operand is the lowerer's question
// (Builder.SoleOK): it knows the callee's representation and whether it
// can emit the variant.

// rebindCtx is the call whose result the statement being built binds to
// the variable v.
type rebindCtx struct {
	call *parse.CallExpr
	v    int
}

// rebindTarget is the call `x = f(…)` binds to x, and x's variable.
func (b *fbuild) rebindTarget(st *parse.NameBindStmt) (rebindCtx, bool) {
	id, ok := st.LHS.(*parse.IdentExpr)
	if !ok {
		return rebindCtx{}, false
	}
	call, ok := st.RHS.(*parse.CallExpr)
	if !ok {
		return rebindCtx{}, false
	}
	v, ok := b.vars[id.Name.Name]
	if !ok || !b.f.Vars[v].Kind.Ref || b.bl.U.Linear(b.f.Vars[v].Kind) {
		return rebindCtx{}, false
	}
	return rebindCtx{call: call, v: v}, true
}

// soleOperand marks, in the call being built (args, the operand of each
// parameter at paramArg), the operand that is the rebound variable as
// taken by move, when the call names it in exactly one argument and the
// lowerer can give the callee that parameter owned. It returns the
// parameter's index plus one (Instr.Sole), 0 when nothing is marked.
// Every other Consume operand of the call must be an owned parameter's
// (ownedArg), as Takes requires.
func (b *fbuild) soleOperand(call *parse.CallExpr, fd *parse.FunctionDecl, args []Arg, paramArg map[int]int, ownedArg map[int]bool) int {
	if b.rebind.call != call || fd == nil || b.bl.SoleOK == nil {
		return 0
	}
	x := b.rebind.v
	param, at, n := -1, -1, 0
	for i, a := range args {
		if a.V != x {
			continue
		}
		n++
		if a.M != Val {
			return 0 // lent or already consumed: not a plain borrow
		}
		for p, k := range paramArg {
			if k == i {
				param, at = p, i
			}
		}
	}
	if n != 1 || param < 0 {
		return 0 // named twice (shared, R-00-MUTABLE-18) or only read by a capture
	}
	for i, a := range args {
		if a.M == Consume && !ownedArg[i] {
			return 0
		}
	}
	if !b.bl.SoleOK(fd, param, call) {
		return 0
	}
	args[at].M = Consume
	return param + 1
}

// HoistOwnedScalarReads moves, in f, every scalar field read of an owned
// parameter that f never rebinds to the start of its entry block: the
// read of a field of an immutable value gives the same value wherever it
// runs, raises nothing and holds no reference, so the parameter's last
// use, and the drop the Insert pass puts after it, comes as early as its
// counted parts allow. In a sole variant (sole.go) this is what makes a
// body that takes a collection out of the parameter and updates it, then
// builds the result from it and a scalar field of the parameter (Som's
// `at_put`: `items = vector.storage; items[p] = v; return Vector(items,
// vector.first_index)`) update the collection in place: the parameter
// dies, and gives the collection back, before the update. It runs before
// Insert; a read whose result is defined twice, or that raises, stays.
func HoistOwnedScalarReads(f *Func) {
	if len(f.Blocks) == 0 {
		return
	}
	owned := map[int]bool{}
	for _, p := range f.Params {
		if p.Own && !p.Loan && !p.TypeArg && p.Kind.Ref {
			owned[p.V] = true
		}
	}
	defs := map[int]int{}
	for _, b := range f.Blocks {
		for _, in := range b.Instrs {
			for _, t := range in.T {
				defs[t]++
			}
		}
	}
	for v := range owned {
		if defs[v] > 0 {
			delete(owned, v) // rebound: a read may see another value
		}
	}
	if len(owned) == 0 {
		return
	}
	var hoisted []*Instr
	for _, b := range f.Blocks {
		kept := b.Instrs[:0]
		for _, in := range b.Instrs {
			if in.Op == IOp && in.Class == CGet && strings.HasPrefix(in.What, "field:") && !in.Raise &&
				len(in.Args) == 1 && in.Args[0].M == Val && owned[in.Args[0].V] &&
				len(in.T) == 1 && defs[in.T[0]] == 1 && !f.Vars[in.T[0]].Kind.Ref {
				hoisted = append(hoisted, in)
				continue
			}
			kept = append(kept, in)
		}
		b.Instrs = kept
	}
	if len(hoisted) == 0 {
		return
	}
	entry := f.Blocks[0]
	entry.Instrs = append(hoisted, entry.Instrs...)
}
