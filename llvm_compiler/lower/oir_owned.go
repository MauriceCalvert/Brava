package lower

import (
	"fmt"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// Owned parameters (finding #1277; docs/spec/design/rc_decisions.md D-RC-7's reserved bit,
// D-RC-12 refined). A function whose body takes a counted parameter by move
// (check.EffectTable.Owned: it returns it, stores it in a group, class or
// collection, hands it on) is compiled with that parameter OWNED: the
// caller gives up a reference it has no further use for, the body moves it
// on instead of duplicating it and drops it itself when it keeps no copy.
// A call with an owned operand that is a temporary (`Pair(make(1),
// make(2))`) then costs no count update at all: the constructor's dup and
// the caller's drop are one move.
//
// The symbol is split. The body, with its owned parameters, is emitted under
// `<symbol>$own`; the symbol itself is a one-block wrapper taking every
// parameter borrowed, as every function value, task entry, runtime callback
// and call the emitter did not write itself has always called it: it dups
// each owned parameter and calls the body (always inlined). Only emitCall
// reaches `$own` directly, with the operands the OIR consumes. A consumer
// of another unit knows the split from the unit's interface (`owns`), the
// same fact the producer split by; a missing `$own` is a link error, never
// a miscounted reference.
//
// The other forms of one function keep their own single symbol: a
// result-slot variant (`.sret`, called only by emitCall) and a nested
// function are emitted with the owned convention directly. A generic
// function's instance is split like a plain function (rule P over generic
// functions, instanceOwnedSplit): its mask is the checker's restricted to
// the parameters whose type in the instance is counted and not Releasable
// (oir.Builder.OwnedBit), which each call of the instance computes alike.

// ownedWrapper emits the borrowed entry of em's function: the symbol its
// callers by value reach, calling the body's owned entry.
func (l *lowerer) ownedWrapper(em *oirEmitted) {
	st := em.wrapSig.Clone()
	sig := st.String()
	ret := strings.Join(append(append([]string(nil), st.RetAttrs...), st.Ret), " ")
	type prm struct{ ty, name string }
	var ps []prm
	for _, p := range st.Params {
		if p.Name == "" || p.Type == "..." {
			panic("lower: owned wrapper: unsupported parameter in " + sig)
		}
		ps = append(ps, prm{strings.Join(append([]string{p.Type}, p.Attrs...), " "), p.Name})
	}
	st.AddAttr("alwaysinline")
	l.b.NewFunctionSig(st, em.wrapName)
	l.b.StartBlock("entry")
	owned := map[string]int{}
	for i, own := range em.ownMask {
		if own {
			owned[paramReg(em.fd.Params[i].Name.Name)] = i
		}
	}
	var args []string
	for _, p := range ps {
		args = append(args, p.ty+" "+p.name)
		if i, ok := owned[p.name]; ok {
			// the caller keeps its reference: the body's own is a dup
			if p.ty != "ptr" {
				panic(fmt.Sprintf("lower: owned wrapper: owned parameter %s of %s is not a pointer (%s)", p.name, em.fd.Name.Name, p.ty))
			}
			l.walkHeld("retain", value{reg: p.name, ty: "ptr"}, em.e.ti[em.fn.Params[i].V])
			delete(owned, p.name)
		}
	}
	if len(owned) > 0 {
		panic("lower: owned wrapper: an owned parameter of " + em.fd.Name.Name + " is not in its signature " + sig)
	}
	call := fmt.Sprintf("call %s %s(%s)", ret, em.name, strings.Join(args, ", "))
	if ret == "void" {
		l.b.Emit("%s", call)
		l.b.Emit("ret void")
	} else {
		r := l.b.FreshReg()
		l.b.Emit("%s = %s", r, call)
		l.b.Emit("ret %s %s", ret, r)
	}
	l.b.Fn, l.b.Block = nil, nil
}

// ownedAny reports a mask with an owned parameter.
func ownedAny(m []bool) bool {
	for _, b := range m {
		if b {
			return true
		}
	}
	return false
}

// ownedEntry is, for a call the emitter writes of fd by its plain symbol,
// the callee's mask of owned parameters (nil: none, the call is borrowed).
func (e *oirEmitter) ownedEntry(fd *parse.FunctionDecl) []bool {
	if fd == nil {
		return nil
	}
	return e.l.oirBuilder().OwnedMask(fd)
}

// declareOwnEntry declares, when the module defines or declares it nowhere
// yet, the owned entry sym of a function of another unit (or one this unit
// defines further on: its definition replaces the declaration).
func (l *lowerer) declareOwnEntry(sym, ret string, args []string) {
	if l.declaredExterns[sym] {
		return
	}
	for _, f := range l.b.Mod.Funcs {
		if f.Name == sym {
			return
		}
	}
	var tys []string
	for _, a := range args {
		f := strings.Fields(a)
		tys = append(tys, strings.Join(f[:len(f)-1], " "))
	}
	l.addExtern(ret + " " + sym + "(" + strings.Join(tys, ", ") + ")")
	l.declaredExterns[sym] = true
}

// instanceOwnedSplit is ownedSplit for a generic function's instance (rule
// P over generic functions): the mask of the parameters the instance's body
// fn takes by move, as the builder decided them from the instance's kinds
// (oir.Builder.OwnedBit; a parameter over a Releasable type argument stays
// borrowed), nil when it owns none or the function is another form (a sole,
// result-slot or in-place variant, a nested function: emitted under their
// one symbol, as for a plain function).
func (l *lowerer) instanceOwnedSplit(fd, enc *parse.FunctionDecl, nest *oirNest, fn *oir.Func, m []bool) []bool {
	if m == nil || enc != nil || nest != nil || l.curSret != "" || l.curReuse || l.curSole != nil || l.curBor || l.curVP != nil || (l.instSubst == nil && l.foreignInstCR == nil) {
		return nil
	}
	if len(fn.Params) < len(fd.Params) || len(m) != len(fd.Params) {
		return nil
	}
	eff := make([]bool, len(m))
	any := false
	for i := range fd.Params {
		eff[i] = m[i] && fn.Params[i].Own && !fn.Params[i].Loan && !fn.Params[i].TypeArg
		any = any || eff[i]
	}
	if !any {
		return nil
	}
	return eff
}

// oirClassFunc is oir.Builder.ClassFunc: the consumed generic class's
// function a call names by its first argument (classFuncByArg), as the
// emitter resolves it, so that the builder hands over the parameters the
// callee owns (rule P over Core generics, #2274).
//
// Only a call on an object of a class reaches it: a collection's
// operations (`append(xs, v)`) are the emitter's own (coreCallReceiver,
// oirSeqCall), never its generic function's instance.
func (l *lowerer) oirClassFunc(call *parse.CallExpr) *parse.FunctionDecl {
	if len(call.Args) == 0 || call.Args[0].Value == nil {
		return nil
	}
	if ti := l.cr.TypeOf[call.Args[0].Value]; ti == nil || ti.Kind != check.TkClass || l.builtinCollection(ti).Kind != check.TkClass {
		return nil
	}
	if fd, _, ok := l.classFuncByArg(call); ok {
		return fd
	}
	return nil
}
