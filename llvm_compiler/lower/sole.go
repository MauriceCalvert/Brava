package lower

import (
	"strconv"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// A rebinding through any function is in place (R-00-MUTABLE-18 rule 2,
// R-00-MUTABLE-20 rule 10; operator ruling 2026-12-18, finding #2285).
//
// `x = f(…, x, …)`: the builder (oir/sole.go) makes the call take x's
// reference by move, on its panic edge too (Instr.Takes), and names the
// parameter it fills (Instr.Sole). The call goes to f's SOLE VARIANT
// `<symbol>$sole<k…>`, f's body emitted once more with that parameter
// owned (and every parameter the checker already owns, finding #1277):
// inside it the parameter is a holder of its value like a local, so when
// the caller's binding held the value's only reference the count is 1 and
// the body's updates of it (an append, an element store, a template
// constructor from it, a nested rebinding through another function) take
// their in-place paths (D-RC-4: in place on a sole holder, else a copy).
// The body drops the parameter after its last use, or moves it on (its
// return); if it panics, its landing drops what it still holds, exactly
// as the owned entry of #1277 does.
//
// One variant per (function instance, owned-parameter set). It is emitted
// on demand, after the function that calls it (as a generic instance is),
// with internal linkage in the calling module: the defining unit and its
// interface are unchanged, and every ordinary caller keeps the borrowing
// symbol at no cost. A generic function's instance gets its variant from
// the instance (Som's `Vector(T)`), a function of another unit from its
// body read in this module (the foreign-instance path).
//
// Soundness:
//   - Ownership: the transfer is the OIR's (a Consume operand the Insert
//     pass places), so the caller's other uses of x are copies made before
//     the call: a handler that reads x after a panic, a loan parameter's
//     value given back on a panic exit. W3 checks the emitted call against
//     the variant's mask (ownCalls), as for the owned entry.
//   - Sharing: a value with another holder (a plain binding, a for-loop's
//     iterator, a capture, a second argument naming x: then nothing is
//     marked) has a count above 1 inside the callee; its first update
//     copies, and the other holders keep the old value.
//   - Panics: the callee owns the reference from the call on and releases
//     it on its panic path; the caller's panic edge has given it away. A
//     `mutable` x is dead in a handler of the same function
//     (E_MUTABLE_READ_AFTER_PANIC, check/rule_mutable_loans.go); a plain
//     one that a handler reads is copied before the call (no transfer).

// soleSuffix is the symbol suffix of the sole variant with owned mask m.
func soleSuffix(m []bool) string {
	var b strings.Builder
	b.WriteString(SuffixSole)
	for i, o := range m {
		if o {
			b.WriteString(".")
			b.WriteString(strconv.Itoa(i))
		}
	}
	return b.String()
}

// soleDeclOK reports whether fd's body can be emitted with its parameter
// p owned: a top-level function with a body this module can read, no
// constructor (a constructor's parameters are stored: owned already, or a
// template's `from`, rebind.go), no yield, no nested function, and a
// plain counted parameter p.
func (l *lowerer) soleDeclOK(fd *parse.FunctionDecl, p int) bool {
	if l.runtime || l.cr == nil || l.cr.RuntimeUnit || fd == nil || fd.Body == nil || fd.Interface ||
		fd.IntrinsicName != "" || fd.IsExternal || fd.IsSeparate || fd.Yields || functionYields(fd) ||
		fd.Ctor != nil || fd.InvariantOf != "" || fd.ExportSym != "" || p < 0 || p >= len(fd.Params) {
		return false
	}
	prm := fd.Params[p]
	if prm.Mutable || prm.TypeParam != nil || prm.From || prm.Default != nil {
		return false
	}
	if l.oirBuilder().Enclosing(fd) != nil || hasNestedFunc(fd) || l.tupEligible(fd) || l.sretEligible(fd) {
		return false
	}
	sym := l.symOf(fd)
	if sym == nil || sym.Type == nil || p >= len(sym.Type.Params) || len(sym.Type.Params) != len(fd.Params) {
		return false
	}
	// a function of a program package, or a generic one: a Core
	// function's call may be served by the lowering itself (a collection
	// operation of RuntimeCollections, Query, Parse), never by its symbol;
	// Core's collection updates are in place by D-RC-4 already
	cr := l.cr
	if cr.Symbols[fd] == nil {
		cr = l.externCRFor(fd)
	}
	if cr == nil || (!cr.MutableLoanRulesChecked && !l.genericDecl(fd)) {
		// (a Core generic's call is its instance's, which emitCall
		// writes: PriorityQueue's `enqueue`, finding #2274)
		return false
	}
	switch pt := sym.Type.Params[p]; {
	case pt == nil:
		return false
	case pt.Kind == check.TkClass, pt.Kind == check.TkSequence, pt.Kind == check.TkSet, pt.Kind == check.TkCollection:
		return true
	}
	return false
}

// soleOK is the builder's question (oir.Builder.SoleOK): may the call of
// fd take its parameter p by move as a rebinding.
func (l *lowerer) soleOK(fd *parse.FunctionDecl, p int, call *parse.CallExpr) bool {
	return l.soleWhyNot(fd, p, call) == ""
}

// soleWhyNot is why soleOK is false (a word for a debugging print), ""
// when it holds.
func (l *lowerer) soleWhyNot(fd *parse.FunctionDecl, p int, call *parse.CallExpr) string {
	if !l.soleDeclOK(fd, p) {
		return "decl"
	}
	if m := l.oirBuilder().OwnedMask(fd); p < len(m) && m[p] {
		return "owned" // the call moves it into the owned entry
	}
	// the call is the plain call of fd that emitCall writes: fd is the
	// checker's callee, the call no universe operation the lowering serves
	// (a Core `append` the scope's `append(vector: Vector(T), …)` shadows
	// by name), and the operand of the type of the parameter
	if sym := l.calleeSymOf(call); sym == nil || sym.Decl != parse.Node(fd) {
		return "callee"
	}
	if (&oirEmitter{l: l}).collBuiltin(call) {
		return "builtin"
	}
	off := len(fd.Params) - len(call.Args)
	var arg parse.Expr
	switch {
	case p-off >= 0 && p-off < len(call.Args):
		arg = call.Args[p-off].Value
	case p == 0 && off == 1:
		m, ok := call.Func.(*parse.MemberExpr)
		if !ok {
			return "form"
		}
		arg = m.Object // the receiver `x.f(…)`
	default:
		return "form"
	}
	at, pt := l.cr.TypeOf[arg], l.symOf(fd).Type.Params[p]
	if at == nil || at.Kind != pt.Kind {
		return "kind"
	}
	if l.cr.Symbols[fd] != nil || l.externCRFor(fd) != nil {
		return ""
	}
	return "unit"
}

// soleCall is, for the call in of fd (its symbol mangled, an instance's
// when instCall, its owned entry's mask ownM), the mask and the symbol of
// the sole variant it calls, which it queues; nil and "" when in names no
// sole parameter or the variant cannot be had (the caller then calls the
// borrowing symbol and drops the operand after it: soleFallback).
func (e *oirEmitter) soleCall(in *oir.Instr, fd *parse.FunctionDecl, mangled string, instCall bool, ownM []bool) ([]bool, string) {
	l := e.l
	if in.Sole <= 0 || fd == nil || e.envArg != "" || e.sretBlock != "" || e.borrowedContractCall {
		return nil, ""
	}
	p := in.Sole - 1
	if p >= len(fd.Params) || !l.soleDeclOK(fd, p) || (ownM != nil && (len(ownM) != len(fd.Params) || ownM[p])) {
		return nil, ""
	}
	if !strings.HasPrefix(mangled, "@brava_") && !strings.HasPrefix(mangled, `@"brava_`) || strings.HasPrefix(mangled, "@brava_rt_") {
		return nil, ""
	}
	mask := make([]bool, len(fd.Params))
	copy(mask, ownM)
	mask[p] = true
	name := p6SymSuffix(mangled, soleSuffix(mask))
	if l.soleQueued == nil {
		l.soleQueued = map[string]bool{}
	}
	if l.soleQueued[name] {
		return mask, name
	}
	var inst genericInstance
	base, isInst := l.instanceOf(mangled)
	switch {
	case isInst:
		// a generic's instance (a foreign one's call may name it directly)
		if base.fd != fd {
			return nil, ""
		}
		inst = base
	case instCall || l.genericDecl(fd):
		return nil, "" // an instance this module does not know
	case l.cr.Symbols[fd] != nil && l.foreignInstCR == nil:
		inst = genericInstance{fd: fd, pkg: l.pkg}
	case l.cr.Symbols[fd] != nil:
		// a sibling of the foreign instance being emitted (l.cr is its
		// unit's)
		inst = genericInstance{fd: fd, pkg: l.pkg, cr: l.cr}
	default:
		cr := l.externCRFor(fd)
		if cr == nil {
			return nil, ""
		}
		inst = genericInstance{fd: fd, pkg: l.pkg, cr: cr}
	}
	inst.mangled, inst.sole = name, mask
	l.soleQueued[name] = true
	l.genericQueue = append(l.genericQueue, inst)
	return mask, name
}

// instanceOf is the queued or emitted generic instance named mangled.
func (l *lowerer) instanceOf(mangled string) (genericInstance, bool) {
	if inst, ok := l.instByName[mangled]; ok {
		return inst, true
	}
	for _, inst := range l.genericQueue {
		if inst.mangled == mangled && inst.sole == nil {
			return inst, true
		}
	}
	return genericInstance{}, false
}

// soleFallback is the call of in when it names a sole parameter but goes
// to the borrowing symbol: the call has the operand's reference by the
// OIR, so it is dropped right after the call, on the normal and the panic
// path alike (a panic is a return, D-RC-14). It returns the drop to run
// once the call is emitted, nil when there is none.
func (e *oirEmitter) soleFallback(in *oir.Instr, pos []int) func() {
	if in.Sole <= 0 || in.Sole > len(pos) {
		return nil
	}
	v := pos[in.Sole-1]
	consumed := false
	for _, a := range in.Args {
		if a.V == v && a.M == oir.Consume {
			consumed = true
		}
	}
	if !consumed {
		return nil
	}
	x := e.load(v)
	ti := e.ti[v]
	return func() { e.drop(x, ti) }
}

// lowerSoleVariant emits inst, a sole variant: inst.fd's body (an
// instance's under its type arguments) with the parameters of inst.sole
// owned, internal to this module.
func (l *lowerer) lowerSoleVariant(inst genericInstance) {
	if l.instByName == nil {
		l.instByName = map[string]genericInstance{}
	}
	saved := l.curSole
	l.curSole = inst.sole
	savedNest, hadNest := "", false
	if l.oirNestName != nil {
		savedNest, hadNest = l.oirNestName[inst.fd]
	}
	defer func() {
		l.curSole = saved
		if hadNest {
			l.oirNestName[inst.fd] = savedNest
		}
	}()
	plain := inst
	plain.sole = nil
	if inst.subst == nil && inst.cr == nil {
		savedPkg := l.pkg
		l.pkg = inst.pkg
		l.lowerFunctionNamed(inst.fd, inst.pkg, inst.mangled)
		l.pkg = savedPkg
	} else {
		l.lowerGenericInstanceBody(plain, inst.mangled)
	}
	for _, f := range l.b.Mod.Funcs {
		if f.Name == inst.mangled && !f.Sig.Internal() {
			f.Sig.SetInternal(true)
		}
	}
}

// genericDecl reports whether fd is generic by its declaration: its
// instances, never its erased body, are called.
func (l *lowerer) genericDecl(fd *parse.FunctionDecl) bool {
	sym := l.symOf(fd)
	if sym == nil || sym.Type == nil || mentionsTypeParamFn(sym.Type) {
		return true
	}
	cr := l.cr
	if l.cr.Symbols[fd] == nil {
		if cr = l.externCRFor(fd); cr == nil {
			return true
		}
	}
	return len(genericParamNamesIn(cr, fd, l.instOrigParam)) > 0
}
