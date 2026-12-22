package lower

// Inline values held by value, sub-step 7.5: parameters by value, through a
// readonly payload pointer (value-representation plan step 7; design spike
// 7.5).
//
// Callables BORROW their arguments (D-RC-12), so a caller whose variable is
// held by value (sub-steps 7.2, 7.3) can hand the callee the address of its
// frame block, instead of boxing a heap cell per call. What the plain symbol
// cannot allow: a block has the immortal count, so a callee that keeps what
// it borrows (stores it in a cell, returns it, captures it) would keep a
// pointer into a frame that dies. The plain function is therefore left as it
// is, and a function with a parameter of a group held by value has a second
// symbol beside it, `<name>.vp`, with the convention of this sub-step:
//
//   - a parameter in vpParams (a group or, at level 3, a data union held by value, not `mutable`, not
//     `from`, not owned) is a pointer to the layout bytes of the value (the
//     payload of a cell, or of a caller's block), borrowed and readonly: the
//     callee never counts it, never writes it, never keeps the pointer;
//   - every other parameter is as the plain function takes it; a parameter
//     the function takes by move (check.EffectTable.Owned) is owned, as in
//     the owned entry, the variant being emitted under its one symbol;
//   - a use of such a parameter that keeps or hands on the value (a copy
//     into a by-reference variable, a return, a call of a plain function, a
//     consume) takes a heap copy of the block first (boxBlockCopy: one
//     acquisition, the reference of a value that holds one retained). A
//     parameter whose every use is a field read, an equality, a copy into a
//     by-value variable or a call that borrows (inlineValues) stays a block,
//     each boxing use giving the copy away after the call (inlEscapes); any
//     other parameter is boxed once at the entry of the variant and then is
//     an owned parameter of the function (the builder's SoleMask, the sole
//     variant's precedent, takes it as one), released where the function is
//     done with it.
//
// Which parameters are payload pointers is decided from the declaration
// alone (vpParams), so a caller and the callee agree; which of them the
// callee keeps as a block is the callee's own affair (the argument is the
// same pointer either way). A call uses the variant when it is a plain call
// by name of a function of this unit, the callee's variant exists
// (vpEligible), and at least one argument is a by-value variable of a
// payload-pointer parameter (vpDef, vpNative): the argument is the block's
// address, no cell. Every other call path takes the plain symbol and the
// heap cell it always did (function values, closures, callbacks, tasks, the
// runtime, other units, generic instances, method calls, sole and in-place
// variants). A call the emitter meant for the variant and did not write as
// one is a lowerer defect, loud (vpExpect), never a dangling pointer.

import (
	"fmt"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// vpState is the variant being emitted: which parameters are payload
// pointers, and which of them the body takes by an owned copy made at the
// entry (found by the first emission, which asks for a second).
type vpState struct {
	vp     []bool
	forced []bool
}

// vpEligible reports whether fd has a by-value-parameter variant: a
// function of this unit whose symbol the caller knows, with a parameter in
// vpParams. The predicate depends on fd alone, so every use agrees on it.
func (l *lowerer) vpEligible(fd *parse.FunctionDecl) bool { return len(l.vpParams(fd)) > 0 }

// vpParams is, per parameter of fd, whether the variant takes it as a
// payload pointer; nil when fd has no variant. A `mutable` parameter is one
// only where fd keeps its writable parameters (sub-step 7.7,
// inline_value_vp_mut.go).
func (l *lowerer) vpParams(fd *parse.FunctionDecl) []bool {
	if l.testInlineValues <= 0 || fd == nil || l.cr == nil || l.oirAuto == nil {
		return nil
	}
	if m, ok := l.vpCache[fd]; ok {
		return m
	}
	info := l.vpInfoOf(fd)
	m := info.mask(l.vpMutOK[fd])
	if l.vpMutResolving {
		return m // (the decision under way changes it: not memoised)
	}
	if l.vpCache == nil {
		l.vpCache = map[*parse.FunctionDecl][]bool{}
	}
	l.vpCache[fd] = m
	return m
}

// vpInfoOf is vpParams0, once per declaration.
func (l *lowerer) vpInfoOf(fd *parse.FunctionDecl) *vpInfo {
	if info, ok := l.vpInfos[fd]; ok {
		return info
	}
	info := l.vpParams0(fd)
	if l.vpInfos == nil {
		l.vpInfos = map[*parse.FunctionDecl]*vpInfo{}
	}
	l.vpInfos[fd] = info
	return info
}

// vpInfo is what the declaration of a function alone says of its variant:
// the readonly parameters taken as payload pointers, and the `mutable` ones
// that may be (sub-step 7.7), which vpMutOK decides.
type vpInfo struct {
	ro, mut []bool
}

// mask is the parameters the variant takes as payload pointers: the readonly
// ones, and the writable ones when the function keeps them; nil for none.
func (v *vpInfo) mask(withMut bool) []bool {
	var m []bool
	for i := range v.ro {
		if v.ro[i] || withMut && v.mut[i] {
			if m == nil {
				m = make([]bool, len(v.ro))
			}
			m[i] = true
		}
	}
	return m
}

func (l *lowerer) vpParams0(fd *parse.FunctionDecl) *vpInfo {
	none := &vpInfo{}
	if fd.Body == nil || fd.IntrinsicName != "" || fd.IsExternal || fd.IsSeparate || functionYields(fd) ||
		fd.Name.Name == "main" || fd.Ctor != nil || len(fd.Params) == 0 {
		return none
	}
	if !l.oirAuto.unit[fd] || l.oirBuilder().Enclosing(fd) != nil || l.sretEligible(fd) || l.tupEligible(fd) {
		return none
	}
	sym := l.cr.Symbols[fd]
	if sym == nil || sym.Type == nil || len(sym.Type.Params) != len(fd.Params) {
		return none
	}
	for _, pt := range sym.Type.Params {
		if pt == nil || pt.Kind == check.TkTypeParam {
			return none
		}
	}
	if mentionsTypeParamFn(sym.Type) || len(genericParamNamesIn(l.cr, fd, l.instOrigParam)) > 0 {
		return none
	}
	ok := true
	parse.Walk(fd.Body, func(n parse.Node) {
		switch n.(type) {
		case *parse.NestedFuncStmt, *parse.SpawnStmt:
			ok = false
		}
	})
	if !ok {
		return none
	}
	owned := l.oirBuilder().OwnedMask(fd)
	info := &vpInfo{ro: make([]bool, len(fd.Params)), mut: make([]bool, len(fd.Params))}
	for i, p := range fd.Params {
		if p.From || (i < len(owned) && owned[i]) {
			continue
		}
		if p.Mutable {
			info.mut[i] = l.vpMutType(sym.Type.Params[i])
			continue
		}
		if _, held := l.heldVar(sym.Type.Params[i]); held {
			info.ro[i] = true
		}
	}
	return info
}

// vpName is the symbol of the by-value-parameter variant of the function
// symbol sym (beside its `.sret` result-slot variant, `<sym>.vp.sret`).
func vpName(sym string) string {
	if strings.HasPrefix(sym, "@\"") {
		return sym[:len(sym)-1] + SuffixVP + "\""
	}
	return sym + SuffixVP
}

// lowerVPVariant emits fd's by-value-parameter variant under name.vp, with
// its result-slot form (name.vp.sret) when sret is set.
func (l *lowerer) lowerVPVariant(fd *parse.FunctionDecl, pkg, name string, sret bool) {
	saved, savedSret := l.curVP, l.curSret
	l.curVP = &vpState{vp: l.vpParams(fd), forced: make([]bool, len(fd.Params))}
	name = vpName(name)
	if sret {
		l.curSret = "%__sret"
		name = sretName(name)
	}
	defer func() { l.curVP, l.curSret = saved, savedSret }()
	l.lowerFunctionNamed(fd, pkg, name)
}

// vpMask is the owned parameters the builder is told for the variant: the
// ones fd takes by move and the ones the body takes an owned copy of.
func (l *lowerer) vpMask(fd *parse.FunctionDecl) []bool {
	m := make([]bool, len(fd.Params))
	copy(m, l.oirBuilder().OwnedMask(fd))
	for i, f := range l.curVP.forced {
		if f {
			m[i] = true
		}
	}
	return m
}

// vpForce asks for the parameters named in a refusal "vp-fallback:i,j" to be
// owned copies, and reports whether that changed anything.
func (l *lowerer) vpForce(reason string) bool {
	const pre = "emit:vp-fallback:"
	if l.curVP == nil || !strings.HasPrefix(reason, pre) {
		return false
	}
	changed := false
	for _, s := range strings.Split(strings.TrimPrefix(reason, pre), ",") {
		i, err := strconv.Atoi(s)
		if err != nil || i < 0 || i >= len(l.curVP.forced) || !l.curVP.vp[i] {
			panic("lower: a by-value parameter fallback names parameter " + s + " (value-representation step 7.5)")
		}
		if !l.curVP.forced[i] {
			l.curVP.forced[i] = true
			changed = true
		}
	}
	return changed
}

// vpDef is the function a call instruction calls through its by-value
// parameter variant: a plain call, by name, of a function of this unit that
// has the variant (vpEligible), with plain arguments, which is not a
// sole-variant call; nil for any other instruction.
func (e *oirEmitter) vpDef(in *oir.Instr) *parse.FunctionDecl {
	l := e.l
	if in.Op != oir.IOp || in.Class != oir.CCall || in.Sole != 0 || l.instSubst != nil || l.foreignInstCR != nil || e.envArg != "" {
		return nil
	}
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || call.CtorTemplate {
		return nil
	}
	if _, ok := call.Func.(*parse.IdentExpr); !ok {
		return nil
	}
	if e.collBuiltin(call) || e.chanCall(call) != "" || e.queryStep(call) != "" {
		return nil
	}
	if _, io := check.IoCallee(call, l.cr); io {
		return nil
	}
	sym := l.calleeSymOf(call)
	if sym == nil || sym.Kind != check.SymFunction || sym.Type == nil || e.isContractFn(sym) || e.nestedFn(sym) != nil {
		return nil
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || !l.vpEligible(fd) {
		return nil
	}
	if _, has := l.funcByDecl[fd]; !has || len(call.Args) != len(fd.Params) || len(in.Pos) != len(fd.Params) {
		return nil
	}
	for _, a := range call.Args {
		if a.From || a.Name.Name != "" {
			return nil
		}
	}
	return fd
}

// vpNative reports whether the by-value variable v is read in place by in:
// every operand position v holds in a call through the variant is a payload
// pointer of the callee, the call borrows it, and the callee's parameter has
// the variable's layout.
func (e *oirEmitter) vpNative(in *oir.Instr, v int) bool {
	fd := e.vpDef(in)
	if fd == nil {
		return false
	}
	l := e.l
	vp := l.vpParams(fd)
	sym := l.cr.Symbols[fd]
	n := 0
	mode := oir.Val
	for i, p := range in.Pos {
		if p != v {
			continue
		}
		if !vp[i] || !l.sameHeld(e.ti[v], sym.Type.Params[i]) {
			return false
		}
		if fd.Params[i].Mutable {
			mode = oir.Loan // a writable position lends the block (sub-step 7.7)
		}
		n++
	}
	if n == 0 {
		return false
	}
	for _, a := range in.Args {
		if a.V == v && a.M != mode {
			return false
		}
	}
	return true
}

// vpMutHeld reports whether every operand of the call in at a writable
// position of fd's variant is held (a candidate of the pass, a by-value
// variable of the emitter): the call lends their blocks, and an operand kept
// by reference has none (sub-step 7.7).
func (e *oirEmitter) vpMutHeld(in *oir.Instr, fd *parse.FunctionDecl, held func(v int) bool) bool {
	l := e.l
	sym := l.cr.Symbols[fd]
	for i, w := range in.Pos {
		if !l.vpMutParam(fd, i) {
			continue
		}
		if w < 0 || !held(w) || !l.sameHeld(e.ti[w], sym.Type.Params[i]) {
			return false
		}
	}
	return true
}

// vpUse reports whether the call in, of fd, is written through the variant:
// some by-value variable is passed in a payload-pointer position.
func (e *oirEmitter) vpUse(in *oir.Instr, fd *parse.FunctionDecl) bool {
	if e.vpDef(in) != fd {
		return false
	}
	if !e.vpMutHeld(in, fd, func(v int) bool { fg := e.fgroup[v]; return fg != nil && fg.inl != nil }) {
		return false
	}
	for _, a := range in.Args {
		if fg := e.fgroup[a.V]; fg != nil && fg.inl != nil && e.vpNative(in, a.V) {
			return true
		}
	}
	return false
}

// vpParamVar is the by-value variable of the parameter at index pi of the
// variant being emitted, when it is a payload pointer there.
func (e *oirEmitter) vpParamIndex(v int) (int, bool) {
	if e.l.curVP == nil {
		return 0, false
	}
	pi, ok := e.params[v]
	if !ok || pi >= len(e.l.curVP.vp) || !e.l.curVP.vp[pi] {
		return 0, false
	}
	return pi, true
}

// vpEntryBox boxes the forced parameter p (an owned parameter of the
// variant) at the entry: a cell with a copy of the caller's bytes, its
// reference retained, stored where the owned parameter lives.
func (e *oirEmitter) vpEntryBox(v, pi int) {
	l := e.l
	info, ok := l.heldVar(e.ti[v])
	if !ok {
		panic(fmt.Sprintf("lower: parameter %d of %s is not held by value (value-representation step 7.5)", pi, e.fd.Name.Name))
	}
	if l.p6() {
		// the acquisition may raise: at the entry the function holds the
		// references the caller gave it (its owned parameters, all in their
		// slots by now) and the copies made so far, which a landing gives
		// back (the slot of a copy not made yet is null, a release of null
		// does nothing) before the frame's exit, as W3 wants it
		e.p6Mark(p6Site{term: &oir.Term{Tag: oir.TPanic}})
		e.p6Own(func() {
			for _, q := range e.f.Params {
				if q.Own && !q.Loan && !e.linear[q.V] && e.used[q.V] && e.params[q.V] < len(e.fd.Params) {
					e.drop(e.load(q.V), e.ti[q.V])
				}
			}
		})
	}
	cell := e.vpBoxParam(v, info, paramReg(e.fd.Params[pi].Name.Name))
	if l.p6() {
		e.p6OwnEnd()
	}
	e.emit("store ptr %s, ptr %s", cell, e.slot[v])
	e.owns[e.slot[v]] = true
}

// vpUseNative reports whether some operand of in is a by-value variable the
// callee's variant reads in place.
func (e *oirEmitter) vpUseNative(in *oir.Instr) bool {
	fd := e.vpDef(in)
	if fd == nil || !e.vpMutHeld(in, fd, func(v int) bool { fg := e.fgroup[v]; return fg != nil && fg.inl != nil }) {
		return false // (a writable position kept by reference: the plain call, 7.7)
	}
	for _, a := range in.Args {
		if fg := e.fgroup[a.V]; fg != nil && fg.inl != nil && e.vpNative(in, a.V) {
			return true
		}
	}
	return false
}

// variantOwnedMask is the owned parameters the builder is told for the variant
// being emitted: a sole variant's (finding #2285) or a by-value-parameter
// variant's (vpMask); nil for any other function.
func (l *lowerer) variantOwnedMask(fd *parse.FunctionDecl) []bool {
	if l.curVP != nil {
		return l.vpMask(fd)
	}
	return l.curSole
}

// vpDeferBox reports whether the parameter p, at index pi of the variant being
// emitted, is a payload-pointer parameter the body keeps or hands on
// (sub-step 7.5): an owned copy of the caller's bytes, made once every other
// parameter is in its slot (vpEntryBoxes), so that a raise of the copy's
// acquisition finds every reference the caller gave where its landing gives it
// back. The parameter's own store is then not emitted.
func (e *oirEmitter) vpDeferBox(p oir.Param, v, pi int) bool {
	if e.l.curVP == nil || !p.Own || !e.l.curVP.forced[pi] {
		return false
	}
	e.vpPending = append(e.vpPending, [2]int{v, pi})
	return true
}

// vpEntryBoxes makes the owned copies vpDeferBox asked for.
func (e *oirEmitter) vpEntryBoxes() {
	for _, vb := range e.vpPending {
		e.vpEntryBox(vb[0], vb[1])
	}
}

// vpCallee is the symbol the call in, of fd, is written under: the callee's
// by-value-parameter variant when some by-value argument is read in place by
// it (sub-step 7.5), which takes the block's address as the borrowed value and
// the owned parameters as the owned entry does, under its one symbol; the
// plain symbol otherwise. The second result says which.
func (e *oirEmitter) vpCallee(in *oir.Instr, fd *parse.FunctionDecl, mangled string, soleM []bool, soleSkip int, instCall bool) (string, bool) {
	if soleM != nil || soleSkip >= 0 || instCall || !e.vpUse(in, fd) || mangled != e.l.funcByDecl[fd].mangled {
		return mangled, false
	}
	e.vpExpect = nil
	return vpName(mangled), true
}

// vpDeclare declares the variant's owned entry for a call written through it.
func (e *oirEmitter) vpDeclare(ownM []bool, mangled, rt string, args []string) {
	if ownM != nil {
		e.ownCalls[mangled] = ownM
	}
	e.l.declareOwnEntry(mangled, rt, args)
}
