package lower

// Inline values held by value, sub-step 7.2 (value-representation plan step
// 7; design spike 7.2): the locals and temporaries of a group type that
// holds no reference (inlineHeld, k = 0) live in a block of the frame, the
// generalisation of the frame groups of oir_frame_group.go. The OIR is
// unchanged: such a variable stays one Ref-kind variable whose slot holds
// the block's address (`ll == "ptr"`), so every reader of the slot sees what
// it saw for a frame group; the block is the Store's uniform header with the
// immortal count followed by the group (frameGroupBlocks), and the slot
// owns no reference.
//
// Sub-step 7.3 adds the groups that hold ONE reference (k = 1, no union:
// RefWhen is nil). The block's reference word owns the reference, exactly as
// the field of a cell does, and no counted stack slot mirrors it: the drop of
// the variable releases it and clears the word (dropRefClear; the word is
// null from the entry, so a landing before any definition releases none), a
// copy retains it (copyBlock), a move memcpys the block and clears the
// source's word, a construction stores the owned argument in it, a copy with
// changes retains each kept reference and releases the template's, the box
// of a borrowed operand takes a retain of its own (boxBlockCopy, dropped
// after the operation, given back first if it raises), the box of a returned
// result takes the reference over. W3 sees these as the loads, retains,
// releases and stores into the heap they are, so its slot rules, which
// ownership by a stack slot would have had to be taught, are untouched; the
// OIR, Insert and Validate are not changed. Rule T for the reference part
// is inlineTake.
//
// A variable is by value when it is defined by construction (a CNew or a
// copy with changes, written straight into the block) or by a move, a copy
// or the `own` of another by-value variable (a memcpy of the block), in every
// definition (a variable with a definition from a by-reference source stays
// by reference: unboxing would be a copy where sharing was free), and every
// use is one of:
//
//	native: a field read, the equality of two groups, the template of a copy
//	  with changes, a drop (skipped), a move or copy into another by-value
//	  variable;
//	boxed: a borrowed operand of a call of a function the unit declares or
//	  of a format (inlBoxable), and the single result of a return, take a
//	  heap copy of the block through boxBlock (the allocation raises on the
//	  operation's panic edge): the escape of oir_frame.go, frameEscapes. The
//	  copy is dropped after the operation, and given back first if the
//	  operation raises (p6Own).
//
// A use that is neither keeps the variable by reference. A move or copy into
// a by-reference variable has no panic edge for the allocation of a copy; a
// consumed operand of an operation would hand the copy to a consumer whose
// panic edge assumes the operand is still the variable's; a `mutable` loan,
// a capture by a nested function and a function value's call cannot be
// given a copy. A variable that would box more than once, or box inside a
// loop its definitions are not in, would allocate more than the by-reference
// form did. A borrowed argument of a call is boxed like any other (the
// callee may keep what it borrows, and the block's immortal count would make
// that keeping a dangling pointer); it waits for the callee-side parameter
// convention of sub-step 7.5 to be passed as the block itself.

import (
	"strconv"
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// inlineValues picks the by-value group variables of the function (e.fgroup
// entries with inl set). Off (testInlineValues 0) it does nothing.
func (e *oirEmitter) inlineValues() {
	if e.l.testInlineValues <= 0 || e.fd.Yields || e.coro || e.nest != nil {
		e.vpFallback(nil)
		return
	}
	p := &inlPass{e: e, cand: map[int]*inlineInfo{}, isVP: map[int]bool{}, isMP: map[int]bool{}, opt: map[int]bool{}}
	p.candidates()
	if len(p.cand) == 0 {
		e.vpFallback(p.cand)
		return
	}
	p.collectSites()
	for {
		p.changed = false
		p.round()
		if !p.changed {
			break
		}
	}
	e.vpFallback(p.cand)
	p.install()
}

// inlSite is one instruction or terminator of the function.
type inlSite struct {
	bi int
	in *oir.Instr
	t  *oir.Term
}

// inlPass is the choice of by-value variables (inlineValues): the candidates,
// narrowed round by round until no use rules one out.
type inlPass struct {
	e       *oirEmitter
	cand    map[int]*inlineInfo
	opt     map[int]bool // the `@T` variables held by value (inline_value_opt.go)
	isVP    map[int]bool // the payload-pointer parameters of a by-value-parameter variant (sub-step 7.5)
	isMP    map[int]bool // the writable ones, the `mutable` parameters: the caller's block, in and out (sub-step 7.7)
	sites   []inlSite
	changed bool
	boxes   map[int]int   // the boxing uses of each variable
	boxAt   map[int][]int // their blocks
	defAt   map[int][]int // the blocks of its definitions
	callDef map[int]bool  // the variables a call defines (sub-step 7.4)
}

// drop takes v out of the candidates.
func (p *inlPass) drop(v int) {
	if _, ok := p.cand[v]; ok {
		delete(p.cand, v)
		p.changed = true
	}
}

// candidates fills cand and isVP with the group and union variables that may
// be held by value.
func (p *inlPass) candidates() {
	e := p.e
	captured := map[string]bool{}
	oir.Walk(e.fd, func(n parse.Node) bool {
		if ns, ok := n.(*parse.NestedFuncStmt); ok {
			for _, name := range e.l.oirBuilder().Captures(ns.Decl) {
				captured[name] = true
			}
			return false
		}
		return true
	})
	for v, vr := range e.f.Vars {
		ti := e.ti[v]
		if ti == nil || (ti.Kind != check.TkGroup && !unionLike(ti) && optionalElem(ti) == nil) || !e.used[v] || e.ll[v] != "ptr" || e.frame[v] != nil || e.linear[v] ||
			e.fieldLit[v] != nil || e.token[v] || e.iter[v] != nil || captured[vr.Name] {
			continue
		}
		if pi, isParam := e.params[v]; isParam {
			// a parameter is a block only where it is a payload pointer
			// (the variant of sub-step 7.5) and the function does not own it;
			// a `mutable` one is the caller's block, written in place (7.7)
			if _, vp := e.vpParamIndex(v); !vp || e.f.Params[pi].Own {
				continue
			}
			if e.f.Params[pi].Loan {
				p.isMP[v] = true
			} else {
				p.isVP[v] = true
			}
		}
		if info, opt, ok := p.candInfo(ti); ok {
			p.cand[v] = info
			p.opt[v] = opt
		}
	}
}

// collectSites lists every instruction and terminator, reachable or not (a
// landing may hold a use).
func (p *inlPass) collectSites() {
	for bi, b := range p.e.f.Blocks {
		for _, in := range b.Instrs {
			p.sites = append(p.sites, inlSite{bi: bi, in: in})
		}
		p.sites = append(p.sites, inlSite{bi: bi, t: &p.e.f.Blocks[bi].Term})
	}
}

func (p *inlPass) sameType(a, b int) bool {
	return p.e.l.sameInlineType(unopt(p.e.ti[a]), unopt(p.e.ti[b]))
}

// ctorDef reports whether in constructs a by-value variable in place: a group
// literal or copy with changes, a variant of a union (`V(f = x)`,
// constructVariant) or a bare nullary one (nullaryVariant), written into the
// block.
func (p *inlPass) ctorDef(in *oir.Instr) bool {
	e := p.e
	if in.Op == oir.IOp && len(in.T) == 1 && unionLike(e.ti[in.T[0]]) {
		switch {
		case in.Class == oir.CNew && in.What == "construct":
			call, ok := in.Src.(*parse.CallExpr)
			return ok && !call.CtorTemplate
		case in.Class == oir.CPrim && strings.HasPrefix(in.What, "constant:"):
			return true
		case in.Class == oir.CNew && in.What == "inject":
			return true // a member of a union `A | B`, written into the block (sub-step 7.6)
		case in.Class == oir.CCall:
			call, ok := in.Src.(*parse.CallExpr)
			return ok && resultInst(e.ti[in.T[0]]) && check.ResultCtorTag(e.l.cr, call) >= 0
		}
		return false
	}
	if in.Op != oir.IOp || len(in.T) != 1 || !(in.Class == oir.CNew || in.Class == oir.CUpdate && in.What == "copy-with-changes") {
		return false
	}
	call, ok := in.Src.(*parse.CallExpr)
	return ok && !call.CtorTemplate
}

// round classifies every use of every candidate once, then settles the
// boxing uses against the definitions.
func (p *inlPass) round() {
	p.boxes, p.boxAt, p.defAt, p.callDef = map[int]int{}, map[int][]int{}, map[int][]int{}, map[int]bool{}
	for _, s := range p.sites {
		if s.t != nil {
			p.term(s)
			continue
		}
		p.defs(s)
		seen := map[int]bool{}
		for i, a := range s.in.Args {
			if _, ok := p.cand[a.V]; ok {
				p.use(s, i, a, seen)
			}
		}
	}
	p.settle()
}

// term is a terminator's use: a returned variable is boxed (or copied into
// the caller's block by a result-slot variant), a panicked one stays by
// reference.
func (p *inlPass) term(s inlSite) {
	e, l := p.e, p.e.l
	switch s.t.Tag {
	case oir.TRet:
		for _, x := range s.t.Xs {
			if _, ok := p.cand[x]; !ok {
				continue
			}
			if len(s.t.Xs) != 1 || s.t.InTry || e.retMade[x] || p.isVP[x] || p.isMP[x] {
				p.drop(x) // (a payload-pointer parameter is the caller's: a result is a copy of it)
				continue
			}
			if l.curSret != "" {
				// the result-slot variant of a function whose result is
				// held by value (sub-step 7.4) copies the block into the
				// caller's: native, no box; any other variant keeps the
				// variable by reference
				if rt := returnType(l.cr, e.fd); !l.vretByValue(rt) || !l.sameHeld(e.ti[x], rt) {
					p.drop(x)
				}
				continue
			}
			p.boxes[x]++
			p.boxAt[x] = append(p.boxAt[x], s.bi)
		}
	case oir.TPanic:
		p.drop(s.t.X)
	}
}

// defs is the definitions an instruction makes of candidates: a construction,
// a call whose callee writes its result into the block, or a move or copy
// from another by-value variable; any other definition keeps the variable by
// reference.
func (p *inlPass) defs(s inlSite) {
	e, l, in := p.e, p.e.l, s.in
	for _, t := range in.T {
		if _, ok := p.cand[t]; !ok {
			continue
		}
		if p.isVP[t] {
			p.drop(t) // a parameter is defined once, by the caller: its block is not written
			continue
		}
		switch {
		case p.opt[t]:
			if !p.optDef(in) && !p.optCallDef(in, t) && !(isMoveLike(in) && in.Args[0].V != t && p.moveOK(t, in.Args[0].V)) {
				p.drop(t)
				continue
			}
		case p.ctorDef(in):
		case e.vretDef(in) != nil && l.sameInlineType(e.ti[t], returnType(l.cr, e.vretDef(in))):
			// a call whose callee writes its result into the block
			p.callDef[t] = true
		case isMoveLike(in) && in.Args[0].V != t && p.moveOK(t, in.Args[0].V):
		default:
			p.drop(t)
			continue
		}
		p.defAt[t] = append(p.defAt[t], s.bi)
	}
}

// use classifies operand i (a, a candidate) of the instruction: a native use
// reads the block in place, a boxing use takes a heap copy at a raising
// consumer, any other drops the candidate.
func (p *inlPass) use(s inlSite, i int, a oir.Arg, seen map[int]bool) {
	e, in := p.e, s.in
	if isMoveLike(in) {
		if d := in.T[0]; d != a.V && p.moveOK(d, a.V) {
			if p.isVP[a.V] && in.Op != oir.ICopy {
				p.drop(a.V) // a move out of the caller's block would take its reference
			}
			return // by value into by value: a memcpy
		}
		p.drop(a.V) // into a by-reference variable: a move has no panic edge for a heap copy
		return
	}
	if p.isMP[a.V] && p.readsRef(in, a) {
		p.drop(a.V) // a read of a loan's reference is a retain where the take of a local is a move (design 15)
		return
	}
	if p.native(in, i, a) {
		return
	}
	if p.isVP[a.V] && in.Op == oir.IOp && in.Class == oir.CUpdate && in.What == "copy-with-changes" {
		p.drop(a.V) // the update would give back the template's reference, which is the caller's
		return
	}
	if in.Op != oir.IOp || !in.Raise || a.M != oir.Val || seen[a.V] || !e.inlBoxable(in) || len(in.Rets) > 0 || inlConsumes(in) {
		p.drop(a.V)
		return
	}
	seen[a.V] = true
	p.boxes[a.V]++
	p.boxAt[a.V] = append(p.boxAt[a.V], s.bi)
}

// native reports whether operand i of in reads the candidate a in place.
func (p *inlPass) native(in *oir.Instr, i int, a oir.Arg) bool {
	e := p.e
	un := p.cand[a.V].un != nil
	switch {
	case in.Op == oir.IDrop:
		return true
	case in.Op == oir.IOp && in.Class == oir.CGet && a.M == oir.Val && strings.HasPrefix(in.What, "field:") && len(in.Args) == 1 && (!un || e.unionFieldRead(in)):
		return true
	case p.opt[a.V] && i == 0 && in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "exists":
		return true // the presence test reads the slot
	case un && (e.unionCaseSubject(in, i) || e.unionNarrowRead(in, i)):
		return true // the tag of a union value tested by a `case` arm, or the member it narrowed it to (sub-step 7.6)
	case !un && in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "binary" && isGroupEquality(in):
		return true
	case in.Op == oir.IOp && in.Class == oir.CUpdate && in.What == "copy-with-changes" && i == 0 && !p.isVP[a.V]:
		return true
	}
	// a payload-pointer argument of a call through the variant (sub-step 7.5),
	// whose writable positions are all by-value variables (7.7)
	return e.vpNative(in, a.V) && p.mutArgsHeld(in)
}

// mutArgsHeld reports whether every operand at a writable position of the
// callee of in is a candidate: a call through the variant lends the blocks of
// those, and an operand kept by reference has none (sub-step 7.7).
func (p *inlPass) mutArgsHeld(in *oir.Instr) bool {
	fd := p.e.vpDef(in)
	return fd != nil && p.e.vpMutHeld(in, fd, func(v int) bool { return p.cand[v] != nil })
}

// readsRef reports whether in reads the reference field of the group a: the
// take of 7.3 moves that read out of a local, and a loan is given back whole.
func (p *inlPass) readsRef(in *oir.Instr, a oir.Arg) bool {
	info := p.cand[a.V]
	if info == nil || info.lay == nil || info.refTI == nil {
		return false
	}
	if in.Op != oir.IOp || in.Class != oir.CGet || a.M != oir.Val || !strings.HasPrefix(in.What, "field:") {
		return false
	}
	for _, c := range info.lay.Components {
		if c.Ref && in.What == "field:"+c.Name {
			return true
		}
	}
	return false
}

// settle drops the candidates whose boxing uses do not fit their
// definitions: a call's result that is only boxed again, more than one box,
// a box in a loop its definition is not in.
func (p *inlPass) settle() {
	e := p.e
	for v := range p.cand {
		if p.callDef[v] && p.boxes[v] > 0 {
			// a call's result that is only boxed again would cost a
			// copy where the callee's cell was handed on
			p.drop(v)
			continue
		}
		if p.boxes[v] > 1 {
			p.drop(v)
			continue
		}
		for _, bu := range p.boxAt[v] {
			if (p.isVP[v] || p.isMP[v]) && e.reachesBlock(bu, bu) {
				p.drop(v) // a copy per iteration where one at the entry would do
				continue
			}
			if e.reachesBlock(bu, bu) {
				for _, bd := range p.defAt[v] {
					if !e.reachesBlock(bd, bu) || !e.reachesBlock(bu, bd) {
						p.drop(v)
					}
				}
			}
		}
	}
}

// install makes the surviving candidates by-value variables of the function.
func (p *inlPass) install() {
	e := p.e
	for v, info := range p.cand {
		if e.fgroup == nil {
			e.fgroup = map[int]*frameGroup{}
		}
		e.fgroup[v] = &frameGroup{gl: info.gl, inl: info, opt: p.opt[v]}
		if p.isVP[v] || p.isMP[v] {
			// the caller's block: read in place, its reference the caller's
			// (no take); a writable one (7.7) is written in place too, the
			// caller's variable being a by-value variable of the same type
			e.fgroup[v].value = paramReg(e.fd.Params[e.params[v]].Name.Name)
			continue
		}
		if info.un == nil && info.lay.Refs == 1 {
			e.inlineTake(v, info, func(f func(bi int, in *oir.Instr, t *oir.Term)) {
				for _, s := range p.sites {
					f(s.bi, s.in, s.t)
				}
			})
		}
	}
}

// inlineTake finds the read of the reference field of the k = 1 variable v
// that moves the reference out instead of retaining it (rule T for the
// reference part of a value, spike note D): `P(from p, data = update(p.data,
// ...))` reads p.data, and p's old reference is given back by the copy; with
// the read a retain the reference has two holders while update runs and a
// collection is copied in full, with it a move the reference has one and
// the update is in place. The read is the one and only read of that field
// of v, and every other use of v is a drop, a read of another field, or the
// template of a copy with changes that gives the field a value of its own
// (the old reference is released by the template's drop, which finds the
// word cleared); the read runs at most once per definition of v (no path
// from it back to itself that does not define v again). The word is cleared
// at the read, so a raise after it leaves the reference to the result's
// landing, and v's drop releases none.
func (e *oirEmitter) inlineTake(v int, info *inlineInfo, each func(func(bi int, in *oir.Instr, t *oir.Term))) {
	field := ""
	for _, c := range info.lay.Components {
		if c.Ref {
			field = c.Name
		}
	}
	if field == "" {
		return
	}
	var get *oir.Instr
	getBlock, gets, ok := -1, 0, true
	defBlock := map[int]bool{}
	each(func(bi int, in *oir.Instr, t *oir.Term) {
		if t != nil {
			for _, x := range t.Xs {
				ok = ok && x != v
			}
			ok = ok && !(t.Tag == oir.TPanic && t.X == v)
			return
		}
		for _, d := range in.T {
			if d == v {
				defBlock[bi] = true
			}
		}
		for i, a := range in.Args {
			if a.V != v {
				continue
			}
			switch {
			case in.Op == oir.IDrop:
			case in.Op == oir.IOp && in.Class == oir.CGet && a.M == oir.Val && len(in.Args) == 1 && in.What == "field:"+field:
				get, getBlock = in, bi
				gets++
			case in.Op == oir.IOp && in.Class == oir.CGet && a.M == oir.Val && len(in.Args) == 1 && strings.HasPrefix(in.What, "field:"):
			case in.Op == oir.IOp && in.Class == oir.CUpdate && in.What == "copy-with-changes" && i == 0 && givesField(in, field):
			default:
				ok = false
			}
		}
	})
	if !ok || gets != 1 {
		return
	}
	if !defBlock[getBlock] {
		// the read must not run twice for one definition: a path from the
		// read's block back to it has to pass a definition
		seen := make([]bool, len(e.f.Blocks))
		work := []int{}
		push := func(b int) {
			if b >= 0 && b < len(seen) && !seen[b] && !defBlock[b] {
				seen[b] = true
				work = append(work, b)
			}
		}
		step := func(b int) {
			for _, s := range e.f.Blocks[b].Succs() {
				push(s)
			}
			for _, in := range e.f.Blocks[b].Instrs {
				if in.Raise {
					push(in.PB)
				}
			}
		}
		step(getBlock)
		for len(work) > 0 {
			b := work[len(work)-1]
			work = work[:len(work)-1]
			if b == getBlock {
				return
			}
			step(b)
		}
	}
	if e.inlTake == nil {
		e.inlTake = map[*oir.Instr]bool{}
	}
	e.inlTake[get] = true
}

// givesField reports whether the copy with changes in names field among the
// fields it gives a value.
func givesField(in *oir.Instr, field string) bool {
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || len(call.Args) < 1 {
		return false
	}
	for _, a := range call.Args[1:] {
		if a.Name.Name == field {
			return true
		}
	}
	return false
}

// reachesBlock reports whether block to is reachable from block from by one
// or more edges (normal and panic edges alike).
func (e *oirEmitter) reachesBlock(from, to int) bool {
	seen := make([]bool, len(e.f.Blocks))
	work := []int{from}
	first := true
	for len(work) > 0 {
		b := work[len(work)-1]
		work = work[:len(work)-1]
		if !first && b == to {
			return true
		}
		if seen[b] && !first {
			continue
		}
		first = false
		seen[b] = true
		next := append([]int(nil), e.f.Blocks[b].Succs()...)
		for _, in := range e.f.Blocks[b].Instrs {
			if in.Raise && in.PB >= 0 && in.PB < len(e.f.Blocks) {
				next = append(next, in.PB)
			}
		}
		for _, s := range next {
			if s == to {
				return true
			}
			if !seen[s] {
				work = append(work, s)
			}
		}
	}
	return false
}

// inlEscapes gives each operand of in that reads a by-value variable
// outside the native uses a heap copy of its block (boxBlock), read instead
// of the block, as the escape of a frame local (frameEscapes). The
// instruction has a panic edge (inlineValues admits no other), on which the
// copy's allocation raises; from then on a raise of the instruction drops
// the copy first (p6Own), and after the instruction the copy is dropped, the
// variable keeping its value in the block.
func (e *oirEmitter) inlEscapes(in *oir.Instr) (after func()) {
	if in.Op != oir.IOp {
		return func() {}
	}
	var boxed []int
	for i, a := range in.Args {
		fg := e.fgroup[a.V]
		if fg == nil || fg.inl == nil || e.escape[a.V].reg != "" || e.inlNative(in, i) {
			continue
		}
		if a.M != oir.Val || !in.Raise {
			panic("lower: a by-value variable used where its block cannot be boxed (value-representation step 7.2)")
		}
		if e.escape == nil {
			e.escape = map[int]value{}
		}
		box := value{reg: e.boxVar(a.V, fg, true), ty: "ptr"}
		e.escape[a.V] = box
		boxed = append(boxed, a.V)
		if e.escapeDrop == nil {
			e.escapeDrop = map[int]bool{}
		}
		e.escapeDrop[a.V] = true
		if e.l.p6() {
			// a raise of the operation from here gives the copy back first
			ti := e.ti[a.V]
			e.p6Own(func() { e.drop(box, ti) })
		}
	}
	if len(boxed) == 0 {
		return func() {}
	}
	return func() {
		for i := len(boxed) - 1; i >= 0; i-- {
			v := boxed[i]
			if e.l.p6() {
				e.p6OwnEnd()
			}
			if e.escapeDrop[v] { // (an element slot took the copy: takeEscapeCopy)
				e.drop(e.escape[v], e.ti[v])
			}
			delete(e.escapeDrop, v)
			delete(e.escape, v)
		}
	}
}

// inlBoxable reports whether in may be handed a heap copy of a by-value
// operand it borrows: a call of a function the unit declares (the callee
// keeps or returns what it borrows with a count of its own, so the copy's
// drop after the call is the whole of it) or the formatting of a value.
// The operations that store their operand (an element of a collection, a
// field of a construction) take a copy by moving it into the slot
// (takeEscapeCopy), which the W3 text check accepts only at the sites that
// were written for it, and which would drop the copy a second time on a
// raise (p6Own); they keep the variable by reference.
func (e *oirEmitter) inlBoxable(in *oir.Instr) bool {
	if in.Op != oir.IOp {
		return false
	}
	if in.Class == oir.CPrim && in.What == "format" {
		return true
	}
	if in.Class != oir.CCall {
		return false
	}
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || e.collBuiltin(call) || e.chanCall(call) != "" || e.queryStep(call) != "" {
		return false
	}
	if _, io := check.IoCallee(call, e.l.cr); io {
		return false
	}
	sym := e.l.calleeSymOf(call)
	if sym == nil {
		return false
	}
	fd, ok := sym.Decl.(*parse.FunctionDecl)
	if !ok || fd.Body == nil {
		return false
	}
	_, own := e.l.cr.Symbols[fd]
	return own
}

// inlNative reports whether operand k of in reads a by-value variable's
// block in place (the native uses of inlineValues).
func (e *oirEmitter) inlNative(in *oir.Instr, k int) bool {
	a := in.Args[k]
	un := false
	if fg := e.fgroup[a.V]; fg != nil && fg.inl != nil {
		un = fg.inl.un != nil
	}
	switch {
	case k == 0 && in.Class == oir.CPrim && in.What == "exists" && e.fgroup[a.V] != nil && e.fgroup[a.V].opt:
		return true
	case in.Class == oir.CGet && a.M == oir.Val && strings.HasPrefix(in.What, "field:") && len(in.Args) == 1:
		return !un || e.unionFieldRead(in)
	case e.vpNative(in, a.V):
		return true // (a payload pointer of a call through the variant, sub-step 7.5)
	case un:
		return e.unionCaseSubject(in, k) || e.unionNarrowRead(in, k)
	case in.Class == oir.CPrim && in.What == "binary" && isGroupEquality(in):
		return true
	case in.Class == oir.CUpdate && in.What == "copy-with-changes" && k == 0:
		return true
	}
	return false
}

// vpFallback refuses the emission of a by-value-parameter variant whose
// payload-pointer parameters are not all kept as blocks (cand): the ones
// that are not are boxed once at the entry and owned from there, which the
// builder needs to know (oirEmitOne builds again, vpForce). Nothing for a
// function that is not a variant.
func (e *oirEmitter) vpFallback(cand map[int]*inlineInfo) {
	if e.l.curVP == nil {
		return
	}
	var fb, mut []string
	for pi, p := range e.f.Params {
		if _, vp := e.vpParamIndex(p.V); !vp || !e.used[p.V] || p.Own || cand[p.V] != nil {
			continue
		}
		if p.Loan {
			mut = append(mut, strconv.Itoa(pi)) // (a loan cannot be boxed at the entry: the variant loses it, 7.7)
			continue
		}
		fb = append(fb, strconv.Itoa(pi))
	}
	if len(mut) > 0 {
		e.refuse("vp-mutable:%s", strings.Join(mut, ","))
	}
	if len(fb) > 0 {
		e.refuse("vp-fallback:%s", strings.Join(fb, ","))
	}
}

// inlMove is a move or copy out of a by-value variable: into another
// by-value variable a copy of the block, into a by-reference variable a
// heap copy of it.
func (e *oirEmitter) inlMove(in *oir.Instr, src *frameGroup) {
	t := in.T[0]
	// a copy leaves the source its reference and gives the destination one
	// of its own (a retain); a move gives the reference over, the source's
	// word cleared
	copied := in.Op == oir.ICopy
	if dst := e.fgroup[t]; dst != nil && dst.inl != nil {
		if copied {
			e.l.copyBlock(dst.inl, dst.value, src.value)
		} else {
			e.l.emitBlockCopy(dst.inl, dst.value, src.value)
			e.l.storeNullRef(src.inl, src.value)
		}
		e.store(t, e.presentIn(t, dst, in.Args[0].V, src))
		return
	}
	if copied {
		e.store(t, value{reg: e.boxVar(in.Args[0].V, src, true), ty: "ptr"})
		return
	}
	cell := e.boxVar(in.Args[0].V, src, false)
	e.l.storeNullRef(src.inl, src.value)
	e.store(t, value{reg: cell, ty: "ptr"})
}

// isMoveLike is a move, a copy, or the `own` of a `mutable` binding (which
// moves a value that is no collection as it is): one operand into one
// result.
func isMoveLike(in *oir.Instr) bool {
	if len(in.T) != 1 || len(in.Args) != 1 {
		return false
	}
	return in.Op == oir.IMove || in.Op == oir.ICopy || in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "own"
}

// vretDef is the function a call instruction defining one variable calls
// when its result may be written into that variable's block (sub-step 7.4):
// a plain call, by name, of a function of this unit that has a result-slot
// variant for a result held by value (sretEligible), with plain arguments
// (the form the variant's call is written for). nil for any other
// instruction; such a definition by a call keeps the variable by
// reference, and a call that reaches the emitter by another route is
// adopted by e.store (inlAdopt).
func (e *oirEmitter) vretDef(in *oir.Instr) *parse.FunctionDecl {
	l := e.l
	if in.Op != oir.IOp || in.Class != oir.CCall || len(in.T) != 1 || l.instSubst != nil || l.foreignInstCR != nil {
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
	if !ok || !l.oirAuto.unit[fd] || l.oirBuilder().Enclosing(fd) != nil || !l.vretEligible(fd) {
		return nil
	}
	if _, has := l.funcByDecl[fd]; !has || len(sym.Type.Returns) != 1 || !l.vretByValue(sym.Type.Returns[0]) {
		return nil
	}
	if len(call.Args) != len(fd.Params) {
		return nil
	}
	for _, a := range call.Args {
		if a.Mutable || a.From || a.Name.Name != "" {
			return nil
		}
	}
	return fd
}

// retByValue is the return of x in the result-slot variant of a function
// whose result is held by value: the layout bytes of x are written into the
// caller's block sret, the reference of a value that holds one moving with
// them, and the variant returns the block. Nothing here raises, so the
// caller's block is written once, after the last raising point of the
// function, and a raise before it leaves the block as the caller made it
// (its reference word null). A by-value x is copied from its block; any
// other x is a cell this function owns, unboxed into the block (the
// reference retained) and released.
func (e *oirEmitter) retByValue(x int, sret string, info *inlineInfo) {
	l := e.l
	// (a narrowed `@T`, `if r? return r`, is the same cell; an `@T` result takes
	// an optional or a value, and is null where the result is absent)
	if !l.sameHeld(e.ti[x], e.retTI) {
		panic("lower: the result variable's layout is not the result's (value-representation step 7.4)")
	}
	if fg := e.fgroup[x]; fg != nil && fg.inl != nil {
		l.emitBlockCopy(info, sret, fg.value)
		e.emit("ret ptr %s", e.retPresent(x, fg, sret))
		return
	}
	v := e.load(x)
	if v.ty != "ptr" || e.frame[x] != nil || e.linear[x] {
		panic("lower: a by-value result that is not a cell pointer (value-representation step 7.4)")
	}
	if optionalElem(e.retTI) != nil {
		e.retOptCell(x, v, sret, info)
		return
	}
	l.unboxBlock(info, sret, v.reg)
	e.drop(v, e.ti[x])
	e.emit("ret ptr %s", sret)
}

// inlAdopt gives the by-value variable v the heap result x of a call that
// did not write into its block (a call the emitter reaches by a route
// without a result-slot variant): the layout bytes are copied into the
// block, the reference retained, and the cell the call returned released.
func (e *oirEmitter) inlAdopt(v int, fg *frameGroup, x value) {
	if x.ty != "ptr" {
		panic("lower: a by-value call result that is not a pointer (value-representation step 7.4)")
	}
	e.adoptCell(v, fg, x)
}

// inlConsumes reports whether in consumes an operand. The heap copy of a
// borrowed by-value operand is acquired before the instruction's own
// operands are held for the call, so a raise of that acquisition would take
// the instruction's panic edge with the consumed operand still the caller's,
// where the edge assumes the call took it; such an instruction keeps the
// variable by reference. (Found by 7.4, which made the results of calls
// by-value variables passed to calls like these.)
func inlConsumes(in *oir.Instr) bool {
	for _, a := range in.Args {
		if a.M == oir.Consume {
			return true
		}
	}
	return false
}

// callGuards arms the two checks of a call that crosses a by-value boundary
// and returns the one that closes them (deferred by instr): a by-value
// argument read in place by the callee's variant must be written through it
// by emitCall (sub-step 7.5), and a call defining a by-value variable must
// store its result in the block or adopt it (sub-step 7.4); a lowerer defect
// of either kind is loud, never a dangling pointer or a lost result. A panic
// already in flight (a refusal) passes through.
func (e *oirEmitter) callGuards(in *oir.Instr) func() {
	vp := e.vpDef(in) != nil && e.vpUseNative(in)
	if vp {
		e.vpExpect = in
	}
	def := false
	if in.Op == oir.IOp && in.Class == oir.CCall && len(in.T) == 1 {
		if fg := e.fgroup[in.T[0]]; fg != nil && fg.inl != nil {
			e.inlDefOn, e.inlDefV, e.inlStored = true, in.T[0], false
			def = true
		}
	}
	return func() {
		if r := recover(); r != nil {
			panic(r)
		}
		if vp && e.vpExpect == in {
			panic("lower: a by-value argument was not passed through the by-value-parameter variant (value-representation step 7.5): " + calleeNameOf(in.Src.(*parse.CallExpr)))
		}
		if def {
			if !e.inlStored {
				panic("lower: a call defining a by-value variable did not store its result (value-representation step 7.4): " + calleeNameOf(in.Src.(*parse.CallExpr)))
			}
			e.inlDefOn = false
		}
	}
}
