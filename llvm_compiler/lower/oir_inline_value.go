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
	"strings"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// inlineValues picks the by-value group variables of the function (e.fgroup
// entries with inl set). Off (testInlineValues 0) it does nothing.
func (e *oirEmitter) inlineValues() {
	l := e.l
	if l.testInlineValues <= 0 || e.fd.Yields || e.coro || e.nest != nil {
		return
	}
	cand := map[int]*inlineInfo{}
	captured := map[string]bool{}
	oir.Walk(e.fd, func(n parse.Node) bool {
		if ns, ok := n.(*parse.NestedFuncStmt); ok {
			for _, name := range l.oirBuilder().Captures(ns.Decl) {
				captured[name] = true
			}
			return false
		}
		return true
	})
	for v, vr := range e.f.Vars {
		ti := e.ti[v]
		if ti == nil || ti.Kind != check.TkGroup || !e.used[v] || e.ll[v] != "ptr" || e.frame[v] != nil || e.linear[v] ||
			e.fieldLit[v] != nil || e.token[v] || e.iter[v] != nil || captured[vr.Name] {
			continue
		}
		if _, isParam := e.params[v]; isParam {
			continue
		}
		info, ok := l.inlineHeld(ti)
		if !ok || info.lay.Refs != 0 || len(info.gl.fieldTypes) == 0 {
			continue
		}
		cand[v] = info
	}
	if len(cand) == 0 {
		return
	}
	// every instruction and terminator, reachable or not (a landing may
	// hold a use)
	type site struct {
		bi int
		in *oir.Instr
		t  *oir.Term
	}
	var sites []site
	for bi, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			sites = append(sites, site{bi: bi, in: in})
		}
		sites = append(sites, site{bi: bi, t: &e.f.Blocks[bi].Term})
	}
	sameType := func(a, b int) bool {
		ga, ok1 := l.layoutForTypeInfo(e.ti[a])
		gb, ok2 := l.layoutForTypeInfo(e.ti[b])
		return ok1 && ok2 && ga.typeName == gb.typeName
	}
	ctorDef := func(in *oir.Instr) bool {
		if in.Op != oir.IOp || len(in.T) != 1 || !(in.Class == oir.CNew || in.Class == oir.CUpdate && in.What == "copy-with-changes") {
			return false
		}
		call, ok := in.Src.(*parse.CallExpr)
		return ok && !call.CtorTemplate
	}
	for {
		changed := false
		drop := func(v int) {
			if _, ok := cand[v]; ok {
				delete(cand, v)
				changed = true
			}
		}
		boxes := map[int]int{}     // the boxing uses of each variable
		boxAt := map[int][]int{}   // their blocks
		defAt := map[int][]int{}   // the blocks of its definitions
		for _, s := range sites {
			if s.t != nil {
				switch s.t.Tag {
				case oir.TRet:
					for _, x := range s.t.Xs {
						if _, ok := cand[x]; !ok {
							continue
						}
						if len(s.t.Xs) != 1 || s.t.InTry || e.retMade[x] || e.l.curSret != "" {
							drop(x)
							continue
						}
						boxes[x]++
						boxAt[x] = append(boxAt[x], s.bi)
					}
				case oir.TPanic:
					drop(s.t.X)
				}
				continue
			}
			in := s.in
			for _, t := range in.T {
				if _, ok := cand[t]; !ok {
					continue
				}
				switch {
				case ctorDef(in):
				case isMoveLike(in) && in.Args[0].V != t &&
					cand[in.Args[0].V] != nil && sameType(t, in.Args[0].V):
				default:
					drop(t)
					continue
				}
				defAt[t] = append(defAt[t], s.bi)
			}
			seen := map[int]bool{}
			for i, a := range in.Args {
				if _, ok := cand[a.V]; !ok {
					continue
				}
				if isMoveLike(in) {
					if d := in.T[0]; cand[d] != nil && sameType(d, a.V) && d != a.V {
						continue // by value into by value: a memcpy
					}
					drop(a.V) // into a by-reference variable: a move has no panic edge for a heap copy
					continue
				}
				switch {
				case in.Op == oir.IDrop:
					continue
				case in.Op == oir.IOp && in.Class == oir.CGet && a.M == oir.Val && strings.HasPrefix(in.What, "field:") && len(in.Args) == 1:
					continue
				case in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "binary" && isGroupEquality(in):
					continue
				case in.Op == oir.IOp && in.Class == oir.CUpdate && in.What == "copy-with-changes" && i == 0:
					continue
				}
				if in.Op != oir.IOp || !in.Raise || a.M != oir.Val || seen[a.V] || !e.inlBoxable(in) || len(in.Rets) > 0 {
					drop(a.V)
					continue
				}
				seen[a.V] = true
				boxes[a.V]++
				boxAt[a.V] = append(boxAt[a.V], s.bi)
			}
		}
		for v := range cand {
			if boxes[v] > 1 {
				drop(v)
				continue
			}
			for _, bu := range boxAt[v] {
				if e.reachesBlock(bu, bu) {
					for _, bd := range defAt[v] {
						if !e.reachesBlock(bd, bu) || !e.reachesBlock(bu, bd) {
							drop(v)
						}
					}
				}
			}
		}
		if !changed {
			break
		}
	}
	for v, info := range cand {
		if e.fgroup == nil {
			e.fgroup = map[int]*frameGroup{}
		}
		e.fgroup[v] = &frameGroup{gl: info.gl, inl: info}
	}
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
		box := value{reg: e.l.boxBlock(fg.inl, fg.value), ty: "ptr"}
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
	switch {
	case in.Class == oir.CGet && a.M == oir.Val && strings.HasPrefix(in.What, "field:") && len(in.Args) == 1:
		return true
	case in.Class == oir.CPrim && in.What == "binary" && isGroupEquality(in):
		return true
	case in.Class == oir.CUpdate && in.What == "copy-with-changes" && k == 0:
		return true
	}
	return false
}

// inlMove is a move or copy out of a by-value variable: into another
// by-value variable a copy of the block, into a by-reference variable a
// heap copy of it.
func (e *oirEmitter) inlMove(in *oir.Instr, src *frameGroup) {
	t := in.T[0]
	if dst := e.fgroup[t]; dst != nil && dst.inl != nil {
		e.l.emitBlockCopy(dst.inl, dst.value, src.value)
		e.store(t, value{reg: dst.value, ty: "ptr"})
		return
	}
	e.store(t, value{reg: e.l.boxBlock(src.inl, src.value), ty: "ptr"})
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
