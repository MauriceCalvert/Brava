package lower

// Optionals of by-value types, sub-step 7.6 (value-representation plan step 7;
// knob level 3 of -test-inline-values; design section 14.3): a local `@T` whose
// T is held by value (a group, a data union, a Result) is the block of T and
// the variable's own pointer slot, which mirrors presence: the block's address
// while the optional holds a value, null while it does not (NONE).
//
// The slot is what every reader of `@T` already reads (the presence test
// `exists`, the field reads of the arm that narrowed it, a drop), so those uses
// need no code of their own. The block owns the references, as for T, and holds
// nothing while the optional is absent (a reference word null, a union's tag
// none), so its drop is the drop of T whatever the slot says.
//
// Definitions, all native: the constant NONE (the slot written null), the `own`
// of a by-value T (a copy of the block, the slot its address), and a move or
// copy from another by-value optional (the slot copied through a select on the
// source's). A value that arrives by reference (a call's result, a field, an
// element) keeps the variable by reference, as it does for T. A use that is
// not native boxes the block: a heap cell when the slot is set, null when not
// (boxVar), so a callee that keeps what it is given gets a cell, as it did.

import (
	"bravac/check"
	"bravac/oir"
)

// optionalElem is T of an `@T`, nil for any other type.
func optionalElem(ti *check.TypeInfo) *check.TypeInfo {
	if ti != nil && ti.Kind == check.TkRef && ti.Elem != nil && ti.Elem.Kind != check.TkRef {
		return ti.Elem
	}
	return nil
}

// byValueOpt reports whether a variable of the type `@T` is held by value (the
// block of T, in info) at level 3 of the knob.
func (l *lowerer) byValueOpt(ti *check.TypeInfo) (*inlineInfo, bool) {
	el := optionalElem(ti)
	if el == nil || l.testInlineValues < 3 {
		return nil, false
	}
	return l.byValueVar(el)
}

// candInfo is the by-value form of a variable's type: that of a group, a union
// or a Result, or of an optional of one (opt).
func (p *inlPass) candInfo(ti *check.TypeInfo) (info *inlineInfo, opt, ok bool) {
	l := p.e.l
	if optionalElem(ti) != nil {
		info, ok = l.byValueOpt(ti)
		return info, true, ok
	}
	if ti == nil || (ti.Kind != check.TkGroup && !unionLike(ti)) {
		return nil, false, false
	}
	info, ok = l.byValueVar(ti)
	return info, false, ok
}

// moveOK reports whether the by-value variable s may be moved or copied into
// the by-value variable d: the same type, an optional taking an optional or a
// value, a value taking only a value (an unwrap is a read of a present one,
// which a use of the optional already is).
func (p *inlPass) moveOK(d, s int) bool {
	if p.cand[d] == nil || p.cand[s] == nil || (p.opt[s] && !p.opt[d]) {
		return false
	}
	return p.sameType(d, s)
}

// unopt is the type a by-value variable holds: T for an `@T`.
func unopt(ti *check.TypeInfo) *check.TypeInfo {
	if el := optionalElem(ti); el != nil {
		return el
	}
	return ti
}

// optDef reports whether in defines the by-value optional t natively: the
// constant NONE.
func (p *inlPass) optDef(in *oir.Instr) bool {
	return in.Op == oir.IOp && in.Class == oir.CPrim && in.What == "constant:NONE"
}

// presentIn is the value stored in the slot of the variable t that takes the
// block of src by a move or a copy: its address when it holds a value, and for
// an optional source only when the source does.
func (e *oirEmitter) presentIn(t int, dst *frameGroup, s int, src *frameGroup) value {
	if !dst.opt || !src.opt {
		return value{reg: dst.value, ty: "ptr"}
	}
	cur := e.reg()
	e.emit("%s = load ptr, ptr %s", cur, e.slot[s])
	return e.selectPresent(cur, dst.value)
}

// selectPresent is val when cur (an optional's pointer) holds a value, null when
// it does not.
func (e *oirEmitter) selectPresent(cur, val string) value {
	has := e.reg()
	e.emit("%s = icmp ne ptr %s, null", has, cur)
	out := e.reg()
	e.emit("%s = select i1 %s, ptr %s, ptr null", out, has, val)
	return value{reg: out, ty: "ptr"}
}

// boxVar is a heap cell for the value of the by-value variable v (fg): a copy
// that leaves the block its value when keep is set, else the block's value moved
// into it. For an optional, the cell when it holds a value and null when it does
// not; the cell is held in an entry-block slot across the branch, as boxUnion's.
func (e *oirEmitter) boxVar(v int, fg *frameGroup, keep bool) string {
	l := e.l
	box := func() string {
		if keep {
			return l.boxBlockCopy(fg.inl, fg.value)
		}
		return l.boxBlock(fg.inl, fg.value)
	}
	if !fg.opt {
		return box()
	}
	cur := e.reg()
	e.emit("%s = load ptr, ptr %s", cur, e.slot[v])
	return e.condBox(cur, box)
}

// condBox is box() when the optional's pointer cur holds a value, null when it
// does not; the cell is held in an entry-block slot across the branch, as
// boxUnion's.
func (e *oirEmitter) condBox(cur string, box func() string) string {
	l := e.l
	res := l.unionTemp()
	l.b.Emit("store ptr null, ptr %s", res)
	has := e.reg()
	e.emit("%s = icmp ne ptr %s, null", has, cur)
	then, done := l.b.FreshLabel("io_box"), l.b.FreshLabel("io_boxed")
	e.emit("br i1 %s, label %%%s, label %%%s", has, then, done)
	l.b.StartBlock(then)
	cell := box()
	e.emit("store ptr %s, ptr %s", cell, res)
	e.emit("br label %%%s", done)
	l.b.StartBlock(done)
	out := e.reg()
	e.emit("%s = load ptr, ptr %s", out, res)
	return out
}

// heldVar is the by-value form of a variable's or parameter's type: byValueVar's,
// or an optional's (byValueOpt).
func (l *lowerer) heldVar(ti *check.TypeInfo) (*inlineInfo, bool) {
	if optionalElem(ti) != nil {
		return l.byValueOpt(ti)
	}
	return l.byValueVar(ti)
}

// sameHeld reports whether two types are held in one by-value form, an `@T`
// as its T: a block of the one is the other's (the slot says whether it is
// present).
func (l *lowerer) sameHeld(a, b *check.TypeInfo) bool {
	return l.sameInlineType(unopt(a), unopt(b))
}

// optCallDef reports whether in is a call whose callee writes its `@T` result
// into the block of the by-value optional t (the result-slot variant, which
// returns the block or null).
func (p *inlPass) optCallDef(in *oir.Instr, t int) bool {
	e, l := p.e, p.e.l
	fd := e.vretDef(in)
	if fd == nil {
		return false
	}
	rt := returnType(l.cr, fd)
	if optionalElem(rt) == nil || !l.sameHeld(e.ti[t], rt) {
		return false
	}
	p.callDef[t] = true
	return true
}

// storeSret gives the by-value variable v the result r of the result-slot
// variant it was called through: its block for a value, the block or null for
// an optional (which is what its slot holds).
func (e *oirEmitter) storeSret(v int, fg *frameGroup, r string) {
	if fg.opt {
		e.inlInPlace = true
		e.store(v, value{reg: r, ty: "ptr"})
		return
	}
	e.store(v, value{reg: fg.value, ty: "ptr"})
}

// inlDefValue is what the slot of the by-value variable v holds once a call
// that defines it returned x: its result written in place, or a heap result
// adopted into the block.
func (e *oirEmitter) inlDefValue(v int, fg *frameGroup, x value) value {
	switch {
	case e.inlInPlace:
		e.inlInPlace = false
		return x
	case x.reg == fg.value:
		return value{reg: fg.value, ty: "ptr"}
	}
	e.inlAdopt(v, fg, x)
	if fg.opt {
		return e.selectPresent(x.reg, fg.value)
	}
	return value{reg: fg.value, ty: "ptr"}
}

// adoptCell moves the heap result x of a call into the block of v and gives
// the cell back; for an optional only when x holds a value.
func (e *oirEmitter) adoptCell(v int, fg *frameGroup, x value) {
	if !fg.opt {
		e.l.unboxBlock(fg.inl, fg.value, x.reg)
		e.drop(x, e.ti[v])
		return
	}
	l := e.l
	has := e.reg()
	e.emit("%s = icmp ne ptr %s, null", has, x.reg)
	then, done := l.b.FreshLabel("io_adopt"), l.b.FreshLabel("io_adopted")
	e.emit("br i1 %s, label %%%s, label %%%s", has, then, done)
	l.b.StartBlock(then)
	l.unboxBlock(fg.inl, fg.value, x.reg)
	e.emit("br label %%%s", done)
	l.b.StartBlock(done)
	e.drop(x, e.ti[v])
}

// retPresent is what a result-slot variant returns for the by-value variable x
// copied into the caller's block sret: the block, or for an `@T` result also
// from an optional that holds nothing, null.
func (e *oirEmitter) retPresent(x int, fg *frameGroup, sret string) string {
	if !fg.opt || optionalElem(e.retTI) == nil {
		return sret
	}
	cur := e.reg()
	e.emit("%s = load ptr, ptr %s", cur, e.slot[x])
	return e.selectPresent(cur, sret).reg
}

// retOptCell is the return of the cell pointer v (of x) from the result-slot
// variant of a function with an `@T` result: the cell unboxed into the
// caller's block and given back when it holds a value, null when it does not.
func (e *oirEmitter) retOptCell(x int, v value, sret string, info *inlineInfo) {
	l := e.l
	has := e.reg()
	e.emit("%s = icmp ne ptr %s, null", has, v.reg)
	then, done := l.b.FreshLabel("io_ret"), l.b.FreshLabel("io_retd")
	e.emit("br i1 %s, label %%%s, label %%%s", has, then, done)
	l.b.StartBlock(then)
	l.unboxBlock(info, sret, v.reg)
	e.emit("br label %%%s", done)
	l.b.StartBlock(done)
	e.drop(v, e.ti[x]) // (the cell of an absent result is null)
	out := e.reg()
	e.emit("%s = select i1 %s, ptr %s, ptr null", out, has, sret)
	e.emit("ret ptr %s", out)
}

// vpBoxParam is the owned copy of the by-value parameter v, a payload pointer,
// made at the entry of a variant that keeps it: for an optional a cell when the
// caller passed a value, null when not.
func (e *oirEmitter) vpBoxParam(v int, info *inlineInfo, param string) string {
	box := func() string { return e.l.boxBlockCopy(info, param) }
	if optionalElem(e.ti[v]) == nil {
		return box()
	}
	return e.condBox(param, box)
}
