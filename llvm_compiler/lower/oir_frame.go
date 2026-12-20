package lower

import (
	"bravac/lower/ir"
	"fmt"

	"bravac/check"
	"bravac/oir"
	"bravac/parse"
)

// OIR frame blocks (R-17-BOUNDED-2, R-14-NOALLOC-3): a local BoundedList
// of non-holding elements the old path stores inline (inlineEligible, its
// own decision per variable) is a block in the frame here too: the Store
// header with the immortal count, the seq header and the element words
// (emitInlineHeader). The variable's slot holds the block's address for
// the whole frame; the OIR's definitions of the variable copy into the
// block, its in-place updates (append, clear, an element store) work in
// the block within its capacity, and its reads that stay in the frame (a
// subscript, an iteration, count / contains, a read-only parameter) read
// the block. Every other read is an escape and takes a heap copy of the
// value (inlineEscapeRead), so no holder outside the frame ever points
// into it: a copy into another binding, a consuming operand, a call
// argument its callee may keep, a return. The immortal count makes the
// OIR's own count updates on the block no-ops; the emitter skips them.
//
// What is carried: a BoundedList local (a BoundedString among them: a
// BoundedList(CodePoint, N), R-03-STRING-4; not a Set or Map; not
// lent `mutable`, not captured by a nested function, not destructured
// into), a List literal written straight into the block, a call of a
// function with a result-slot variant (sretEligible) writing into it.

type oirFrame struct {
	ti    *check.TypeInfo
	c     int64
	block string
}

// copyFrom writes the value src into the block (inlineCopyFrom).
func (fr *oirFrame) copyFrom(l *lowerer, src string) {
	l.inlineCopyFromTag(fr.block, src, fr.c, true, fr.slotTag())
}

// slotTag is the tag of the block's slots (-1: not a List's).
func (fr *oirFrame) slotTag() int { return inlineTagOf(fr.ti) }

// clone is a heap copy of the block's value (inlineEscapeRead).
func (fr *oirFrame) clone(l *lowerer) value {
	return l.emitCollCloneTI(value{reg: fr.block, ty: "ptr"}, fr.ti)
}

// frameLocals records the inline-eligible BoundedList locals of the
// function by name (boundedInlineWhy's walk); "" or a refusal for the
// locals the frame does not carry.
func (e *oirEmitter) frameCandidate(name parse.Ident, sym *check.Symbol) string {
	l := e.l
	if sym == nil || !check.IsBounded(sym.Type) {
		return ""
	}
	if _, ok := l.inlineEligible(name, sym); !ok {
		return ""
	}
	ti := check.AsList(sym.Type)
	if !isCollKind(ti.Kind) || l.collPartsHold(ti) {
		return "bounded-inline-local"
	}
	if e.frameSyms == nil {
		e.frameSyms = map[string]*check.Symbol{}
	}
	if prev, dup := e.frameSyms[name.Name]; dup && prev != sym {
		return "bounded-inline-shadow"
	}
	e.frameSyms[name.Name] = sym
	return ""
}

// frames maps the OIR variables of the frame locals (by name: one
// declaration each) to their blocks, and refuses the uses the frame does
// not carry.
func (e *oirEmitter) frames() {
	if len(e.frameSyms) == 0 {
		return
	}
	// a nested function may capture a frame local it only reads in place
	// (a subscript, an iteration, count / contains …): its environment
	// holds the variable's slot, which holds the block, and the call
	// returns before the frame ends (R-11-NEST-6); any other capture of
	// one is not carried
	oir.Walk(e.fd, func(n parse.Node) bool {
		ns, ok := n.(*parse.NestedFuncStmt)
		if !ok {
			return true
		}
		for _, name := range e.l.oirBuilder().Captures(ns.Decl) {
			if sym := e.frameSyms[name]; sym != nil && !e.captureReadOnly(ns.Decl, sym) {
				e.refuse("bounded-inline-nested")
			}
		}
		return false
	})
	e.frame = map[int]*oirFrame{}
	for v, vr := range e.f.Vars {
		sym := e.frameSyms[vr.Name]
		if sym == nil || vr.Name == "" || e.ti[v] == nil {
			continue
		}
		if _, isParam := e.params[v]; isParam {
			continue
		}
		ft := check.AsList(sym.Type) // a BoundedString is a BoundedList(CodePoint, N)
		e.frame[v] = &oirFrame{ti: ft, c: inlineWords(ft)}
	}
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, in := range b.Instrs {
			for _, a := range in.Args {
				if fr := e.frame[a.V]; fr != nil && a.M == oir.Loan && !e.frameLoanCall(in) {
					e.refuse("bounded-inline-loan")
				}
			}
			if _, ok := in.Src.(*parse.DestructureStmt); ok && in.Op != oir.IMove {
				// (a result moved into a frame local is copied into its
				// block, frameInstr, or written there by the call, tupCall)
				for _, t := range in.T {
					if e.frame[t] != nil {
						e.refuse("bounded-inline-destructure")
					}
				}
			}
		}
	}
}

// frameBlocks allocates the blocks in the entry (emitBody).
func (e *oirEmitter) frameBlocks() {
	l := e.l
	for v, fr := range e.frame {
		fr.block = l.emitInlineHeader(l.lyAlloca(inlineBlockType(fr.c)), fr.c, listSlotTag(fr.ti))
		e.emit("store ptr %s, ptr %s", fr.block, e.slot[v])
		delete(e.counted, e.slot[v]) // the block owns no reference (W3)
		if l.debugMode && (check.DebugBoundedListElement(fr.ti) != nil || check.DebugBoundedKeyed(fr.ti)) {
			sym := e.frameSyms[e.f.Vars[v].Name]
			if _, local := sym.Decl.(*parse.TypedVarDecl); local {
				name := check.DebugLocalEditKey(sym.Decl)
				if check.DebugBoundedKeyed(fr.ti) {
					if l.debugBoundedKeyed == nil {
						l.debugBoundedKeyed = map[string]*check.TypeInfo{}
					}
					l.debugBoundedKeyed[name] = fr.ti
				} else {
					if l.debugBoundedSlots == nil {
						l.debugBoundedSlots = map[string]int64{}
					}
					l.debugBoundedSlots[name] = fr.ti.BoundedCap
				}
			}
		}
	}
}

// frameInstr emits in when it defines or drops a frame local, or reads
// one in a way the frame carries specially; true when it did.
func (e *oirEmitter) frameInstr(b *oir.Block, ii int, in *oir.Instr) bool {
	if e.frame == nil {
		return false
	}
	l := e.l
	switch in.Op {
	case oir.IDrop:
		return e.frame[in.Args[0].V] != nil // the block is never freed
	case oir.ICopy, oir.IMove:
		t, a := in.T[0], in.Args[0].V
		fr := e.frame[t]
		if fr == nil {
			if src := e.frame[a]; src != nil {
				// a copy out of the frame: a heap copy of its own
				e.store(t, src.clone(l))
				return true
			}
			return false
		}
		if src := e.frame[a]; src != nil {
			fr.copyFrom(l, src.block) // block to block
			return true
		}
		x := e.load(a)
		if x.ty != "ptr" {
			e.refuse("frame-def-%s", x.ty)
		}
		fr.copyFrom(l, x.reg)
		if in.Op == oir.IMove {
			e.drop(x, e.ti[a]) // the moved value, copied in
		}
		return true
	case oir.IOp:
		if in.Class == oir.CPrim && in.What == "concat" && len(in.T) == 1 && len(in.Args) == 2 {
			// `xs = xs & ys` of a BoundedList frame local: ys's elements
			// appended in the block within its capacity (inlineConcat)
			if fr, mv := e.frameDest(b, ii, in.T[0]); fr != nil && fr.ti.Kind == check.TkSequence && e.frame[in.Args[0].V] == fr {
				var src string
				known := -1 // the source's tag when its static type fixes it (a frame block)
				if rf := e.frame[in.Args[1].V]; rf != nil {
					src = rf.block
					known = rf.slotTag()
				} else if x := e.load(in.Args[1].V); x.ty == "ptr" && check.AsList(e.ti[in.Args[1].V]) != nil && check.AsList(e.ti[in.Args[1].V]).Kind == check.TkSequence {
					src = x.reg
				} else {
					return false
				}
				e.frameConcat(fr, src, known)
				e.skip[mv] = true
				return true
			}
		}
		if in.Class == oir.CNew && in.What == "construct" && len(in.T) == 1 {
			if fr, mv := e.frameDest(b, ii, in.T[0]); fr != nil {
				if e.frameLiteral(in, fr) {
					e.skip[mv] = true
					return true
				}
			}
		}
	}
	return false
}

// frameConcat appends the elements of the seq src (borrowed) to the
// block of fr within its capacity (RangeOverflow past it), as the old
// path's inlineConcat.
func (e *oirEmitter) frameConcat(fr *oirFrame, src string, known int) {
	l := e.l
	n0, m, tot := e.reg(), e.reg(), e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: n0, Ty: "i64", Addr: fr.block})
	e.l.b.EmitLoad(ir.Load{Dst: m, Ty: "i64", Addr: src})
	e.emit("%s = add i64 %s, %s", tot, n0, m)
	l.emitInlineFull(tot, "sgt", fr.c)
	tag := listSlotTag(fr.ti)
	sdp, sd, base := e.reg(), e.reg(), e.reg()
	e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 2", sdp, src)
	e.l.b.EmitLoad(ir.Load{Dst: sd, Ty: "ptr", Addr: sdp})
	l.ensureSlotHelpers()
	scp, scw, srcTag := e.reg(), e.reg(), e.reg()
	e.emit("%s = getelementptr "+pInb+" i8, ptr %s, i64 8", scp, src)
	e.l.b.EmitLoad(ir.Load{Dst: scw, Ty: "i64", Addr: scp})
	e.emit("%s = lshr i64 %s, %d", srcTag, scw, check.SlotTagShift)
	e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", base, fr.block, inlineElemWord)
	dst := slotAddr(e.emit, e.reg, base, n0, tag)
	// a source of the destination's own width copies at that width; any
	// other (a seq an erased generic body built holds words, finding #1540)
	// slot by slot through the dispatching helper
	// (a frame source's tag is its static type's: the test is decided here)
	same := e.reg()
	e.emit("%s = icmp eq i64 %s, %d", same, srcTag, tag)
	sameCond := same
	if known == tag {
		sameCond = "true"
	}
	headL, bodyL, doneL := l.b.FreshLabel("o.cat_head"), l.b.FreshLabel("o.cat_body"), l.b.FreshLabel("o.cat_done")
	fPre := l.b.FreshLabel("o.cat_fpre")
	e.emit("br i1 %s, label %%%s, label %%%s, !prof %s", sameCond, fPre, headL+"_pre", e.l.mdLikely())
	l.b.StartBlock(fPre)
	l.emitCopySlots(dst, sd, m, tag)
	e.emit("br label %%%s", doneL)
	l.b.StartBlock(headL + "_pre")
	e.emit("br label %%%s", headL)
	l.b.StartBlock(headL)
	i, i1 := "%"+headL+".i", "%"+headL+".i1"
	e.emit("%s = phi i64 [ 0, %%%s ], [ %s, %%%s ]", i, headL+"_pre", i1, bodyL)
	more := "%" + headL + ".more"
	e.emit("%s = icmp slt i64 %s, %s", more, i, m)
	e.emit("br i1 %s, label %%%s, label %%%s", more, bodyL, doneL)
	l.b.StartBlock(bodyL)
	dp := "%" + headL + ".dp"
	cv := e.reg()
	e.emit("%s = call i64 @brava_slot_load(ptr %s, i64 %s, i64 %s)", cv, sd, i, srcTag)
	e.emit("%s = getelementptr "+pInb+" %s, ptr %s, i64 %s", dp, slotLLVMType(tag), dst, i)
	slotStore(e.emit, e.reg, dp, cv, tag)
	e.emit("%s = add i64 %s, 1", i1, i)
	e.emit("br label %%%s", headL)
	l.b.StartBlock(doneL)
	e.emit("store i64 %s, ptr %s", tot, fr.block)
}

// frameDest is the frame local the result t of instruction ii moves into
// right after it (its only use), and that move.
func (e *oirEmitter) frameDest(b *oir.Block, ii, t int) (*oirFrame, *oir.Instr) {
	// (past the drops between: of the destination's old value, which the
	// block keeps, or of other variables; and the capacity check of the
	// result, R-17-BOUNDED-3, which the copy into the block makes)
	var checks []*oir.Instr
	j := ii + 1
	for j < len(b.Instrs) {
		x := b.Instrs[j]
		if x.Op == oir.IDrop && x.Args[0].V != t {
			j++
			continue
		}
		if x.Op == oir.IOp && x.Class == oir.CCheck && x.What == "bounded" && len(x.Args) == 1 && x.Args[0].V == t {
			checks = append(checks, x)
			j++
			continue
		}
		break
	}
	if j >= len(b.Instrs) || e.uses(t) != 1+len(checks) {
		return nil, nil
	}
	mv := b.Instrs[j]
	if mv.Op != oir.IMove || len(mv.Args) != 1 || mv.Args[0].V != t {
		return nil, nil
	}
	if fr := e.frame[mv.T[0]]; fr != nil {
		for _, c := range checks {
			e.skip[c] = true
		}
		return fr, mv
	}
	return nil, nil
}

// frameLiteralFits reports whether the literal in can be written
// straight into a block of type ti and inline code c (frameLiteral).
func (e *oirEmitter) frameLiteralFits(in *oir.Instr, ti *check.TypeInfo, c int64) bool {
	call, ok := in.Src.(*parse.CallExpr)
	if !ok || call.CtorTemplate || c <= 0 || len(in.T) != 1 {
		return false
	}
	if ti.Kind == check.TkSet || ti.Kind == check.TkCollection {
		// a Set or Map literal built in the block itself (inlineSetMapLiteral):
		// at most its capacity of entries, so the in-place adds never grow
		if int64(len(call.Args)) > ti.BoundedCap || len(call.TypeArgs) > 0 {
			return false
		}
		t := e.ti[in.T[0]]
		return t != nil && t.Kind == ti.Kind
	}
	if ti.Kind != check.TkSequence || int64(len(in.Args)) > c || len(in.Args) != len(call.Args) {
		return false
	}
	for _, a := range call.Args {
		if a.KeyExpr != nil || a.Name.Name != "" || a.From || a.Mutable {
			return false
		}
	}
	et := setElemType(ti)
	for _, a := range in.Args {
		if e.ti[a.V] == nil || e.llOf(et) == "" || e.countedTI(e.ti[a.V]) {
			return false
		}
	}
	return true
}

// frameLiteral writes a List literal straight into the block
// (inlineLiteral): its elements checked, no heap value built.
func (e *oirEmitter) frameLiteral(in *oir.Instr, fr *oirFrame) bool {
	l := e.l
	if !e.frameLiteralFits(in, fr.ti, fr.c) {
		return false
	}
	if fr.ti.Kind == check.TkSet || fr.ti.Kind == check.TkCollection {
		e.litBlock = fr.block
		defer func() { e.litBlock = "" }()
		e.construct(in)
		return true
	}
	et := setElemType(fr.ti)
	var cells []string
	for _, a := range in.Args {
		v := e.bindStore(a.V, e.load(a.V), et, e.llOf(et))
		cells = append(cells, slotEncode(l.b, v))
	}
	tag := listSlotTag(fr.ti)
	dbase := e.reg()
	e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", dbase, fr.block, inlineElemWord)
	for i, c := range cells {
		slotStore(e.emit, e.reg, slotAddr(e.emit, e.reg, dbase, fmt.Sprint(i), tag), c, tag)
	}
	e.emit("store i64 %d, ptr %s", len(cells), fr.block)
	return true
}

// frameInPlace reads a frame local's block for an operation that keeps
// nothing of it past itself: a subscript, an iteration (the iterator
// lives in the frame), a check, an operator, a read of the universe's
// count / contains / first / last / is_empty, or a parameter its callee
// only reads (paramReadOnly).
func (e *oirEmitter) frameInPlace(in *oir.Instr, k int) bool {
	if in.Class == oir.CUpdate && in.What == "store-element" && k == 0 {
		return true // `xs[i] = v` stores into the block (frameStore)
	}
	if in.Args[k].M == oir.Loan && e.frameLoanCall(in) {
		return true // lent to a user function: the slot holding the block (frameLoanBack)
	}
	if in.Args[k].M != oir.Val {
		return false
	}
	switch in.Class {
	case oir.CGet, oir.CCheck:
		return true
	case oir.CIter:
		return in.What == "iterator"
	case oir.CPrim:
		switch in.What {
		case "binary", "unary", "format", "exists", "concat", "attr:count", "attr:first", "attr:last", "attr:range":
			return true
		}
	case oir.CCall:
		call, ok := in.Src.(*parse.CallExpr)
		if !ok {
			return false
		}
		if e.collBuiltin(call) && inlineReadCalls[calleeNameOf(call)] {
			return true
		}
		if _, io := check.IoCallee(call, e.l.cr); io {
			return true // an Io write reads its String in place
		}
		if n := calleeNameOf(call); e.collBuiltin(call) && (n == "to_list" || n == "to_set" || n == "to_map") {
			return true // the counterpart: a copy of the block made by the operation
		}
		if op := e.queryStep(call); (op == "to_list" || op == "to_sequence") && k == 0 {
			return true // the method form's identity: a copy of the block made by the operation (queryOp)
		}
		if n := e.chanCall(call); (n == "send" || n == "try_send") && len(in.Pos) == 2 && in.Pos[1] == in.Args[k].V {
			if ct := e.ti[in.Pos[0]]; ct != nil && e.l.chanCellWidth(chanElemTI(ct)) > 0 {
				return true // a send to a channel of inline cells copies the block (chanCellOp)
			}
		}
		if n := calleeNameOf(call); e.collBuiltin(call) && frameUpdates[n] && len(in.Pos) > 0 && in.Pos[0] == in.Args[k].V {
			return true // a rebind update reads the block (frameUpdate), else copies it (op on the block)
		}
		sym := e.l.calleeSymOf(call)
		if sym == nil {
			return false
		}
		fd, ok := sym.Decl.(*parse.FunctionDecl)
		if !ok {
			return false
		}
		for i, p := range in.Pos {
			if p == in.Args[k].V && e.l.paramReadOnly(fd, i) {
				return true
			}
		}
	}
	return false
}

// frameEscapes gives each operand of in that reads a frame local outside
// the frame a heap copy of the block (inlineEscapeRead), read instead of
// the block; the copies of borrowed operands are dropped after in.
func (e *oirEmitter) frameEscapes(in *oir.Instr) (after func()) {
	if e.frame == nil || in.Op != oir.IOp {
		return func() {}
	}
	var dropped []int
	for k, a := range in.Args {
		fr := e.frame[a.V]
		if fr == nil || e.escape[a.V].reg != "" || e.frameInPlace(in, k) {
			continue
		}
		if e.escape == nil {
			e.escape = map[int]value{}
		}
		c := fr.clone(e.l)
		e.escape[a.V] = c
		if a.M == oir.Val {
			if e.escapeDrop == nil {
				e.escapeDrop = map[int]bool{}
			}
			e.escapeDrop[a.V] = true
			dropped = append(dropped, a.V)
		}
	}
	return func() {
		for _, v := range dropped {
			if e.escapeDrop[v] {
				e.drop(e.escape[v], e.frame[v].ti)
			}
			delete(e.escapeDrop, v)
		}
		for k := range e.escape {
			delete(e.escape, k)
		}
	}
}

// takeEscapeCopy hands the heap copy of the frame local v that the
// instruction borrows (frameEscapes) to the instruction's consumer: the
// copy is a fresh reference the frame drops after the instruction, so a
// consumer that keeps the value (an element slot) takes that reference
// instead of retaining its own and the copy's drop is cancelled (a move:
// the retain and the release cancel). Without it the slot's retain and
// the copy's release both name the copy's one register, which W3 reads
// as one reference released twice (findings #2290, #2296).
func (e *oirEmitter) takeEscapeCopy(v int, x value) bool {
	if !e.escapeDrop[v] || e.escape[v].reg != x.reg {
		return false
	}
	delete(e.escapeDrop, v)
	return true
}

// frameUpdate runs a rebind update `xs = op(xs, ...)` of a frame local
// in its block: an append within the capacity (RangeOverflow at it,
// R-17-BOUNDED-3), a clear; true when it did.
func (e *oirEmitter) frameUpdate(in *oir.Instr, xs int, op func(cur value, inPlace bool) value) bool {
	fr := e.frame[xs]
	if fr == nil {
		return false
	}
	e.frameUpdateIn(fr, in, op)
	return true
}

// frameUpdateIn runs the rebind update in on the block of fr.
func (e *oirEmitter) frameUpdateIn(fr *oirFrame, in *oir.Instr, op func(cur value, inPlace bool) value) {
	call, _ := in.Src.(*parse.CallExpr)
	name := ""
	if call != nil {
		name = calleeNameOf(call)
	}
	switch {
	case name == "append" && fr.ti.Kind == check.TkSequence:
		n := e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: n, Ty: "i64", Addr: fr.block})
		e.l.emitInlineFull(n, "sge", fr.c)
	case name == "clear":
	default:
		// any other update (a Set's add, a Map's put): the operation's
		// new value copied into the block, as the old path's general
		// copy (inlineAssign); the capacity checked by the copy
		r := op(value{reg: fr.block, ty: "ptr"}, false)
		fr.copyFrom(e.l, r.reg)
		e.drop(r, fr.ti)
		return
	}
	op(value{reg: fr.block, ty: "ptr"}, true)
}

// loanBlock reports a `mutable` parameter of a bounded collection type
// of non-holding parts: its slot may hold the caller's frame block (an
// inline local lent in place, inlineMutArg), whose count is the immortal
// one; every in-place update of it tests for that block first.
func (e *oirEmitter) loanBlock(xs int) bool {
	pi, ok := e.params[xs]
	if !ok || !e.f.Params[pi].Loan {
		return false
	}
	ti := e.ti[xs]
	return ti != nil && check.IsBounded(ti) && isCollKind(ti.Kind) && !e.l.collPartsHold(ti) &&
		inlineWords(ti) > 0 && inlineWords(ti) <= maxInlineCap
}

// immortal is the Store's immortal-count test of the value x (a frame
// block or static data).
func (e *oirEmitter) immortal(x value) string {
	e.l.ensureStoreHelpers()
	r := e.reg()
	e.emit("%s = call i1 @brava_store_immortal(ptr %s)", r, x.reg)
	return r
}

// loanAppend is `xs = append(xs, v)` of a `mutable` bounded List
// parameter (loanBlock), rebound right after (its capacity check, the
// drop of the old value and the move): the caller's frame block grows in
// place within its capacity (RangeOverflow at it, R-17-BOUNDED-3), a
// heap value takes a copy with the element, checked, replacing it.
func (e *oirEmitter) loanAppend(b *oir.Block, ii int, in *oir.Instr, xs int, lt *check.TypeInfo, slot string) bool {
	if !e.loanBlock(xs) {
		return false
	}
	t := in.T[0]
	bt, ok := e.loanRebind(b, ii, xs, t)
	if !ok {
		return false
	}
	l := e.l
	cur := e.load(xs)
	blkL, heapL, jn := l.b.FreshLabel("o.ap.block"), l.b.FreshLabel("o.ap.heap"), l.b.FreshLabel("o.ap.done")
	e.emit("br i1 %s, label %%%s, label %%%s", e.immortal(cur), blkL, heapL)
	l.b.StartBlock(blkL)
	c := inlineWords(lt)
	n := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: n, Ty: "i64", Addr: cur.reg})
	l.emitInlineFull(n, "sge", c)
	ep, n1 := e.reg(), e.reg()
	e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", ep, cur.reg, inlineElemWord)
	ltag := listSlotTag(lt)
	slotStore(e.emit, e.reg, slotAddr(e.emit, e.reg, ep, n, ltag), slot, ltag)
	e.emit("%s = add i64 %s, 1", n1, n)
	e.emit("store i64 %s, ptr %s", n1, cur.reg)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(heapL)
	r := e.reg()
	l.emitRTCallAssign(r, "ptr @brava_rt_seq_append_persistent(ptr %s, i64 %s)", cur.reg, slot)
	e.loanCheck(value{reg: r, ty: "ptr"}, bt, lt)
	e.store(t, value{reg: r, ty: "ptr"})
	e.dropReplaced(cur, lt, xs)
	e.store(xs, value{reg: r, ty: "ptr"})
	e.emit("store ptr null, ptr %s", e.slot[t]) // moved into xs
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
	return true
}

// frameAppend is `xs = append(xs, v)` of a frame local, with or without
// the result's capacity check between (R-17-BOUNDED-3): the element
// stored in the block's next slot and the length raised, RangeOverflow
// at a full block; no copy of the value (R-17-BOUNDED-2).
func (e *oirEmitter) frameAppend(b *oir.Block, ii int, in *oir.Instr, xs int, lt *check.TypeInfo, slot string) bool {
	fr := e.frame[xs]
	if fr == nil || fr.ti.Kind != check.TkSequence {
		return false
	}
	if _, ok := e.loanRebind(b, ii, xs, in.T[0]); !ok {
		return false
	}
	n, ep, n1 := e.reg(), e.reg(), e.reg()
	e.emit("%s = load i64, ptr %s", n, fr.block)
	e.l.emitInlineFull(n, "sge", fr.c)
	e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", ep, fr.block, inlineElemWord)
	ltag := listSlotTag(fr.ti)
	slotStore(e.emit, e.reg, slotAddr(e.emit, e.reg, ep, n, ltag), slot, ltag)
	e.emit("%s = add i64 %s, 1", n1, n)
	e.emit("store i64 %s, ptr %s", n1, fr.block)
	return true
}

// loanRebind finds the rebinding of the loan parameter xs to the result
// t of instruction ii (`xs = op(xs, …)`): t's capacity check, if any,
// the drop of xs's old value and the move, past the drops of other
// temporaries; it marks them emitted and gives the check's bounded type
// (nil without one). False when the shape differs.
func (e *oirEmitter) loanRebind(b *oir.Block, ii, xs, t int) (*check.TypeInfo, bool) {
	var chk, drop, mv *oir.Instr
	for _, x := range b.Instrs[ii+1:] {
		if x.Op == oir.IOp && x.Class == oir.CCheck && x.What == "bounded" && len(x.Args) == 1 && x.Args[0].V == t && chk == nil {
			chk = x
			continue
		}
		if x.Op == oir.IDrop && len(x.Args) == 1 && x.Args[0].V != t {
			if x.Args[0].V == xs {
				if drop != nil {
					return nil, false
				}
				drop = x
			}
			continue
		}
		if drop != nil && x.Op == oir.IMove && x.T[0] == xs && x.Args[0].V == t {
			mv = x
		}
		break
	}
	if drop == nil || mv == nil {
		return nil, false
	}
	var bt *check.TypeInfo
	if chk != nil {
		x, ok := chk.Src.(parse.Expr)
		if !ok {
			return nil, false
		}
		if bt = e.l.cr.BoundedChecks[x]; bt == nil {
			return nil, false
		}
		e.skip[chk] = true
	}
	e.skip[drop], e.skip[mv] = true, true
	return bt, true
}

// frameLoanBack copies back, after a call lending the frame local v
// (`mutable xs`), a heap value the callee left in its slot instead of
// the block (flushInlineMut): the value copied into the block (its
// capacity checked) and dropped, the slot pointing at the block again.
func (e *oirEmitter) frameLoanBack(v int) {
	fr := e.frame[v]
	l := e.l
	cur := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: cur, Ty: "ptr", Addr: e.slot[v]})
	same := e.reg()
	e.emit("%s = icmp eq ptr %s, %s", same, cur, fr.block)
	back, done := l.b.FreshLabel("o.loan.back"), l.b.FreshLabel("o.loan.done")
	e.emit("br i1 %s, label %%%s, label %%%s", same, done, back)
	l.b.StartBlock(back)
	fr.copyFrom(l, cur)
	e.drop(value{reg: cur, ty: "ptr"}, fr.ti)
	e.emit("store ptr %s, ptr %s", fr.block, e.slot[v])
	e.emit("br label %%%s", done)
	l.b.StartBlock(done)
}

// tupCall calls the tuple result-slot variant (finding #847,
// tupDestructure) of fd, whose results are destructured into variables
// at least one of which is a frame local of a bounded position: the
// caller's buffer of one word per result, a bounded position's cell
// holding the block the callee writes the result into (the frame
// local's own, when no argument reads it; else a frame block of its own,
// whose heap copy the result is), every other position's cell receiving
// its value (a scalar). Neither the results nor a bounded one take the
// heap (R-14-NOALLOC-3). False (nothing emitted) for any other shape.
func (e *oirEmitter) tupCall(b *oir.Block, ii int, in *oir.Instr, call *parse.CallExpr, fd *parse.FunctionDecl, sym *check.Symbol, ent funcEntry, pos []int) bool {
	l := e.l
	if sym == nil || sym.Type == nil || len(sym.Type.Returns) != len(in.T) || mentionsTypeParamFn(sym.Type) {
		return false
	}
	for _, a := range call.Args {
		if a.Mutable || a.From || a.Name.Name != "" {
			return false
		}
	}
	rts := sym.Type.Returns
	// the moves right after the call binding its results
	dest := map[int]*oir.Instr{}
	for _, x := range b.Instrs[ii+1:] {
		if (x.Op != oir.IMove && x.Op != oir.ICopy) || len(x.Args) != 1 {
			break
		}
		for i, t := range in.T {
			if x.Args[0].V == t && x.Op == oir.IMove && e.frame[x.T[0]] != nil {
				dest[i] = x
			}
		}
	}
	read := map[int]bool{}
	for _, a := range in.Args {
		read[a.V] = true
	}
	any := false
	for i, rt := range rts {
		t := in.T[i]
		if l.inlineResultType(rt) {
			if mv := dest[i]; mv != nil {
				fr := e.frame[mv.T[0]]
				if fr.c < rt.BoundedCap || read[mv.T[0]] || e.uses(t) != 1 {
					delete(dest, i)
				} else {
					any = true
				}
			}
			continue
		}
		switch ll := e.ll[t]; {
		case ll == "i64", ll == "i1", ll == "i8", ll == "i32", ll == "double":
		case !resultWord(ll) && ll == resultLLVM(rt):
			// a result wider than a word: its image in its cells
			// (tupCellOffsets, finding #1120)
		default:
			return false // a counted result in a word cell: not carried
		}
		if e.countedTI(e.ti[t]) {
			return false
		}
	}
	if !any {
		return false
	}
	n := len(rts)
	offs, cellsN := tupCellOffsets(rts)
	buf := l.lyAlloca(fmt.Sprintf("[%d x i64]", cellsN))
	blocks := make([]string, n)
	for i, rt := range rts {
		if !l.inlineResultType(rt) {
			continue
		}
		if mv := dest[i]; mv != nil {
			blocks[i] = e.frame[mv.T[0]].block
			e.skip[mv] = true
		} else {
			blocks[i] = l.emitInlineHeader(l.lyAlloca(inlineBlockType(rt.BoundedCap)), rt.BoundedCap, listSlotTag(rt))
		}
		cp := e.reg()
		e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", cp, buf, offs[i])
		e.emit("store ptr %s, ptr %s", blocks[i], cp)
	}
	e.sretBlock = buf
	e.emitCall(in, call, fd, sym.Type.Params, returnType(l.cr, fd), ent.mangled, sym, pos)
	for i, rt := range rts {
		t := in.T[i]
		if l.inlineResultType(rt) {
			if dest[i] == nil {
				e.store(t, value{reg: l.emitCollCloneTI(value{reg: blocks[i], ty: "ptr"}, rt).reg, ty: "ptr"})
			}
			continue
		}
		cp, raw := e.reg(), e.reg()
		e.emit("%s = getelementptr "+pInb+" i64, ptr %s, i64 %d", cp, buf, offs[i])
		if ll := e.ll[t]; !resultWord(ll) {
			e.l.b.EmitLoad(ir.Load{Dst: raw, Ty: ll, Addr: cp, Align: pAl8})
			e.store(t, value{reg: raw, ty: ll})
			continue
		}
		e.l.b.EmitLoad(ir.Load{Dst: raw, Ty: "i64", Addr: cp})
		e.store(t, slotDecode(l.b, raw, e.ll[t]))
	}
	return true
}

// frameLoanCall reports a call of a user function with a body that a
// frame local may be lent to (`mutable xs`): the callee's parameter is
// the loan slot, which holds the block (loanBlock), copied back after
// the call when the callee replaced it (frameLoanBack).
func (e *oirEmitter) frameLoanCall(in *oir.Instr) bool {
	if in.Op != oir.IOp || in.Class != oir.CCall {
		return false
	}
	call, ok := in.Src.(*parse.CallExpr)
	if !ok {
		return false
	}
	fd := e.l.calleeDecl(call)
	return fd != nil && hasBody(fd) && !fd.IsExternal
}

// inlineFieldInPlace reports a read t of an inline field (the get
// instruction in of the block being emitted) whose block serves t's
// uses in place, no heap copy made (the old path's in-place reads,
// inlineSlotRead): every later use of t up to its drop is a read (Val),
// the object o is neither redefined, consumed nor lent meanwhile. The
// object outlives t's uses: when o's drop comes first it is sunk past
// them (after t's drop, or after the iterator t feeds); an iterator over
// t holds a reference to o until the iterator is dropped (iterHold), as
// the loop reads the block after t's drop. Longjmp panics run no drops,
// so only the normal path sees the order.
func (e *oirEmitter) inlineFieldInPlace(in *oir.Instr) bool {
	b := e.curBlock
	if b == nil || len(in.T) != 1 || len(in.Args) == 0 {
		return false
	}
	ii := e.instrIndex(in)
	if ii < 0 {
		return false
	}
	t, o := in.T[0], in.Args[0].V
	if e.linear[o] || e.ll[o] != "ptr" {
		return false
	}
	var dropO, dropT, iterI *oir.Instr
	for _, y := range b.Instrs[ii+1:] {
		if e.skip[y] {
			continue
		}
		if y.Op == oir.IDrop && y.Args[0].V == o && dropO == nil {
			dropO = y
			continue
		}
		if y.Op == oir.IDrop && y.Args[0].V == t {
			dropT = y
			break
		}
		for _, d := range y.T {
			if d == t || d == o {
				return false
			}
		}
		for _, a := range y.Args {
			if (a.V == t || a.V == o) && a.M != oir.Val {
				return false
			}
			if a.V == o && dropO != nil {
				return false
			}
		}
		if y.Op == oir.IOp && y.Class == oir.CIter && y.What == "iterator" && len(y.Args) == 1 && y.Args[0].V == t {
			if iterI != nil || e.iter[y.T[0]] == nil || !e.iter[y.T[0]].list {
				return false
			}
			iterI = y
		}
	}
	if dropT == nil {
		return false
	}
	if dropO != nil {
		// the object's drop sunk past the uses: after the iterator that
		// takes its hold, else after t's drop
		at := dropT
		if iterI != nil {
			at = iterI
		}
		if e.sinkDrop[at] != nil {
			return false
		}
		if e.l.p6() {
			// panics by return run each edge's landing drops: a raise
			// between o's drop's place and its sunk place owes that drop
			// too (#1165), so each raising instruction there drops o on
			// its own edge first (p6Own), as the OIR's landing would have
			span, in := []*oir.Instr{}, false
			for _, y := range b.Instrs[ii+1:] {
				if y == dropO {
					in = true
					continue
				}
				if in && y.Raise {
					if e.sinkOwn[y] != nil {
						return false
					}
					span = append(span, y)
				}
				if y == at {
					break
				}
			}
			if e.sinkOwn == nil {
				e.sinkOwn = map[*oir.Instr]*oir.Instr{}
			}
			for _, y := range span {
				e.sinkOwn[y] = dropO
			}
		}
		if e.sinkDrop == nil {
			e.sinkDrop = map[*oir.Instr]*oir.Instr{}
		}
		e.sinkDrop[at] = dropO
		e.skip[dropO] = true
	}
	// Commit the borrow only after the drop can be placed on every path.
	// An owned fallback clones the field and still owes its normal drop.
	e.borrowed[t] = true
	delete(e.counted, e.slot[t])
	if iterI != nil {
		if e.iterHold == nil {
			e.iterHold = map[int]int{}
		}
		e.iterHold[iterI.T[0]] = o
		// the iterator walks the block in place: a borrow (no count on
		// the block, which is the object's storage, not a heap value)
		e.borrowed[iterI.T[0]] = true
		delete(e.counted, e.slot[iterI.T[0]])
		if e.holdSlot == nil {
			e.holdSlot = map[int]string{}
		}
		slot := e.l.lyAlloca("ptr")
		e.holdSlot[iterI.T[0]] = slot
		e.counted[slot] = true
	}
	return true
}

// frameStore is `xs[i] = v` of a frame local: the element stored in the
// block in place (storeAt), its index checked; the builder's rebinding
// move of the result into xs is the block itself.
func (e *oirEmitter) frameStore(b *oir.Block, ii int, in *oir.Instr) bool {
	l := e.l
	base := in.Args[0].V
	fr := e.frame[base]
	if fr == nil {
		return false
	}
	mv := e.moveAfter(b, ii, in.T[0], base)
	if mv == nil {
		e.refuse("frame-store-element-unbound")
	}
	e.skip[mv] = true
	kv, vv := in.Args[1].V, in.Args[2].V
	et := setElemType(fr.ti)
	k := e.fit(e.load(kv), e.ti[kv], integralTI, "i64")
	vsrc := e.load(vv)
	v := e.bindStore(vv, vsrc, et, e.llOf(et))
	l.storeAt(storeLevel{coll: value{reg: fr.block, ty: "ptr"}, key: k, ti: fr.ti, known: true}, v, true, false)
	return true
}

// frameUpdates are the rebind updates `xs = op(xs, ...)` whose operation
// reads its collection operand without keeping it (frameUpdate; a copy
// made from the block when the result goes elsewhere).
var frameUpdates = map[string]bool{"append": true, "clear": true, "add": true, "put": true}

// inlineFieldLits finds the List, Set and Map literals whose only use is
// the value of an inline field (finding #839 / #847 / #861) of the group
// or class construction right after them (constants between): the
// construction writes such a literal straight into the field's block,
// as the old path's inlineFieldAssignExpr does, so no heap value is
// built (R-14-NOALLOC-3). The literal's instruction is not emitted where
// it stands (its operands are constants or variables no instruction in
// between defines).
func (e *oirEmitter) inlineFieldLits() {
	for bi, b := range e.f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for ii, in := range b.Instrs {
			if in.Op != oir.IOp || in.Class != oir.CNew || in.What != "construct" || len(in.T) != 1 {
				continue
			}
			t := in.T[0]
			if ti := e.ti[t]; ti == nil || !isCollKind(ti.Kind) || e.uses(t) != 1 {
				continue
			}
			args := map[int]bool{}
			for _, a := range in.Args {
				args[a.V] = true
			}
			pure := true // only constants between (a literal that may panic is not moved past anything else)
			for j := ii + 1; j < len(b.Instrs); j++ {
				x := b.Instrs[j]
				if x.Op == oir.IConst {
					continue
				}
				usesT := false
				for _, a := range x.Args {
					usesT = usesT || a.V == t
				}
				if usesT && x.Op == oir.IOp && len(x.T) == 1 && ((x.Class == oir.CNew && x.What == "construct") ||
					(x.Class == oir.CUpdate && x.What == "copy-with-changes")) {
					for k, a := range x.Args {
						if a.V != t || a.M != oir.Consume {
							continue
						}
						if fti, c := e.inlineFieldArg(x, k); fti != nil && e.frameLiteralFits(in, fti, c) && (pure || !e.literalMayPanic(in, fti)) {
							if e.fieldLit == nil {
								e.fieldLit = map[int]*oir.Instr{}
							}
							e.fieldLit[t] = in
							e.skip[in] = true
						}
					}
					break
				}
				// another instruction between: one that defines none of
				// the literal's operands and ends no block
				clash := usesT || (x.Op == oir.IDrop && args[x.Args[0].V])
				for _, d := range x.T {
					clash = clash || args[d]
				}
				if clash || x.Op == oir.IDrop {
					break
				}
				pure = false
			}
		}
	}
}

// literalMayPanic reports a literal for a block of type ti whose
// building may panic: a Map's repeated key (DuplicateKey), an element
// checked against a narrower element type.
func (e *oirEmitter) literalMayPanic(in *oir.Instr, ti *check.TypeInfo) bool {
	if ti.Kind == check.TkCollection {
		return true
	}
	et := setElemType(ti)
	for _, a := range in.Args {
		if e.ti[a.V] != et {
			return true
		}
	}
	return false
}

// inlineFieldArg is the type and inline code of the field operand k of
// the group or class construction x gives, when that field is stored
// inline (nil otherwise).
func (e *oirEmitter) inlineFieldArg(x *oir.Instr, k int) (*check.TypeInfo, int64) {
	call, ok := x.Src.(*parse.CallExpr)
	ti := e.ti[x.T[0]]
	if ok && ti != nil && ti.Kind == check.TkUnion && x.Class == oir.CNew && !call.CtorTemplate &&
		len(x.Args) == len(call.Args) && k < len(call.Args) {
		// a variant's payload field (finding #852 (d))
		vl, ok := e.l.unionVariantLayout(ti, calleeNameOf(call))
		if !ok {
			return nil, 0
		}
		j, ok := vl.payloadIndex(call, k)
		if !ok || vl.inlineCap(j) <= 0 || j >= len(vl.fieldTypeInfos) || vl.fieldTypeInfos[j] == nil {
			return nil, 0
		}
		return vl.fieldTypeInfos[j], vl.inlineCap(j)
	}
	if !ok || ti == nil || (ti.Kind != check.TkGroup && ti.Kind != check.TkClass) ||
		len(x.Args) != len(call.Args) || k >= len(call.Args) || call.Args[k].From {
		return nil, 0
	}
	gl, ok := e.l.layoutForTypeInfo(ti)
	if !ok {
		return nil, 0
	}
	j, found := gl.fieldIndex(call.Args[k].Name.Name)
	if !found || gl.inlineCap(j) <= 0 {
		return nil, 0
	}
	fti := e.fieldTI(ti, gl.fieldNames[j])
	if fti == nil || !check.IsBounded(fti) {
		return nil, 0
	}
	return fti, gl.inlineCap(j)
}

// payloadIndex is the payload field (0-based) argument k of the variant
// construction call names, by name or by position.
func (vl variantLayout) payloadIndex(call *parse.CallExpr, k int) (int, bool) {
	fname := call.Args[k].Name.Name
	if fname == "" {
		if k >= len(vl.fieldNames) {
			return 0, false
		}
		fname = vl.fieldNames[k]
	}
	return vl.fieldPos(fname)
}

// captureReadOnly reports a nested function fd whose every use of the
// captured frame local sym reads it in place (paramReadOnly's uses: a
// subscript, an iteration, the universe's count / contains / first /
// last / is_empty), so its block serves the reads.
func (e *oirEmitter) captureReadOnly(fd *parse.FunctionDecl, sym *check.Symbol) bool {
	l := e.l
	isCap := func(x parse.Expr) bool {
		id, ok := x.(*parse.IdentExpr)
		return ok && l.cr.Refs[id] == sym
	}
	allowed := map[parse.Expr]bool{}
	ok := true
	parse.Walk(fd, func(n parse.Node) {
		switch x := n.(type) {
		case *parse.NestedFuncStmt, *parse.SpawnStmt:
			if x != parse.Node(fd) {
				parse.Walk(x, func(m parse.Node) {
					if ex, isE := m.(parse.Expr); isE && isCap(ex) {
						ok = false
					}
				})
			}
		case *parse.CallExpr:
			if inlineReadCalls[calleeIdent(x)] && len(x.Args) > 0 && !x.Args[0].Mutable && !x.Args[0].From && isCap(x.Args[0].Value) {
				allowed[x.Args[0].Value] = true
			}
		case *parse.IndexExpr:
			if x.Via == "" && isCap(x.Array) {
				allowed[x.Array] = true
			}
		case *parse.ForStmt:
			if isCap(x.Iter) {
				allowed[x.Iter] = true
			}
		}
	})
	parse.Walk(fd, func(n parse.Node) {
		if ex, isE := n.(parse.Expr); isE && isCap(ex) && !allowed[ex] {
			ok = false
		}
		if id, isID := n.(*parse.IdentExpr); isID && id.Name.Name == sym.Name && l.cr.Refs[id] == nil {
			ok = false
		}
	})
	return ok
}

// loanCheck is the capacity check of a loan rebind's new heap value r
// (loanRebind's check instruction, emitted inside the update): before r
// is stored, so under panics by return its raise first drops r, which
// nothing else holds yet (p6Own; #1165), then takes the update's edge,
// whose landing knows the state before the update.
func (e *oirEmitter) loanCheck(r value, bt, ti *check.TypeInfo) {
	if bt == nil {
		return
	}
	e.p6Own(func() { e.drop(r, ti) })
	e.l.emitBoundedCheck(r, bt)
	e.p6OwnEnd()
}
