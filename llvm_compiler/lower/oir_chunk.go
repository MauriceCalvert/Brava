package lower

import (
	"bravac/check"
	"bravac/lower/ir"
	"bravac/oir"
)

// The chunked preemption point of the loop pass (oir/loops_apply.go; loop
// rules section 3, finding #2331). In a unit that starts tasks, the fast copy
// of a versioned loop reads the thread's budget b at the start of a chunk and
// runs len = min(max(min(b, K), 1), iterations left) iterations; after the
// chunk's tests have passed it charges the chunk: b - len is stored and the
// scheduler is entered when that is 0 or less. The scheduler is therefore
// entered after the same iteration as with a point on every back edge, with
// the same budget, and a kill is delivered at the same iteration.
//
//	prim:budget-load        the budget at the start of a chunk
//	iter:chunk it b         chooses the chunk (found: an iteration is left; len)
//	iter:next (Chunk)       a step that ends at the chunk's end
//	prim:preempt-charge b len   the charge; raises as a preemption point does
//	iter:resume orig fast   the replay's iterator, at the failed chunk's start

// chunkCap is K of section 3: the longest chunk. The runtime's budget never
// exceeds 1000, so the cap does not bind there.
const chunkCap = 1024

// typeChunkOp types the loop pass's chunk ops and reports that in is one.
func (e *oirEmitter) typeChunkOp(in *oir.Instr, set func(int, *check.TypeInfo)) bool {
	switch in.What {
	case "chunk":
		if len(in.T) != 2 {
			e.refuse("chunk-arity")
		}
		set(in.T[0], boolTI)
		set(in.T[1], wordTI)
	case "budget-load":
		set(in.T[0], wordTI)
	case "resume", "preempt-charge":
	default:
		return false
	}
	return true
}

// chunkOp emits the chunk ops (iterOp's default).
func (e *oirEmitter) chunkOp(in *oir.Instr) {
	switch in.What {
	case "chunk":
		e.iterChunk(in, e.iter[in.Args[0].V])
	case "resume":
		e.iterResume(in, e.iter[in.Args[0].V], e.iter[in.Args[1].V])
	case "budget-load":
		e.l.budgetLoad(e, in.T[0])
	case "preempt-charge":
		e.l.preemptCharge(e.load(in.Args[0].V).reg, e.load(in.Args[1].V).reg)
	default:
		e.refuse("iter-%s", in.What)
	}
}

// nextRangeStep is a step of a range loop: inside a chunk, or of the loop as built.
func (e *oirEmitter) nextRangeStep(in *oir.Instr, it *oirIter) {
	if in.Chunk {
		e.nextRangeChunk(in, it)
		return
	}
	e.nextRange(in, it)
}

// listLimit is the position a step of a List walk stays below: the chunk's
// end (iterChunk), else the walk's length.
func (e *oirEmitter) listLimit(in *oir.Instr, it *oirIter, xs value, hoist bool) string {
	if !in.Chunk && !hoist {
		return e.l.seqWord(xs.reg, 0, "i64")
	}
	n := e.reg()
	addr := it.hi
	if in.Chunk {
		addr = it.cur + ".ce"
	}
	e.l.b.EmitLoad(ir.Load{Dst: n, Ty: "i64", Addr: addr})
	return n
}

// allocIter gives an iterator its cursor slot, and the slots of a chunked one.
func (e *oirEmitter) allocIter(v int, it *oirIter, w string) {
	e.emit("%s = alloca %s", it.cur, w)
	e.allocChunk(v, it, w)
}

// chunkIter reports an iterator variable a chunk op chooses chunks of.
func (e *oirEmitter) chunkIter(v int) bool {
	for _, b := range e.f.Blocks {
		for _, in := range b.Instrs {
			if in.Op == oir.IOp && in.Class == oir.CIter && in.What == "chunk" && len(in.Args) > 0 && in.Args[0].V == v {
				return true
			}
		}
	}
	return false
}

// allocChunk gives a chunked iterator its slots: the chunk's last position
// (ce; for a List the end, exclusive), whether the chunk has an iteration
// left (cmore, a range), and the chunk's first position (cs).
func (e *oirEmitter) allocChunk(v int, it *oirIter, w string) {
	if !e.chunkIter(v) {
		return
	}
	e.emit("%s.ce = alloca %s", it.cur, w)
	e.emit("%s.cs = alloca %s", it.cur, w)
	if !it.list {
		e.emit("%s.cmore = alloca i1", it.cur)
	}
}

// nextChunkOK: the iterator has a chunk form (a unit-step range over the
// word, or a List walk).
func (e *oirEmitter) nextChunkOK(it *oirIter) bool {
	if it == nil || it.lazy || it.mapKV || it.pack != nil || it.cls || it.stream != "" {
		return false
	}
	return it.list || (!it.hasStep && it.runs == nil && e.iterW(it) == "i64")
}

// iterChunk is `found, len = iter:chunk it b`.
func (e *oirEmitter) iterChunk(in *oir.Instr, it *oirIter) {
	if !e.nextChunkOK(it) || len(in.T) != 2 || len(in.Args) != 2 {
		e.refuse("chunk-iterator-form")
	}
	W := e.iterW(it)
	b := e.load(in.Args[1].V).reg
	cur := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: cur, Ty: W, Addr: it.cur})
	// len1 = smax(smin(b, K), 1)
	lt, l0, gt, l1 := e.reg(), e.reg(), e.reg(), e.reg()
	e.emit("%s = icmp slt i64 %s, %d", lt, b, chunkCap)
	e.emit("%s = select i1 %s, i64 %s, i64 %d", l0, lt, b, chunkCap)
	e.emit("%s = icmp sgt i64 %s, 1", gt, l0)
	e.emit("%s = select i1 %s, i64 %s, i64 1", l1, gt, l0)
	var found, ln string
	if it.list {
		// positions cur .. ce-1 of the walk's length n
		if !e.hoistListWords(it, in.Args[0].V) {
			e.refuse("chunk-list-words")
		}
		n, rem, c, ce := e.reg(), e.reg(), e.reg(), e.reg()
		found, ln = e.reg(), e.reg()
		e.l.b.EmitLoad(ir.Load{Dst: n, Ty: "i64", Addr: it.hi})
		e.emit("%s = icmp slt i64 %s, %s", found, cur, n)
		e.emit("%s = sub i64 %s, %s", rem, n, cur)
		e.emit("%s = icmp ult i64 %s, %s", c, l1, rem)
		e.emit("%s = select i1 %s, i64 %s, i64 %s", ln, c, l1, rem)
		e.emit("%s = add i64 %s, %s", ce, cur, ln)
		e.emit("store i64 %s, ptr %s.ce", ce, it.cur)
	} else {
		// values cur .. ce of the range's last value hi: ce = cur + umin(len-1, hi-cur)
		more, hi, m1, d, c, st, ce := e.reg(), e.reg(), e.reg(), e.reg(), e.reg(), e.reg(), e.reg()
		ln = e.reg()
		found = more
		e.l.b.EmitLoad(ir.Load{Dst: more, Ty: "i1", Addr: it.cur + ".more"})
		e.l.b.EmitLoad(ir.Load{Dst: hi, Ty: W, Addr: it.hi})
		e.emit("%s = sub i64 %s, 1", m1, l1)
		e.emit("%s = sub %s %s, %s", d, W, hi, cur)
		e.emit("%s = icmp ult i64 %s, %s", c, m1, d)
		e.emit("%s = select i1 %s, i64 %s, i64 %s", st, c, m1, d)
		e.emit("%s = add %s %s, %s", ce, W, cur, st)
		e.emit("%s = add i64 %s, 1", ln, st)
		e.emit("store %s %s, ptr %s.ce", W, ce, it.cur)
		e.emit("store i1 %s, ptr %s.cmore", more, it.cur)
	}
	e.emit("store %s %s, ptr %s.cs", W, cur, it.cur)
	e.store(in.T[0], value{reg: found, ty: "i1"})
	e.store(in.T[1], value{reg: ln, ty: "i64"})
}

// iterResume is `iter:resume orig fast`: the original iterator is positioned
// at the first iteration of the chunk the fast iterator was running.
func (e *oirEmitter) iterResume(in *oir.Instr, orig, fast *oirIter) {
	if orig == nil || fast == nil || orig.list != fast.list || !e.nextChunkOK(fast) {
		e.refuse("chunk-resume-form")
	}
	W := e.iterW(fast)
	cs := e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: cs, Ty: W, Addr: fast.cur + ".cs"})
	e.emit("store %s %s, ptr %s", W, cs, orig.cur)
	if !orig.list {
		e.emit("store i1 true, ptr %s.more", orig.cur)
	}
}

// nextRangeChunk is a step of a unit-step range loop inside a chunk: the
// cursor's value, then the cursor moves on; at the chunk's last value the
// chunk ends (cmore false) and the range goes on after it unless that value
// was the range's last (more).
func (e *oirEmitter) nextRangeChunk(in *oir.Instr, it *oirIter) {
	l := e.l
	found, elem := in.T[0], in.T[1]
	W := e.iterW(it)
	cur, cm := e.reg(), e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: cur, Ty: W, Addr: it.cur})
	e.l.b.EmitLoad(ir.Load{Dst: cm, Ty: "i1", Addr: it.cur + ".cmore"})
	e.store(found, value{reg: cm, ty: "i1"})
	cv := value{reg: cur, ty: W}
	if ll := e.ll[elem]; W == "i64" && ll != "i64" && isIntType(ll) && ll != "i128" {
		cv = value{reg: coerce(l.b, cv, ll), ty: ll}
	}
	e.store(elem, cv)
	stepL, jn := l.b.FreshLabel("o.cstep"), l.b.FreshLabel("o.cstepped")
	e.emit("br i1 %s, label %%%s, label %%%s", cm, stepL, jn)
	l.b.StartBlock(stepL)
	ce, last := e.reg(), e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: ce, Ty: W, Addr: it.cur + ".ce"})
	e.emit("%s = icmp eq %s %s, %s", last, W, cur, ce)
	endL, nextL := l.b.FreshLabel("o.cend"), l.b.FreshLabel("o.cnext")
	e.emit("br i1 %s, label %%%s, label %%%s", last, endL, nextL)
	l.b.StartBlock(endL)
	// the chunk is over: more is false when this value was the range's last
	hi, atHi, nm, nx := e.reg(), e.reg(), e.reg(), e.reg()
	e.l.b.EmitLoad(ir.Load{Dst: hi, Ty: W, Addr: it.hi})
	e.emit("%s = icmp eq %s %s, %s", atHi, W, cur, hi)
	e.emit("%s = xor i1 %s, true", nm, atHi)
	e.emit("store i1 %s, ptr %s.more", nm, it.cur)
	e.emit("%s = add %s %s, 1", nx, W, cur) // (read only while more)
	e.emit("store %s %s, ptr %s", W, nx, it.cur)
	e.emit("store i1 false, ptr %s.cmore", it.cur)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(nextL)
	nx2 := e.reg()
	e.emit("%s = add %s %s %s, 1", nx2, e.counterFlags(it, in.Args[0].V), W, cur)
	e.emit("store %s %s, ptr %s", W, nx2, it.cur)
	e.emit("br label %%%s", jn)
	l.b.StartBlock(jn)
}

// budgetLoad is `b = prim:budget-load`.
func (l *lowerer) budgetLoad(e *oirEmitter, dst int) {
	l.declareBudget()
	b := l.b.FreshReg()
	l.b.EmitLoad(ir.Load{Dst: b, Ty: "i64", Addr: "@brava_sched_budget"})
	e.store(dst, value{reg: b, ty: "i64"})
}

func (l *lowerer) declareBudget() {
	if !l.declaredExterns["@brava_sched_budget"] {
		l.declaredExterns["@brava_sched_budget"] = true
		l.b.Mod.AddGlobal("@brava_sched_budget = external thread_local global i64")
	}
}

// preemptCharge is `prim:preempt-charge b len`: the chunk's iterations are
// charged to the budget b it began with, and the scheduler is entered when
// the budget is spent (preemptPoint does the same for one iteration).
func (l *lowerer) preemptCharge(b, n string) {
	if !l.usesTasks || l.inRuntimeBody() {
		panic("preempt-charge outside a unit that starts tasks")
	}
	l.declareBudget()
	b1 := l.b.FreshReg()
	l.b.Emit("%s = sub i64 %s, %s", b1, b, n)
	l.b.Emit("store i64 %s, ptr @brava_sched_budget", b1)
	out := l.b.FreshReg()
	l.b.Emit("%s = icmp sle i64 %s, 0", out, b1)
	yieldL := l.b.FreshLabel("preempt")
	goL := l.b.FreshLabel("preempt_go")
	l.b.Emit("br i1 %s, label %%%s, label %%%s", out, yieldL, goL)
	l.b.StartBlock(yieldL)
	l.emitRTCall("void @brava_rt_sched_preempt()")
	l.b.Emit("br label %%%s", goL)
	l.b.StartBlock(goL)
}
