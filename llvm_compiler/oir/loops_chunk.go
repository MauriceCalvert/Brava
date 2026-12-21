package oir

import "bravac/parse"

// The chunked preemption point of a versioned loop in a unit that starts
// tasks (section 3 of docs/implement/loop_rules_spec.md, finding #2331). The
// fast copy of apply, instead of one point per iteration, runs the loop in
// chunks:
//
//	P_fast: it' = iter:iterator src
//	CH:     [snapshots of W(L)]                     the chunk's start
//	        b = iter:budget-load                    the thread's budget
//	        found, len = iter:chunk it' b           min(max(min(b, K), 1), left)
//	        cbr found H' Exit
//	H':     found, x = iter:next (Chunk) it'        ends at the chunk's last
//	        cbr found B' D
//	B' ...  the fast body (no point of its own)
//	D:      the post-tests of the chunk             fail: R
//	PC:     iter:preempt-charge b len (Raise)       b - len; poll when <= 0
//	        goto CH
//	R:      restore W(L) from the chunk-start snapshot; iter:resume orig it';
//	        goto the loop as built (its own point on every back edge)
//
// The scheduler is entered after exactly the iteration a point on every back
// edge enters it, and the replay of a failed chunk starts at that chunk, which
// has charged nothing (5.2). Which ops are iterator ops: they take the
// iterator and share its slots in the emitter (lower/oir_chunk.go).

// chunkBlocks makes the chunk's start block CH and its charge block PC, and
// returns CH (-1 when the loop is not chunked) with the target the loop's
// decision blocks go to when its chunk is sound: PC, or the loop's exit.
func (p *loopPlan) chunkBlocks(nb func(string, *Block) int, rawVar func(string) int) (chb, exit int) {
	if !p.chunk {
		return -1, p.lp.Exit
	}
	fn, lp := p.fn, p.lp
	pt := p.preemptOf()
	budget, length := rawVar("budget"), rawVar("chunk")
	chb = nb("lr.chunk", fn.Blocks[p.pre])
	pcb := nb("lr.charge", fn.Blocks[lp.Cont])
	charge := &Instr{Op: IOp, Class: CIter, What: "preempt-charge", Args: []Arg{{budget, Val}, {length, Val}},
		Raise: true, PV: pt.PV, PB: pt.PB, Src: pt.Src, Inline: pt.Inline, ScopeCopy: pt.ScopeCopy}
	fn.Blocks[pcb].Instrs = []*Instr{charge}
	fn.Blocks[pcb].Term = Term{Tag: TGoto, To: []int{chb}, Src: lp.Src}
	p.chunkVars = [2]int{budget, length}
	return chb, pcb
}

// snapshotBlock is where the snapshots of the scalars the loop writes go:
// the fast copy's entry, or in a chunked loop the start of every chunk (a
// failed chunk restores its own start, the earlier chunks having been charged).
func (p *loopPlan) snapshotBlock(entry *Block, chb int) *Block {
	if chb < 0 {
		return entry
	}
	return p.fn.Blocks[chb]
}

// chunkEntry fills CH once the fast iterator exists: the budget, the chunk,
// and the resume of the replay's iterator in the restore block.
func (p *loopPlan) chunkEntry(chb, itFast, restore int) {
	fn, lp := p.fn, p.lp
	found := fn.NewVar("", Raw)
	cb := fn.Blocks[chb]
	cb.Instrs = append(cb.Instrs,
		&Instr{Op: IOp, Class: CIter, What: "budget-load", T: []int{p.chunkVars[0]}, Src: lp.Src},
		&Instr{Op: IOp, Class: CIter, What: "chunk", T: []int{found, p.chunkVars[1]}, Args: []Arg{{itFast, Val}, {p.chunkVars[0], Val}}, Src: lp.Src})
	p.chunkFound = found
	if restore >= 0 {
		rb := fn.Blocks[restore]
		rb.Instrs = append(rb.Instrs, &Instr{Op: IOp, Class: CIter, What: "resume", Args: []Arg{{lp.IterVar, Val}, {itFast, Val}}, Src: lp.Src})
	}
}

// chunkClone adjusts the clone c of an instruction x of the loop for the fast
// copy and reports that the clone is dropped: the preemption point (the
// chunk's charge replaces it; an unchunked fast copy keeps it, which raises
// nothing there), the iterator's step (it ends at its chunk).
func (p *loopPlan) chunkClone(x, c *Instr) bool {
	if x.Class == CPrim && x.What == "preempt" {
		c.Raise = false
		return p.chunk
	}
	c.Chunk = p.chunk && x == p.lp.Next
	return false
}

// chunkTail ends the fast copy's entry: it goes to the head, or to CH, which
// goes to the head while an iteration is left.
func (p *loopPlan) chunkTail(entry *Block, chb, head, itFast, restore int) {
	if chb < 0 {
		entry.Term = Term{Tag: TGoto, To: []int{head}}
		return
	}
	p.chunkEntry(chb, itFast, restore)
	entry.Term = Term{Tag: TGoto, To: []int{chb}}
	p.fn.Blocks[chb].Term = Term{Tag: TCbr, X: p.chunkFound, To: []int{head, p.lp.Exit}, Src: p.lp.Src}
}

// preemptOf is the loop's preemption point: the instruction at the end of its
// continue block.
func (p *loopPlan) preemptOf() *Instr {
	for _, x := range p.fn.Blocks[p.lp.Cont].Instrs {
		if x.Op == IOp && x.Class == CPrim && x.What == "preempt" {
			return x
		}
	}
	return nil
}

// chunkable: the loop's fast copy can run in chunks (a counted `for` with a
// unit step over a range or a List, whose back edge holds a preemption point).
func (p *loopPlan) chunkable() bool {
	lp := p.lp
	if p.while || lp.Kind != LoopFor || lp.Iter == nil || len(lp.Iter.Args) != 1 || p.preemptOf() == nil {
		return false
	}
	st, ok := lp.Src.(*parse.ForStmt)
	return ok && st.Step == nil
}
