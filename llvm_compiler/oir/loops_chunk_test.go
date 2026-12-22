package oir

import (
	"testing"

	"bravac/parse"
)

// chunkFixture is a function with the blocks of a counted `for` over a range
// (entry, head, body, continue, exit) and a loop plan over it: the continue
// block ends in the loop's preemption point, the head holds its iterator step.
func chunkFixture(step parse.Expr) (*loopPlan, map[string]int) {
	fn := &Func{Name: "f"}
	ids := map[string]int{}
	for _, n := range []string{"entry", "head", "body", "cont", "exit"} {
		ids[n] = fn.NewBlock(n)
	}
	it := fn.NewVar("", Raw)
	iv := fn.NewVar("i", Raw)
	ok := fn.NewVar("", Raw)
	next := &Instr{Op: IOp, Class: CIter, What: "next", T: []int{ok, iv}, Args: []Arg{{it, Val}}}
	iter := &Instr{Op: IOp, Class: CIter, What: "iterator", T: []int{it}, Args: []Arg{{fn.NewVar("", Raw), Val}}}
	preempt := &Instr{Op: IOp, Class: CPrim, What: "preempt", Raise: true}
	fn.Blocks[ids["head"]].Instrs = []*Instr{next}
	fn.Blocks[ids["cont"]].Instrs = []*Instr{preempt}
	lp := &Loop{Kind: LoopFor, Iter: iter, Next: next, IterVar: iv, Pre: ids["entry"], Head: ids["head"],
		Body: ids["body"], Cont: ids["cont"], Exit: ids["exit"], Src: &parse.ForStmt{Step: step}}
	return &loopPlan{fn: fn, lp: lp, pre: ids["entry"]}, ids
}

func TestChunkable(t *testing.T) {
	p, _ := chunkFixture(nil)
	if !p.chunkable() {
		t.Error("a unit-step counted for with a preemption point is chunkable")
	}
	q, _ := chunkFixture(&parse.IntLiteral{Text: "2"})
	if q.chunkable() {
		t.Error("a stepped for is not chunkable")
	}
	w, _ := chunkFixture(nil)
	w.while = true
	if w.chunkable() {
		t.Error("a while loop is not chunkable")
	}
	n, ids := chunkFixture(nil)
	n.fn.Blocks[ids["cont"]].Instrs = nil
	if n.chunkable() {
		t.Error("a loop with no preemption point has nothing to chunk")
	}
}

func chunkNames(p *loopPlan) (func(string, *Block) int, func(string) int) {
	nb := func(name string, _ *Block) int { return p.fn.NewBlock(name) }
	rv := func(name string) int { return p.fn.NewVar(name, Raw) }
	return nb, rv
}

// An unchunked fast copy keeps the loop's exit as its decision target and
// makes no block; a chunked one makes CH and PC, PC charging (budget, chunk)
// with a raising edge and returning to CH.
func TestChunkBlocks(t *testing.T) {
	p, ids := chunkFixture(nil)
	nb, rv := chunkNames(p)
	before := len(p.fn.Blocks)
	if chb, exit := p.chunkBlocks(nb, rv); chb != -1 || exit != ids["exit"] || len(p.fn.Blocks) != before {
		t.Errorf("unchunked: chb %d exit %d, %d new blocks", chb, exit, len(p.fn.Blocks)-before)
	}
	p.chunk = true
	chb, pcb := p.chunkBlocks(nb, rv)
	if chb < 0 || pcb == ids["exit"] || len(p.fn.Blocks) != before+2 {
		t.Fatalf("chunked: chb %d pcb %d, %d new blocks", chb, pcb, len(p.fn.Blocks)-before)
	}
	pc := p.fn.Blocks[pcb]
	if len(pc.Instrs) != 1 || pc.Instrs[0].What != "preempt-charge" || !pc.Instrs[0].Raise || pc.Instrs[0].Class != CIter {
		t.Fatalf("the charge block holds %+v", pc.Instrs)
	}
	args := pc.Instrs[0].Args
	if len(args) != 2 || args[0].V != p.chunkVars[0] || args[1].V != p.chunkVars[1] {
		t.Errorf("charge args %v, chunk vars %v", args, p.chunkVars)
	}
	if pc.Term.Tag != TGoto || len(pc.Term.To) != 1 || pc.Term.To[0] != chb {
		t.Errorf("the charge returns to CH: %+v", pc.Term)
	}
}

// The clone of the preemption point loses its raise and is dropped in a
// chunked copy (the charge replaces it) and kept in an unchunked one; only
// the iterator's step of a chunked copy ends at its chunk.
func TestChunkClone(t *testing.T) {
	for _, chunked := range []bool{false, true} {
		p, ids := chunkFixture(nil)
		p.chunk = chunked
		pre := p.fn.Blocks[ids["cont"]].Instrs[0]
		c := *pre
		if drop := p.chunkClone(pre, &c); drop != chunked || c.Raise {
			t.Errorf("chunk=%v: preempt dropped %v, raise %v", chunked, drop, c.Raise)
		}
		nx := *p.lp.Next
		if drop := p.chunkClone(p.lp.Next, &nx); drop || nx.Chunk != chunked {
			t.Errorf("chunk=%v: next dropped %v, Chunk %v", chunked, drop, nx.Chunk)
		}
		other := &Instr{Op: IOp, Class: CIter, What: "next"}
		oc := *other
		if p.chunkClone(other, &oc); oc.Chunk {
			t.Errorf("chunk=%v: an iterator step that is not the loop's is not a chunk end", chunked)
		}
	}
}

// chunkTail: an unchunked entry goes to the head; a chunked one goes to CH,
// which loads the budget, takes the chunk, branches to the head or the exit,
// and the restore block resumes the original iterator.
func TestChunkTail(t *testing.T) {
	p, ids := chunkFixture(nil)
	entry := p.fn.Blocks[ids["entry"]]
	p.chunkTail(entry, -1, ids["head"], 0, -1)
	if entry.Term.Tag != TGoto || entry.Term.To[0] != ids["head"] {
		t.Errorf("unchunked entry: %+v", entry.Term)
	}

	q, qids := chunkFixture(nil)
	q.chunk = true
	nb, rv := chunkNames(q)
	chb, _ := q.chunkBlocks(nb, rv)
	restore := q.fn.NewBlock("restore")
	itFast := q.fn.NewVar("", Raw)
	qentry := q.fn.Blocks[qids["entry"]]
	q.chunkTail(qentry, chb, qids["head"], itFast, restore)
	if qentry.Term.Tag != TGoto || qentry.Term.To[0] != chb {
		t.Errorf("chunked entry: %+v", qentry.Term)
	}
	cb := q.fn.Blocks[chb]
	if len(cb.Instrs) != 2 || cb.Instrs[0].What != "budget-load" || cb.Instrs[1].What != "chunk" {
		t.Fatalf("CH holds %+v", cb.Instrs)
	}
	if cb.Instrs[0].T[0] != q.chunkVars[0] || cb.Instrs[1].Args[0].V != itFast || cb.Instrs[1].Args[1].V != q.chunkVars[0] ||
		cb.Instrs[1].T[1] != q.chunkVars[1] {
		t.Errorf("CH wiring: %+v %+v, vars %v", cb.Instrs[0], cb.Instrs[1], q.chunkVars)
	}
	if cb.Term.Tag != TCbr || cb.Term.X != q.chunkFound || cb.Term.To[0] != qids["head"] || cb.Term.To[1] != qids["exit"] {
		t.Errorf("CH branches to the head or the exit: %+v", cb.Term)
	}
	rb := q.fn.Blocks[restore]
	if len(rb.Instrs) != 1 || rb.Instrs[0].What != "resume" || rb.Instrs[0].Args[0].V != q.lp.IterVar || rb.Instrs[0].Args[1].V != itFast {
		t.Errorf("the restore block resumes the original iterator at the fast one's chunk: %+v", rb.Instrs)
	}
}
