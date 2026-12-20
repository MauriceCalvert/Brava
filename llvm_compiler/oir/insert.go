package oir

import (
	"fmt"
	"math/bits"
)

// Insert completes the builder's OIR with every ownership operation
// (docs/implement/rc_migration_plan.md 2.2). The builder writes uses with their modes and
// no copy or drop; Insert, from liveness of the owned variables on the CFG
// (panic edges included, D-RC-14), places
//
//  1. a copy (dup) before each consumption of a value that is borrowed, or
//     still needed after the consuming instruction, or used again by it;
//  2. a drop after the last use of each owned value on each path: in the
//     block, on the edge where it dies (an edge with several successors is
//     split), and on each panic edge (a landing block between the raising
//     instruction and its target, which drops what the target does not
//     need, the panic record included);
//
// so that, after it, the owned variables at every point are exactly the
// live ones. A `mutable` parameter is live to every normal return (it is
// given back); a borrowed parameter is never dropped. At the panic exit a
// loan is given back droppable (rule L, termUses): not live there, so a
// call that takes it on a panic edge, or a take (rule T, take.go), needs no
// copy of it, and a path that still owns it drops it on the way out.
//
// The validator checks the result independently. An error from Insert is
// a construct it cannot complete (a Releasable value that would have to be
// copied): a refusal, like the builder's.
func Insert(u *Unit, f *Func) error {
	prune(f)
	pruneKeeps(f)
	in := &inserter{u: u, f: f}
	in.setup()
	in.live()
	if err := in.copies(); err != nil {
		return err
	}
	in.setup()
	in.live()
	in.drops()
	return in.releases()
}

// bitset over a function's variables.
type bset []uint64

func newSet(n int) bset        { return make(bset, (n+63)/64) }
func (s bset) has(i int) bool  { return s[i>>6]&(1<<(uint(i)&63)) != 0 }
func (s bset) add(i int)       { s[i>>6] |= 1 << (uint(i) & 63) }
func (s bset) del(i int)       { s[i>>6] &^= 1 << (uint(i) & 63) }
func (s bset) copyFrom(o bset) { copy(s, o) }
func (s bset) union(o bset) {
	for i := range s {
		s[i] |= o[i]
	}
}
func (s bset) clone() bset { return append(bset(nil), s...) }
func (s bset) equal(o bset) bool {
	for i := range s {
		if s[i] != o[i] {
			return false
		}
	}
	return true
}
func (s bset) each(fn func(int)) {
	for w, x := range s {
		for x != 0 {
			b := bits.TrailingZeros64(x)
			fn(w*64 + b)
			x &^= 1 << uint(b)
		}
	}
}

type inserter struct {
	u      *Unit
	f      *Func
	n      int
	owned  []bool // the variable is of an owned kind (a reference), not a borrowed parameter
	bor    []bool // a borrowed parameter
	loans  []int  // the `mutable` parameters of a reference kind (live to every exit)
	liveIn []bset
}

func (in *inserter) setup() {
	f := in.f
	in.n = len(f.Vars)
	in.owned = make([]bool, in.n)
	in.bor = make([]bool, in.n)
	in.loans = nil
	for v, x := range f.Vars {
		in.owned[v] = x.Kind.Ref
	}
	for _, p := range f.Params {
		if !p.Kind.Ref {
			continue
		}
		if p.Loan {
			in.loans = append(in.loans, p.V)
		} else if !p.Own {
			in.bor[p.V] = true
			in.owned[p.V] = false
		}
	}
}

// prune removes the blocks no edge (normal or panic) reaches from the
// entry, renumbering the rest.
func prune(f *Func) {
	nb := len(f.Blocks)
	seen := make([]bool, nb)
	stack := []int{0}
	seen[0] = true
	for len(stack) > 0 {
		b := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		visit := func(s int) {
			if s >= 0 && s < nb && !seen[s] {
				seen[s] = true
				stack = append(stack, s)
			}
		}
		for _, in := range f.Blocks[b].Instrs {
			if in.Raise {
				visit(in.PB)
			}
		}
		for _, s := range f.Blocks[b].Succs() {
			visit(s)
		}
	}
	remap := make([]int, nb)
	var keep []*Block
	for i, b := range f.Blocks {
		if seen[i] {
			remap[i] = len(keep)
			keep = append(keep, b)
		} else {
			remap[i] = -1
		}
	}
	if len(keep) == nb {
		return
	}
	for _, b := range keep {
		if b.CtxPB >= 0 {
			if b.CtxPB = remap[b.CtxPB]; b.CtxPB < 0 {
				b.CtxMixed = true // its handler is gone: no context
			}
		}
		for _, in := range b.Instrs {
			if in.Raise {
				in.PB = remap[in.PB]
			}
		}
		for i, s := range b.Term.To {
			b.Term.To[i] = remap[s]
		}
	}
	f.Blocks = keep
}

// pruneKeeps removes each `keep` whose operand every path reaching it has
// consumed. The builder keeps a `with` binding the body may move away to
// a normal exit from the `with` (R-15-WITH-3, #1069, #1962); R-15-WITH-21
// makes the binding's state at a shared exit the same on every path, so where the body
// moved it on every path the `with` owns nothing there and releases
// nothing (R-15-WITH-4): the keep would read a consumed value. A keep
// reached by a path that moved its operand and by one that did not stays
// (Insert then refuses the copy of a linear value: strict). The analysis
// is a forward must-dataflow over the CFG: a raising instruction's panic
// edge carries the state before it (the edge consumed nothing, D-RC-14),
// its normal successor the state after; a definition makes its target
// owned again.
func pruneKeeps(f *Func) {
	idx := map[int]int{}
	for _, b := range f.Blocks {
		for _, ins := range b.Instrs {
			if isKeep(ins) {
				if _, ok := idx[ins.Args[0].V]; !ok {
					idx[ins.Args[0].V] = len(idx)
				}
			}
		}
	}
	if len(idx) == 0 {
		return
	}
	nb := len(f.Blocks)
	state := make([][]bool, nb) // nil: no path seen yet (top)
	state[0] = make([]bool, len(idx))
	meet := func(to int, cur []bool) bool {
		if to < 0 || to >= nb {
			return false
		}
		if state[to] == nil {
			state[to] = append([]bool(nil), cur...)
			return true
		}
		changed := false
		for i, c := range cur {
			if state[to][i] && !c {
				state[to][i] = false
				changed = true
			}
		}
		return changed
	}
	step := func(ins *Instr, cur []bool) {
		for _, a := range ins.Args {
			if i, ok := idx[a.V]; ok && (a.M == Consume || ins.Op == IMove) {
				cur[i] = true
			}
		}
		for _, t := range ins.T {
			if i, ok := idx[t]; ok {
				cur[i] = false
			}
		}
	}
	for changed := true; changed; {
		changed = false
		for bi, b := range f.Blocks {
			if state[bi] == nil {
				continue
			}
			cur := append([]bool(nil), state[bi]...)
			for _, ins := range b.Instrs {
				if ins.Raise {
					pc := cur
					if ins.Takes {
						pc = append([]bool(nil), cur...)
						for _, a := range ins.Args {
							if i, ok := idx[a.V]; ok && a.M == Consume {
								pc[i] = true
							}
						}
					}
					if meet(ins.PB, pc) {
						changed = true
					}
				}
				step(ins, cur)
			}
			for _, s := range b.Succs() {
				if meet(s, cur) {
					changed = true
				}
			}
		}
	}
	for bi, b := range f.Blocks {
		if state[bi] == nil {
			continue
		}
		cur := append([]bool(nil), state[bi]...)
		out := b.Instrs[:0]
		for _, ins := range b.Instrs {
			if isKeep(ins) && cur[idx[ins.Args[0].V]] {
				continue // moved on every path: nothing to keep
			}
			step(ins, cur)
			out = append(out, ins)
		}
		b.Instrs = out
	}
}

func isKeep(ins *Instr) bool {
	return ins.Op == IOp && ins.Class == CPrim && ins.What == "keep" && len(ins.Args) == 1 && len(ins.T) == 0
}

// termUses adds the owned variables t reads or consumes.
func (in *inserter) termUses(t *Term, s bset) {
	switch t.Tag {
	case TSwitch:
		in.use(t.X, s)
	case TRet:
		for _, x := range t.Xs {
			in.use(x, s)
		}
		for _, l := range in.loans {
			s.add(l)
		}
	case TPanic:
		in.use(t.X, s)
		// rule L (docs/implement/ir_codegen_review.md 5.5, L1): at the
		// panic exit a loan is given back droppable, owned or null, so the
		// exit does not need its value: where a path still owns it, the
		// landing drops it (the emitter nulls the caller's slot). Only a
		// Releasable loan is given back holding its value (a release is no
		// drop, R-15-WITH-3).
		for _, l := range in.loans {
			if in.u.Linear(in.f.Vars[l].Kind) {
				s.add(l)
			}
		}
	}
}

func (in *inserter) use(x int, s bset) {
	if x >= 0 && x < in.n && in.owned[x] {
		s.add(x)
	}
}

// stepBack turns the live set after ins into the live set before it.
func (in *inserter) stepBack(ins *Instr, s bset) {
	for _, t := range ins.T {
		s.del(t)
	}
	for _, a := range ins.Args {
		in.use(a.V, s)
	}
	if ins.Raise {
		if ins.PB >= 0 && ins.PB < len(in.liveIn) {
			p := in.liveIn[ins.PB]
			p.each(func(v int) {
				if v != ins.PV {
					s.add(v)
				}
			})
		}
	}
}

// blockLiveIn computes b's live-in set from the current liveIn of its
// successors and panic targets.
func (in *inserter) blockLiveIn(bi int) bset {
	b := in.f.Blocks[bi]
	s := newSet(in.n)
	for _, sc := range b.Succs() {
		s.union(in.liveIn[sc])
	}
	in.termUses(&b.Term, s)
	for i := len(b.Instrs) - 1; i >= 0; i-- {
		in.stepBack(b.Instrs[i], s)
	}
	return s
}

func (in *inserter) live() {
	nb := len(in.f.Blocks)
	in.liveIn = make([]bset, nb)
	for i := range in.liveIn {
		in.liveIn[i] = newSet(in.n)
	}
	for changed := true; changed; {
		changed = false
		for bi := nb - 1; bi >= 0; bi-- {
			s := in.blockLiveIn(bi)
			if !s.equal(in.liveIn[bi]) {
				in.liveIn[bi] = s
				changed = true
			}
		}
	}
}

// consumedElsewhere reports whether operand i's variable is another operand
// of ins.
func consumedElsewhere(ins *Instr, i int) bool {
	for j, b := range ins.Args {
		if j != i && b.V == ins.Args[i].V {
			return true
		}
	}
	return false
}

// copies puts a dup before each consumption of a value that is borrowed or
// still needed (step 1).
func (in *inserter) copies() error {
	f := in.f
	for _, b := range f.Blocks {
		s := newSet(in.n)
		for _, sc := range b.Succs() {
			s.union(in.liveIn[sc])
		}
		// the terminator's consumptions (ret, panic)
		var tcons []int
		switch b.Term.Tag {
		case TRet:
			tcons = b.Term.Xs
		case TPanic:
			tcons = []int{b.Term.X}
		}
		var pre []*Instr
		if len(tcons) > 0 {
			after := s.clone()
			if b.Term.Tag == TRet {
				for _, l := range in.loans {
					after.add(l)
				}
			}
			seen := map[int]bool{}
			for k, x := range tcons {
				if x < 0 || x >= in.n || !f.Vars[x].Kind.Ref {
					continue
				}
				if in.bor[x] || after.has(x) || seen[x] {
					if in.u.Linear(f.Vars[x].Kind) {
						return fmt.Errorf("linear-copy")
					}
					c := f.NewVar(f.Vars[x].Name, f.Vars[x].Kind)
					pre = append(pre, in.boundedCopy(b, &Instr{Op: ICopy, T: []int{c}, Args: []Arg{{x, Val}}, Src: b.Term.Src}, nil))
					if b.Term.Tag == TRet {
						b.Term.Xs[k] = c
					} else {
						b.Term.X = c
					}
					in.grow()
					s = in.growSet(s)
				}
				seen[x] = true
			}
		}
		in.termUses(&b.Term, s)
		for j := len(pre) - 1; j >= 0; j-- {
			in.stepBack(pre[j], s)
		}
		var out []*Instr
		for i := len(b.Instrs) - 1; i >= 0; i-- {
			ins := b.Instrs[i]
			var cps []*Instr
			for k, a := range ins.Args {
				if a.M != Consume || a.V < 0 || a.V >= in.n || !f.Vars[a.V].Kind.Ref {
					continue
				}
				if !(in.bor[a.V] || s.has(a.V) || consumedElsewhere(ins, k) || in.takenLive(ins, a.V)) {
					continue
				}
				if in.u.Linear(f.Vars[a.V].Kind) {
					return fmt.Errorf("linear-copy")
				}
				if ins.Op == IMove {
					// moving a value still needed is a copy
					ins.Op = ICopy
					ins.Args[k].M = Val
					continue
				}
				c := f.NewVar(f.Vars[a.V].Name, f.Vars[a.V].Kind)
				in.grow()
				s = in.growSet(s)
				cps = append(cps, in.boundedCopy(b, &Instr{Op: ICopy, T: []int{c}, Args: []Arg{{a.V, Val}}, Src: ins.Src}, ins))
				ins.Args[k].V = c
			}
			in.stepBack(ins, s)
			out = append(out, ins)
			for j := len(cps) - 1; j >= 0; j-- {
				out = append(out, cps[j])
			}
		}
		for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
			out[i], out[j] = out[j], out[i]
		}
		b.Instrs = append(out, pre...)
	}
	return nil
}

// boundedCopy gives a copy of a bounded local (Var.Bounded: perhaps a frame
// block, copied onto the heap) a panic edge to the raise context of the
// block it is placed in (#1068's rule for the builder's own bindings). A
// block of mixed contexts keeps the copy edgeless (the emitter refuses a
// raise there: strict).
//
// A copy made for the operand of an instruction at that raises (at is
// placed right after it) raises in at's own context: at's panic edge,
// exact in a block of mixed contexts too (a `with` opened inside a `try`
// body, a return's result made there, #1067).
func (in *inserter) boundedCopy(b *Block, c *Instr, at *Instr) *Instr {
	x := c.Args[0].V
	if x < 0 || x >= len(in.f.Vars) || !in.f.Vars[x].Bounded {
		return c
	}
	if at != nil && at.Raise {
		c.Raise, c.PV, c.PB = true, at.PV, at.PB
		return c
	}
	if !b.CtxSet || b.CtxMixed {
		return c
	}
	pv, pb := b.CtxPV, b.CtxPB
	if pb < 0 {
		pv, pb = in.exit()
		in.liveIn = append(in.liveIn, newSet(in.n))
		in.grow()
	}
	c.Raise, c.PV, c.PB = true, pv, pb
	return c
}

// grow extends the per-variable tables after a variable was added.
func (in *inserter) grow() {
	for len(in.owned) < len(in.f.Vars) {
		v := len(in.owned)
		in.owned = append(in.owned, in.f.Vars[v].Kind.Ref)
		in.bor = append(in.bor, false)
	}
	in.n = len(in.f.Vars)
	for i, s := range in.liveIn {
		in.liveIn[i] = in.growSet(s)
	}
}

func (in *inserter) growSet(s bset) bset {
	for len(s) < (in.n+63)/64 {
		s = append(s, 0)
	}
	return s
}

func dropOf(v int, src any) *Instr {
	return &Instr{Op: IDrop, Args: []Arg{{v, Consume}}}
}

// drops places the drops of step 2.
func (in *inserter) drops() {
	f := in.f
	nb := len(f.Blocks)
	for bi := 0; bi < nb; bi++ {
		b := f.Blocks[bi]
		s := newSet(in.n)
		for _, sc := range b.Succs() {
			s.union(in.liveIn[sc])
		}
		atTerm := s.clone()
		in.termUses(&b.Term, atTerm)
		// edges: what the terminator reads but no successor needs dies on
		// the edge; a terminator that consumes (ret, panic) leaves nothing
		if succ := b.Succs(); len(succ) > 0 {
			type edge struct {
				k     int
				dying []int
			}
			var es []edge
			for k, sc := range succ {
				var dying []int
				atTerm.each(func(v int) {
					if !in.liveIn[sc].has(v) {
						dying = append(dying, v)
					}
				})
				in.dropOrder(dying)
				if len(dying) > 0 {
					es = append(es, edge{k, dying})
				}
			}
			for _, e := range es {
				sc := succ[e.k]
				if len(succ) == 1 && b.Term.Tag == TGoto {
					for _, v := range e.dying {
						b.Instrs = append(b.Instrs, dropOf(v, nil))
					}
					continue
				}
				land := f.NewBlock(b.Name + ".edge")
				lb := f.Blocks[land]
				lb.CtxPV, lb.CtxPB, lb.CtxSet, lb.CtxMixed = b.CtxPV, b.CtxPB, b.CtxSet, b.CtxMixed // (its drops run in b's context)
				for _, v := range e.dying {
					f.Blocks[land].Instrs = append(f.Blocks[land].Instrs, dropOf(v, nil))
				}
				f.Blocks[land].Term = Term{Tag: TGoto, To: []int{sc}}
				b.Term.To[e.k] = land
			}
			// the drops appended to a goto block are before the term: the
			// live set after the last instruction is the term's
			s = atTerm.clone()
			for _, e := range es {
				if len(succ) == 1 && b.Term.Tag == TGoto {
					for _, v := range e.dying {
						s.add(v)
					}
				}
			}
		} else {
			s = atTerm
		}
		// in the block, backwards: an owned variable an instruction uses
		// or defines, not consumed by it and not live after it, dies
		// right after it
		var out []*Instr
		for i := len(b.Instrs) - 1; i >= 0; i-- {
			ins := b.Instrs[i]
			after := s.clone()
			var dying []int
			mark := func(v int) {
				if v < 0 || v >= in.n || !in.owned[v] || after.has(v) {
					return
				}
				for _, d := range dying {
					if d == v {
						return
					}
				}
				dying = append(dying, v)
			}
			in.stepBack(ins, s)
			if ins.Op != IDrop {
				// what is live before ins (its operands, what its panic
				// edge needs) or defined by it, and not live after it on
				// the normal path, dies right after it
				consumed := map[int]bool{}
				for _, a := range ins.Args {
					if a.M == Consume {
						consumed[a.V] = true
					}
				}
				for _, t := range ins.T {
					mark(t)
				}
				s.each(func(v int) {
					if !consumed[v] {
						mark(v)
					}
				})
			}
			in.dropOrder(dying)
			for j := len(dying) - 1; j >= 0; j-- {
				out = append(out, dropOf(dying[j], ins.Src))
			}
			if ins.Raise {
				in.landing(ins, s)
			}
			out = append(out, ins)
		}
		for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
			out[i], out[j] = out[j], out[i]
		}
		b.Instrs = out
	}
	// a parameter that holds a reference and is dead at the entry (a loan
	// overwritten before any use: rule L makes it dead on the panic exit
	// too) dies there
	var dead []int
	for _, p := range f.Params {
		if p.Kind.Ref && in.owned[p.V] && !in.liveIn[0].has(p.V) {
			dead = append(dead, p.V)
		}
	}
	if len(dead) > 0 {
		in.dropOrder(dead)
		var pre []*Instr
		for _, v := range dead {
			pre = append(pre, dropOf(v, nil))
		}
		f.Blocks[0].Instrs = append(pre, f.Blocks[0].Instrs...)
	}
}

// landing gives ins's panic edge a block that drops what the target does
// not need: the values owned before ins (before = the live set before it)
// and the panic record itself when the target does not read it.
func (in *inserter) landing(ins *Instr, before bset) {
	f := in.f
	target := in.liveIn[ins.PB]
	var dying []int
	taken := in.taken(ins)
	before.each(func(v int) {
		if !target.has(v) && !taken[v] {
			dying = append(dying, v)
		}
	})
	if !target.has(ins.PV) && in.owned[ins.PV] {
		dying = append(dying, ins.PV)
	}
	if len(dying) == 0 {
		return
	}
	in.dropOrder(dying)
	land := f.NewBlock("landing")
	for _, v := range dying {
		f.Blocks[land].Instrs = append(f.Blocks[land].Instrs, dropOf(v, nil))
	}
	f.Blocks[land].Term = Term{Tag: TGoto, To: []int{ins.PB}}
	in.liveIn = append(in.liveIn, newSet(in.n))
	ins.PB = land
}

// takenLive reports whether ins's panic edge gives away v (Instr.Takes)
// while the code it leads to still needs it: a handler that reads it, a
// loan given back on the panic exit (finding #2285: the rebinding `x =
// f(…, x, …)` of a plain binding a handler reads). The operand is then a
// copy, as a consumed value still needed after the call is.
func (in *inserter) takenLive(ins *Instr, v int) bool {
	if !ins.Takes || !ins.Raise || ins.PB < 0 || ins.PB >= len(in.liveIn) {
		return false
	}
	return v != ins.PV && in.liveIn[ins.PB].has(v)
}

// taken is what ins's panic edge has given away (Instr.Takes: its Consume
// operands of a reference kind).
func (in *inserter) taken(ins *Instr) map[int]bool {
	if !ins.Takes {
		return nil
	}
	t := map[int]bool{}
	for _, a := range ins.Args {
		if a.M == Consume && a.V >= 0 && a.V < in.n && in.f.Vars[a.V].Kind.Ref {
			t[a.V] = true
		}
	}
	return t
}

// dropOrder orders the drops of one point: the values of a counted kind
// ascending, then the Releasables latest first. A Releasable's drop is its
// release, and releases run innermost first: a `with`'s bindings in the
// reverse of their nesting (R-15-WITH-9), a constructor's object (its
// assigned fields, R-07-CTOR-9) before the parameters it has not moved yet,
// those last to first (R-15-WITH-22). A variable made later has a higher
// number.
func (in *inserter) dropOrder(xs []int) {
	sortInts(xs)
	var lin []int
	out := xs[:0]
	for _, x := range xs {
		if x < len(in.f.Vars) && in.u.Linear(in.f.Vars[x].Kind) {
			lin = append(lin, x)
		} else {
			out = append(out, x)
		}
	}
	for i := len(lin) - 1; i >= 0; i-- {
		out = append(out, lin[i])
	}
}

func sortInts(xs []int) {
	for i := 1; i < len(xs); i++ {
		for j := i; j > 0 && xs[j] < xs[j-1]; j-- {
			xs[j], xs[j-1] = xs[j-1], xs[j]
		}
	}
}

// releases turns the drop of a Releasable on a normal path (an owned
// Releasable parameter at the function's end, a Releasable iterator's last
// drop, a `with` binding moved on another path) into its release, which may
// raise (R-00-RC-9, R-15-WITH-13): `call:drop-release v` borrows v and raises to
// the block's context through a landing of its own, which forgets v (a
// release ends the value: it is never released again) and drops what else
// the target does not need; on the normal path `prim:forget v` follows.
// As the builder's own releases of a `with` (withStmt's releaseOne).
// A drop in a landing stays: the emitter releases it with the panic kept
// aside (R-15-WITH-14). Finding #1069.
func (in *inserter) releases() error {
	f := in.f
	found := false
	for _, b := range f.Blocks {
		for _, d := range b.Instrs {
			if d.Op == IDrop && b.Name != "landing" && in.u.Linear(f.Vars[d.Args[0].V].Kind) {
				found = true
			}
		}
	}
	if !found {
		return nil
	}
	in.setup()
	in.rebindLoans()
	in.setup()
	in.live()
	nb := len(f.Blocks)
	for bi := 0; bi < nb; bi++ {
		b := f.Blocks[bi]
		if b.Name == "landing" {
			continue
		}
		for i := 0; i < len(b.Instrs); i++ {
			d := b.Instrs[i]
			if d.Op != IDrop || !in.u.Linear(f.Vars[d.Args[0].V].Kind) {
				continue
			}
			if !b.CtxSet || b.CtxMixed {
				return fmt.Errorf("release-context at %s for %s (set=%t mixed=%t)", b.Name, f.Vars[d.Args[0].V].Name, b.CtxSet, b.CtxMixed)
			}
			v := d.Args[0].V
			for _, l := range in.loans {
				if l == v {
					// a `mutable` Releasable parameter's old value released at
					// a reassignment: on the release's panic edge the loan
					// must be given back holding a value, which the drop
					// alone does not name (the new value is the next move's)
					return fmt.Errorf("release-of-a-loan")
				}
			}
			before := in.liveBefore(bi, i)
			pv, pb := b.CtxPV, b.CtxPB
			if pb < 0 {
				pv, pb = in.exit()
			}
			land := f.NewBlock("landing")
			lb := f.Blocks[land]
			lb.Instrs = append(lb.Instrs, &Instr{Op: IOp, Class: CPrim, What: "forget", Args: []Arg{{v, Consume}}, Src: d.Src})
			target := newSet(in.n)
			if pb < len(in.liveIn) {
				target = in.liveIn[pb]
			}
			var dying []int
			before.each(func(x int) {
				if x != v && !target.has(x) {
					dying = append(dying, x)
				}
			})
			if pv < in.n && !target.has(pv) && in.owned[pv] {
				dying = append(dying, pv)
			}
			in.dropOrder(dying)
			for _, x := range dying {
				lb.Instrs = append(lb.Instrs, dropOf(x, nil))
			}
			lb.Term = Term{Tag: TGoto, To: []int{pb}}
			rel := &Instr{Op: IOp, Class: CCall, What: "drop-release", Args: []Arg{{v, Val}}, Raise: true, PV: pv, PB: land, Src: d.Src}
			fg := &Instr{Op: IOp, Class: CPrim, What: "forget", Args: []Arg{{v, Consume}}, Src: d.Src}
			rest := append([]*Instr{rel, fg}, b.Instrs[i+1:]...)
			b.Instrs = append(b.Instrs[:i], rest...)
			i++
		}
	}
	return nil
}

// rebindLoans orders the reassignment of a `mutable` Releasable parameter
// (#1110): the old value is replaced, so it is released exactly once
// (R-15-WITH-3), and the new value is bound first, so the release's panic
// edge leaves the loan holding a value (the order of a store over a
// present key, R-15-WITH-24). Insert placed the old value's drop right
// before the move that rebinds the loan; it becomes a move of the old value
// out of the loan into a variable of its own, dropped (released, below)
// right after the rebinding. A drop of the loan with no such rebinding
// after it, or with a raise or a read of the loan in between, is left to
// the refusal.
func (in *inserter) rebindLoans() {
	f := in.f
	isLoan := map[int]bool{}
	for _, l := range in.loans {
		if in.u.Linear(f.Vars[l].Kind) {
			isLoan[l] = true
		}
	}
	if len(isLoan) == 0 {
		return
	}
	for _, b := range f.Blocks {
		if b.Name == "landing" {
			continue
		}
		for i := 0; i < len(b.Instrs); i++ {
			d := b.Instrs[i]
			if d.Op != IDrop || !isLoan[d.Args[0].V] {
				continue
			}
			v := d.Args[0].V
			j := -1
			for k := i + 1; k < len(b.Instrs); k++ {
				x := b.Instrs[k]
				if x.Op == IMove && len(x.T) == 1 && x.T[0] == v {
					j = k
					break
				}
				reads := false
				for _, a := range x.Args {
					if a.V == v {
						reads = true
					}
				}
				if x.Raise || reads || x.Op != IDrop {
					break
				}
			}
			if j < 0 {
				continue
			}
			old := f.NewVar(f.Vars[v].Name+".old", f.Vars[v].Kind)
			b.Instrs[i] = &Instr{Op: IMove, T: []int{old}, Args: []Arg{{v, Consume}}, Src: d.Src}
			rest := append([]*Instr{dropOf(old, d.Src)}, b.Instrs[j+1:]...)
			b.Instrs = append(b.Instrs[:j+1], rest...)
		}
	}
	in.grow()
}

// liveBefore is the set of owned variables live right before instruction
// i of block bi.
func (in *inserter) liveBefore(bi, i int) bset {
	b := in.f.Blocks[bi]
	s := newSet(in.n)
	for _, sc := range b.Succs() {
		if sc < len(in.liveIn) {
			s.union(in.liveIn[sc])
		}
	}
	in.termUses(&b.Term, s)
	for j := len(b.Instrs) - 1; j >= i; j-- {
		in.stepBack(b.Instrs[j], s)
	}
	return s
}

// exit is the function's panic exit (its record and block), made when the
// builder made none.
func (in *inserter) exit() (pv, pb int) {
	f := in.f
	for i, b := range f.Blocks {
		if b.Term.Tag == TPanic && b.Name == "panic.exit" && len(b.Instrs) == 0 {
			return b.Term.X, i
		}
	}
	pv = f.NewVar("panic", f.PanicKind)
	pb = f.NewBlock("panic.exit")
	f.Blocks[pb].Term = Term{Tag: TPanic, X: pv}
	return pv, pb
}
