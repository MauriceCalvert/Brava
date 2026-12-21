package oir

import (
	"math/big"
	"sort"

	"bravac/check"
)

// apply builds the two copies of the loop (the layout is in loops.go's
// header): the pre-tests in blocks after the block that enters the loop, the
// fast copy, the post-tests with the restore of the replay, and the loop as
// built.
// postAccumulators are the accumulators a test after the loop decides.
func (p *loopPlan) postAccumulators() []*accumulator {
	var post []*accumulator
	for _, ac := range p.accs {
		if !ac.guarded && !ac.real {
			post = append(post, ac)
		}
	}
	return post
}

// defineHoisted defines the constants the head's comparison reads before the
// loop for the tests (the loop as built defines them again, each iteration).
func (p *loopPlan) defineHoisted() {
	pre := p.fn.Blocks[p.pre]
	for _, c := range p.hoist {
		pre.Instrs = append(pre.Instrs, instrCopy(c))
	}
}

func (p *loopPlan) apply() {
	fn, lp := p.fn, p.lp
	pre := fn.Blocks[p.pre]
	nb := func(name string, like *Block) int {
		bi := fn.NewBlock(name)
		b := fn.Blocks[bi]
		b.CtxPV, b.CtxPB, b.CtxSet, b.CtxMixed = like.CtxPV, like.CtxPB, like.CtxSet, like.CtxMixed
		return bi
	}
	rawVar := func(name string) int { return fn.NewVar(name, Raw) }
	// the accumulators a test after the loop decides
	post := p.postAccumulators()
	p.defineHoisted()
	// ---- the pre-tests, in blocks of their own after Pre
	var tests []*Instr
	prim := func(what string, res int, bind *check.TypeInfo, args ...int) *Instr {
		x := &Instr{Op: IOp, Class: CPrim, What: what, T: []int{res}, BindType: bind, Src: lp.Src}
		for _, a := range args {
			x.Args = append(x.Args, Arg{a, Val})
		}
		return x
	}
	if !p.list && !p.while {
		// lo..hi non-empty or not: every test below is vacuous on an empty range
		for _, it := range p.idxLists {
			x := prim("lr-index", rawVar(""), nil, p.lo, p.hi, it.v)
			x.Aux = it.off
			tests = append(tests, x)
		}
	}
	if p.while {
		g := p.guard
		for _, it := range p.gposLists {
			x := prim("lr-gpos", rawVar(""), nil, g.v, g.bound, it.v)
			x.Aux, x.Strict = it.off, g.strict
			tests = append(tests, x)
		}
	}
	for _, tl := range p.tagLists {
		tests = append(tests, prim("lr-tag", rawVar(""), tl.elem, tl.v))
	}
	trip := func(what string, res int, bind *check.TypeInfo, acc ...int) *Instr {
		args := append([]int(nil), acc...)
		if p.list {
			args = append(args, p.src)
		} else {
			args = append(args, p.lo, p.hi)
		}
		return prim(what, res, bind, args...)
	}
	for _, ac := range p.accs {
		switch {
		case ac.real:
			x := trip("lr-budget", rawVar(""), ac.tryTI, ac.a)
			x.FLo, x.FHi, x.FM = ac.budget()
			x.Limit = maxTrips
			tests = append(tests, x)
		case ac.guarded:
			g := p.guard
			tests = append(tests, prim("lr-inrange", rawVar(""), ac.tryTI, ac.a))
			x := prim("lr-gacc", rawVar(""), ac.tryTI, g.v, g.bound)
			x.Strict = g.strict
			// the guard's bound may be at most the type's top less the largest
			// the updates add in one iteration
			_, hi, _ := intBounds(ac.tryTI)
			room := new(big.Int).Sub(hi, ac.eHi)
			switch {
			case room.IsInt64():
				x.Limit = room.Int64()
			case room.Sign() < 0:
				x.Limit = -1 << 63
			default:
				x.Limit = 1<<63 - 1
			}
			tests = append(tests, x)
		default:
			tests = append(tests, prim("lr-inrange", rawVar(""), ac.tryTI, ac.a))
		}
	}
	if len(post) > 0 {
		x := trip("lr-trip", rawVar(""), nil)
		x.Limit = p.tripLimit()
		tests = append(tests, x)
	}
	tests = append(tests, p.extra...) // LR8: the preconditions S
	head := lp.Head
	// FPre
	fpre := nb("lr.fast.pre", pre)
	// chain the pre-tests: each in its own block
	cur := p.pre
	for k, t := range tests {
		blk := fn.Blocks[cur]
		blk.Instrs = append(blk.Instrs, t)
		next := fpre
		if k+1 < len(tests) {
			next = nb("lr.pretest", pre)
		}
		blk.Term = Term{Tag: TCbr, X: t.T[0], To: []int{next, head}, Src: lp.Src}
		cur = next
	}
	if len(tests) == 0 {
		fn.Blocks[p.pre].Term = Term{Tag: TGoto, To: []int{fpre}}
	}
	// ---- the decision blocks: post-tests, then the exit; R restores
	restore := -1
	if len(post) > 0 {
		restore = nb("lr.restore", pre)
	}
	var posts []*Instr
	for _, ac := range post {
		posts = append(posts, prim("lr-inrange", rawVar(""), ac.tryTI, ac.a))
	}
	// in a unit that starts tasks the fast copy runs in chunks (loops_chunk.go)
	chb, exitTarget := p.chunkBlocks(nb, rawVar)
	// the decision chain, built back to front
	dec := make([]int, len(posts))
	for k := range posts {
		dec[k] = nb("lr.decide", pre)
	}
	first := exitTarget
	if len(posts) > 0 {
		first = dec[0]
		for k, x := range posts {
			blk := fn.Blocks[dec[k]]
			blk.Instrs = append(blk.Instrs, x)
			next := exitTarget
			if k+1 < len(posts) {
				next = dec[k+1]
			}
			blk.Term = Term{Tag: TCbr, X: x.T[0], To: []int{next, restore}, Src: lp.Src}
		}
	}
	fpb := fn.Blocks[fpre]
	// ---- snapshots: the scalars the loop writes that are defined outside it
	if len(post) > 0 {
		written := map[int]bool{}
		var wlist []int
		for bi := range p.in {
			for _, x := range fn.Blocks[bi].Instrs {
				for _, t := range x.T {
					if x == lp.Next || fn.Vars[t].Kind.Ref || written[t] {
						continue
					}
					written[t] = true
					wlist = append(wlist, t)
				}
			}
		}
		sort.Ints(wlist)
		defOut := map[int]bool{}
		for _, pr := range fn.Params {
			defOut[pr.V] = true
		}
		for bi, b := range fn.Blocks {
			if p.in[bi] || bi >= len(fn.Blocks) {
				continue
			}
			for _, x := range b.Instrs {
				for _, t := range x.T {
					defOut[t] = true
				}
			}
		}
		rb := fn.Blocks[restore]
		for _, v := range wlist {
			if !defOut[v] {
				continue
			}
			s := fn.NewVar("", fn.Vars[v].Kind)
			p.snapshotBlock(fpb, chb).Instrs = append(p.snapshotBlock(fpb, chb).Instrs, &Instr{Op: ICopy, T: []int{s}, Args: []Arg{{v, Val}}, Src: lp.Src})
			rb.Instrs = append(rb.Instrs, &Instr{Op: ICopy, T: []int{v}, Args: []Arg{{s, Val}}, Src: lp.Src, NoCheck: true})
		}
		rb.Term = Term{Tag: TGoto, To: []int{head}}
	}
	// the fast iterator
	itFast := -1
	if lp.Kind == LoopFor {
		itFast = fn.NewVar("", fn.Vars[lp.IterVar].Kind)
		itc := instrCopy(lp.Iter)
		itc.T = []int{itFast}
		fpb.Instrs = append(fpb.Instrs, itc)
	}
	// ---- the fast copy of the loop's blocks
	var order []int
	for bi := range p.in {
		order = append(order, bi)
	}
	sort.Ints(order)
	clone := map[int]int{}
	for _, bi := range order {
		clone[bi] = nb("lr.fast."+fn.Blocks[bi].Name, fn.Blocks[bi])
	}
	for _, bi := range order {
		src, dst := fn.Blocks[bi], fn.Blocks[clone[bi]]
		for _, x := range src.Instrs {
			c := instrCopy(x)
			if lp.Next != nil && x.Class == CIter && x.What == "next" && x == lp.Next {
				c.Args[0].V = itFast
				c.Raise = false
				c.WidthKnown = p.widthKnown[x]
			}
			if p.noCheck[x] {
				c.NoCheck = true
				c.Raise = false
			}
			if p.widthKnown[x] {
				c.WidthKnown = true
			}
			if p.chunkClone(x, c) {
				continue
			}
			dst.Instrs = append(dst.Instrs, c)
		}
		t := src.Term
		nt := t
		nt.To = append([]int(nil), t.To...)
		if tgt, ok := p.foldCbr[bi]; ok {
			// the test of a position's presence: the pre-test decided it
			nt = Term{Tag: TGoto, To: []int{clone[tgt]}, Src: t.Src, Inline: t.Inline, ScopeCopy: t.ScopeCopy}
		} else if _, ok := p.armTerm[bi]; ok {
			// the accumulator update's test: its arm is the post-test's
			// business, the fast copy goes on
			nt = Term{Tag: TGoto, To: []int{clone[t.To[1]]}, Src: t.Src, Inline: t.Inline, ScopeCopy: t.ScopeCopy}
		} else {
			for k, to := range nt.To {
				switch {
				case p.in[to]:
					nt.To[k] = clone[to]
				case to == lp.Exit:
					nt.To[k] = first
				}
			}
		}
		dst.Term = nt
	}
	p.chunkTail(fpb, chb, clone[lp.Head], itFast, restore)
}

// applyInPlace is the loop whose checks the intervals decide with no test
// (LR8, S empty): the marks go on the loop's own instructions and a decided
// presence test becomes a jump. Nothing is copied.
func (p *loopPlan) applyInPlace() {
	fn := p.fn
	for bi := range p.in {
		b := fn.Blocks[bi]
		for _, x := range b.Instrs {
			if p.noCheck[x] {
				x.NoCheck = true
				x.Raise = false
			}
		}
		if tgt, ok := p.foldCbr[bi]; ok {
			t := b.Term
			b.Term = Term{Tag: TGoto, To: []int{tgt}, Src: t.Src, Inline: t.Inline, ScopeCopy: t.ScopeCopy}
		}
	}
}
