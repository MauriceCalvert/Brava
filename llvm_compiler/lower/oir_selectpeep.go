package lower

import (
	"bravac/check"
	"bravac/oir"
	"bravac/parse"
	"bravac/scan"
)

// LR7, the select peephole (docs/implement/loop_rules_spec.md 4.4): a
// diamond of the OIR
//
//	B: ... ; cbr c, A, J            or   cbr c, A, A2
//	A:  <= 4 scalar instructions ; goto J   (A2 likewise)
//
// whose arms are pure scalar work that cannot raise or branch is emitted as
// straight-line code for both arms and one `select` per variable they
// assign, then a jump to J. LLVM does this itself when it vectorises, but
// not for a scalar loop whose condition it cannot predict, where the
// branch costs a misprediction. A branch that guards a loop or an exit
// stays a branch (the loop's head, a loop's exit), and so does any diamond
// holding a check, a call, a memory access or a reference.

// peepDiamond is one such diamond, found before the blocks are emitted.
type peepDiamond struct {
	arm  [2]int // the arm blocks taken on true and on false; -1: straight to join
	join int
	at   int // the block ending in the cbr
}

const peepArmLimit = 4

// peepholeEnabled: LR7 is sound and passes its fixtures when on (the arms
// cannot raise; a binding keeps its branch unless the copy needs no check),
// but it is off: on the loops measured (best_of, a clamp, a Boolean flag) LLVM
// if-converts the same diamonds itself and the machine code of the unit is
// identical with and without it (llc output diffed 2026-12-21), and the Sieve
// count loop holds a checked `+= 1`, which the peephole refuses. Until a
// loop shows a difference, it stays off.
const peepholeEnabled = false

// findPeeps finds the diamonds of the function and takes their arms out of
// the blocks to emit.
func (e *oirEmitter) findPeeps() {
	e.peeps = nil
	if !peepholeEnabled {
		return
	}
	if e.l.debugMode {
		return
	}
	f := e.f
	preds := make([]int, len(f.Blocks))
	for bi, b := range f.Blocks {
		if !e.reach[bi] {
			continue
		}
		for _, s := range b.Succs() {
			preds[s]++
		}
	}
	loopEnds := map[int]bool{}
	for _, lp := range f.Loops {
		loopEnds[lp.Head] = true
		loopEnds[lp.Exit] = true
	}
	taken := map[int]bool{}
	for bi, b := range f.Blocks {
		if !e.reach[bi] || b.Term.Tag != oir.TCbr || len(b.Term.To) != 2 || loopEnds[bi] || taken[bi] {
			continue
		}
		t0, t1 := b.Term.To[0], b.Term.To[1]
		var d *peepDiamond
		a0, ok0 := e.peepArm(t0, bi, preds, taken)
		a1, ok1 := e.peepArm(t1, bi, preds, taken)
		switch {
		case ok0 && ok1 && a0 == a1 && t0 != t1:
			d = &peepDiamond{arm: [2]int{t0, t1}, join: a0, at: bi}
		case ok0 && a0 == t1 && t1 != bi:
			d = &peepDiamond{arm: [2]int{t0, -1}, join: t1, at: bi}
		case ok1 && a1 == t0 && t0 != bi:
			d = &peepDiamond{arm: [2]int{-1, t1}, join: t0, at: bi}
		}
		if d == nil || d.join == bi || loopEnds[d.join] {
			continue
		}
		if !e.peepArmsOK(d, b.Term.X) {
			continue
		}
		if e.peeps == nil {
			e.peeps = map[int]*peepDiamond{}
		}
		e.peeps[bi] = d
		for _, a := range d.arm {
			if a >= 0 {
				taken[a] = true
			}
		}
	}
	for _, d := range e.peeps {
		for _, a := range d.arm {
			if a >= 0 {
				e.reach[a] = false
			}
		}
	}
}

// peepArm: block t is an arm of a diamond from block from: entered only
// from there, falling to a join. It returns the join.
func (e *oirEmitter) peepArm(t, from int, preds []int, taken map[int]bool) (int, bool) {
	if t == from || taken[t] || preds[t] != 1 || !e.reach[t] {
		return 0, false
	}
	b := e.f.Blocks[t]
	if b.Term.Tag != oir.TGoto || len(b.Term.To) != 1 || b.Term.To[0] == t || b.Term.To[0] == from {
		return 0, false
	}
	return b.Term.To[0], true
}

// peepArmsOK: the arms hold at most peepArmLimit instructions in all,
// every one a scalar operation that cannot raise or branch.
func (e *oirEmitter) peepArmsOK(d *peepDiamond, cond int) bool {
	n := 0
	for _, a := range d.arm {
		if a < 0 {
			continue
		}
		ins := e.f.Blocks[a].Instrs
		for ii, in := range ins {
			n++
			if n > peepArmLimit {
				return false
			}
			if in.Op == oir.IOp && in.Class == oir.CCheck && in.What == "range" {
				// a binding's range check emits nothing itself: the copy
				// that follows makes it, and must have none to make
				if len(in.Args) != 1 || ii+1 >= len(ins) || ins[ii+1].Op != oir.ICopy ||
					len(ins[ii+1].Args) != 1 || ins[ii+1].Args[0].V != in.Args[0].V {
					return false
				}
				continue
			}
			if !e.peepInstrOK(in) {
				return false
			}
		}
	}
	return n > 0
}

// scalarSlot: v is a scalar variable held in a slot of its own.
func (e *oirEmitter) scalarSlot(v int) bool {
	if e.f.Vars[v].Kind.Ref || e.slot[v] == "" || e.frame[v] != nil {
		return false
	}
	if _, esc := e.escape[v]; esc {
		return false
	}
	switch e.ll[v] {
	case "i64", "double", "i1":
		return true
	}
	return false
}

func (e *oirEmitter) peepInstrOK(in *oir.Instr) bool {
	if in.Raise || e.skip[in] || e.sinkOwn[in] != nil || e.sinkDrop[in] != nil || len(in.T) != 1 || !e.scalarSlot(in.T[0]) {
		return false
	}
	for _, a := range in.Args {
		if a.M != oir.Val || !e.scalarSlot(a.V) {
			return false
		}
	}
	switch in.Op {
	case oir.ICopy, oir.IMove:
		return len(in.Args) == 1 && e.peepCopyOK(in)
	case oir.IConst:
		return len(in.Args) == 0 && constScalar(in)
	case oir.IOp:
		if in.Class != oir.CPrim || (in.What != "binary" && in.What != "unary") || in.Raise {
			return false
		}
		// an operation that may check holds a branch: only those the pass
		// discharged, and comparisons
		return in.NoCheck || e.compareOp(in)
	}
	return false
}

// peepCopyOK: the copy makes no check and no conversion: the value and the
// variable have one type (so `fit` is the identity and `narrow` has nothing
// to test). A conversion or a narrowing keeps its branch.
func (e *oirEmitter) peepCopyOK(in *oir.Instr) bool {
	t, a := in.T[0], in.Args[0].V
	tt, ta := e.ti[t], e.ti[a]
	if tt == nil || ta == nil || tt.Kind == check.TkRef || e.ll[t] != e.ll[a] {
		return false
	}
	if tt == ta && (e.f.Vars[t].Name == "" || e.f.Vars[a].Name != "") {
		return true
	}
	return false
}

// emitPeep emits the diamond of block b: both arms in line, then a select
// for each variable they assign.
func (e *oirEmitter) emitPeep(b *oir.Block, d *peepDiamond) {
	c, _ := e.plain(b.Term.X)
	if c.ty != "i1" {
		e.refuse("select-cond-%s", c.ty)
	}
	// the values before either arm
	old := map[int]value{}
	var vars []int
	for _, a := range d.arm {
		if a < 0 {
			continue
		}
		for _, in := range e.f.Blocks[a].Instrs {
			if len(in.T) != 1 {
				continue
			}
			t := in.T[0]
			if _, ok := old[t]; !ok {
				old[t] = e.load(t)
				vars = append(vars, t)
			}
		}
	}
	res := [2]map[int]value{{}, {}}
	for k, a := range d.arm {
		if a < 0 {
			continue
		}
		blk := e.f.Blocks[a]
		prev := e.curBlock
		for ii, in := range blk.Instrs {
			e.curBlock = blk
			if e.l.p6() {
				e.p6Mark(p6Site{in: p6RangeSite(blk, ii, in)})
			}
			e.instr(blk, ii, in)
		}
		e.curBlock = prev
		assigned := map[int]bool{}
		for _, in := range blk.Instrs {
			if len(in.T) == 1 {
				assigned[in.T[0]] = true
			}
		}
		for _, v := range vars {
			if assigned[v] {
				res[k][v] = e.load(v)
				e.store(v, old[v]) // the other arm reads the state before this one
			}
		}
	}
	if e.l.p6() {
		e.p6Mark(p6Site{term: &b.Term, blk: d.at})
	}
	e.emit("; lr7.select") // for the IR fixtures
	for _, v := range vars {
		tv, fv := old[v], old[v]
		if x, ok := res[0][v]; ok {
			tv = x
		}
		if x, ok := res[1][v]; ok {
			fv = x
		}
		r := e.reg()
		e.emit("%s = select i1 %s, %s %s, %s %s", r, c.reg, tv.ty, tv.reg, fv.ty, fv.reg)
		e.store(v, value{reg: r, ty: tv.ty})
	}
	e.emit("br label %%%s", blockLabel(d.join))
}

// constScalar: a literal or TRUE / FALSE.
func constScalar(in *oir.Instr) bool {
	switch x := in.Src.(type) {
	case *parse.IntLiteral, *parse.RealLiteral:
		return true
	case *parse.IdentExpr:
		return x.Name.Name == "TRUE" || x.Name.Name == "FALSE"
	}
	return false
}

// compareOp: a comparison of two scalars, which makes no check.
func (e *oirEmitter) compareOp(in *oir.Instr) bool {
	x, ok := in.Src.(*parse.BinaryExpr)
	if !ok || in.What != "binary" || len(in.Args) != 2 {
		return false
	}
	switch x.Op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ:
		return true
	}
	return false
}
