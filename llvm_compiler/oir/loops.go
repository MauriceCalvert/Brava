package oir

// Counted loops, versioned (docs/implement/ir_codegen_review.md item 6,
// finding #2331; the rules LR3a, LR4 and LR6 of the loop rules).
//
// A `for` loop over a range or a List whose body is pure and whose run-time
// checks can all be decided before or after the loop is built twice:
//
//	P:      ...; it = iter:iterator src         (as built)
//	        pre-tests (one block each; any false: Head, the loop as built)
//	FPre:   snapshots of the scalars the loop writes; it' = iter:iterator src
//	FHead.. the fast copy: the loop's blocks, on it', its checks discharged
//	        (Instr.NoCheck) and its panic arms gone
//	D:      post-tests of the accumulators (any false: R)
//	        all true: Exit
//	R:      the snapshots restored; goto Head
//	Head..  the loop as built: the replay
//
// The replay starts from the state the loop was entered with (the iterator
// `it` was never advanced, the scalars are restored, the lists and every
// counted value were never written: the body is pure), so it raises, if the
// specified loop raises, the same panic at the same site with the same
// record. A pre-test that holds makes every check it covers pass on every
// iteration; a post-test that holds makes every check it covers pass at
// every iteration (loopsAcc: the accumulator's partial sums lie between its
// first and its last value, which are in range). Neither test can wrap: the
// accumulator is bounded by the trip count (prim:lr-trip).
//
// The pass runs on the function as built, before Insert: the two copies are
// ordinary OIR, so Insert gives each its landings and drops, and Validate
// checks both. It runs on `for` loops over a plain range or a List only; a
// loop it does not version is reported with the first reason (LoopNote).

import (
	"math/big"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// LoopOptions are the unit's facts the pass needs.
type LoopOptions struct {
	// Tasks: the unit starts tasks, so a loop's back edge is a preemption
	// point (lowerer.preemptPoint). The fast copy of a loop holds none per
	// iteration: it runs in chunks of exactly the iterations the budget has
	// left and charges each chunk (section 3 of the loop rules; the chunk
	// ops of apply). A loop whose form has no chunk keeps its per-iteration
	// point and is not versioned.
	Tasks bool
	// Debug: a debug build (a debugger steps the source loop).
	Debug bool
	// Runtime: the language runtime's own code, which keeps its loops.
	Runtime bool
	// Instance: a generic instance, whose types the pass reads from the
	// generic body (it keeps its loops).
	Instance bool
	// Core: the unit is a library of the language (the interval analysis,
	// LR8, runs on user units only until it has been measured on Core).
	Core bool
	// NoIntervals: no interval analysis (-loops=shapes).
	NoIntervals bool
}

// LoopNote is the pass's report on one loop: it was versioned, or Code says
// why it was kept as specified.
type LoopNote struct {
	Src       parse.Node
	Code      string
	Versioned bool
}

// VersionLoops versions the eligible loops of fn (built by bl) and reports
// each loop it saw.
func (bl *Builder) VersionLoops(fn *Func, o LoopOptions) []LoopNote {
	var notes []LoopNote
	if len(fn.Loops) == 0 {
		return nil
	}
	global := ""
	switch {
	case o.Runtime:
		global = "runtime"
	case o.Instance:
		global = "generic-instance"
	case o.Debug:
		global = "debug-build"
	case fn.Decl == nil:
		global = "no-source"
	case fn.Decl.Yields:
		global = "generator"
	case hasNestedFuncDecl(fn.Decl):
		global = "nested-function"
	}
	loops := append([]*Loop(nil), fn.Loops...)
	for _, lp := range loops {
		if lp.Src == nil {
			continue
		}
		code := global
		var plan *loopPlan
		if code == "" {
			plan, code = bl.analyzeLoop(fn, lp, o)
		}
		if plan != nil && o.Tasks && !(plan.interval && len(plan.extra) == 0) && !plan.chunkable() {
			// no chunk for this form: the per-iteration point stays
			notes = append(notes, LoopNote{Src: lp.Src, Code: "task-unit"})
			continue
		}
		if plan != nil {
			if plan.interval && len(plan.extra) == 0 {
				plan.applyInPlace()
			} else {
				plan.chunk = o.Tasks
				plan.apply()
			}
			notes = append(notes, LoopNote{Src: lp.Src, Versioned: true})
			continue
		}
		notes = append(notes, LoopNote{Src: lp.Src, Code: code})
	}
	return notes
}

func hasNestedFuncDecl(fd *parse.FunctionDecl) bool {
	found := false
	parse.Walk(fd, func(x parse.Node) {
		if _, ok := x.(*parse.NestedFuncStmt); ok {
			found = true
		}
	})
	return found
}

// ---- analysis ------------------------------------------------------------

// loopPlan is a loop to version: its blocks, its tests and its marks.
type loopPlan struct {
	fn  *Func
	lp  *Loop
	pre int          // the block that enters the loop
	in  map[int]bool // the loop's blocks

	list   bool // a List walk (else a range `lo..hi`)
	lo, hi int  // the range's bounds, when a range
	src    int  // the List walked, when a list
	elem   *check.TypeInfo

	// a `while` loop: guard is its counted shape (`v < bound`, `v <= bound`)
	while bool
	guard *loopGuard
	// constants the guard's bound is read from, defined in the loop's head:
	// copied into the block before the loop for the tests
	hoist []*Instr
	// foldCbr: the blocks whose branch tests a position's presence, which a
	// pre-test decides: the fast copy takes the present arm
	foldCbr map[int]int
	// the lists whose width the fast copy assumes, with their element types
	tagLists []tagList
	// index tests: the lists indexed by the loop's position, with the offset
	// the index adds to it (lr-index), or by the guard (lr-gpos)
	idxLists  []idxTest
	gposLists []idxTest
	// accumulators
	accs []*accumulator
	// stores: the loop writes a list (its decisions are all pre-tests)
	stores bool
	// LR8 (intervals.go): the tests of S, the preconditions the intervals need
	// (none: the checks are dropped in place)
	extra    []*Instr
	interval bool
	// chunk: the unit starts tasks, so the fast copy runs in chunks and
	// charges the scheduler's budget per chunk (apply)
	chunk      bool
	chunkVars  [2]int // the budget and the chunk's length
	chunkFound int
	// the fast copy's marks, by the original instruction
	noCheck    map[*Instr]bool
	widthKnown map[*Instr]bool
	// chain terminators: the block of each accumulator update's test, and
	// the target the fast copy takes (the else arm)
	armTerm map[int]int
}

type tagList struct {
	v    int
	elem *check.TypeInfo
}

// idxTest is a list the loop indexes at the loop's position plus off.
type idxTest struct {
	v   int
	off int64
}

// loopGuard is the head of a `while v < bound` / `while v <= bound` loop: v
// is an accumulator that only grows, bound a value the loop does not change.
type loopGuard struct {
	v, bound int
	strict   bool
	readAt   map[*Instr]bool // the reads of v that an index test covers
}

// accumulator is a scalar `a` the loop updates only by `a = T'try(a + e)
// else panic`, with e never negative: its partial sums are monotone, so the
// post-test `final in T` decides every update's checks (and the pre-test
// `first in T` the lower end).
//
// Two variants need no post-test: a guarded accumulator (the loop's own
// head bounds it: v <= bound at every entry, so v stays below bound plus the
// largest step, a pre-test) and a real accumulator (a budget: the trip count
// times the largest addend keeps every partial sum inside the type, with a
// margin for the rounding; a pre-test).
type accumulator struct {
	a       int
	tryTI   *check.TypeInfo
	eHi     *big.Int // the sum of the updates' upper bounds, per iteration
	chains  []*accChain
	guarded bool
	// real: a Real accumulator; eAbs is the sum of its updates' magnitudes
	real bool
	eAbs float64
}

type accChain struct {
	bin, try, chk1, cp1, exists, unary, chk2, cp2 *Instr
	block                                         int // the block of the test
	arm, other                                    int
	// plain: `a = a + e`, a binding check after the arithmetic (no 'try):
	// bin, chk1, cp1 only
	plain bool
	right parse.Expr      // the addend's expression
	ti    *check.TypeInfo // the type the sum is checked against
}

// def is the instruction that rebinds the accumulator.
func (c *accChain) def() *Instr {
	if c.plain {
		return c.cp1
	}
	return c.cp2
}

func (c *accChain) instrs() []*Instr {
	var r []*Instr
	for _, x := range []*Instr{c.bin, c.try, c.chk1, c.cp1, c.exists, c.unary, c.chk2, c.cp2} {
		if x != nil {
			r = append(r, x)
		}
	}
	return r
}

type loopAnalysis struct {
	bl   *Builder
	fn   *Func
	lp   *Loop
	st   *parse.ForStmt
	plan *loopPlan
	lr8  bool // the interval analysis (intervals.go), not the shapes of loops_shapes.go

	preds   [][]int
	uses    map[int]int // uses of each variable in the function
	defsIn  map[int][]*Instr
	usesIn  map[int][]*Instr
	defsOut map[int]bool
	pre     int // the block that enters the loop

	iv      map[int]bool // the position variable and its copies (a `for`)
	posVars map[int]int  // a variable made present by a decided 'try: its list
	stores  map[*Instr]bool
	moves   map[*Instr]bool // the rebinding of a stored list
	interm  map[parse.Expr]bool
}

func (bl *Builder) analyzeLoop(fn *Func, lp *Loop, o LoopOptions) (*loopPlan, string) {
	a := &loopAnalysis{bl: bl, fn: fn, lp: lp}
	code := a.run()
	if code == "" {
		return a.plan, ""
	}
	// the shapes of the loop did not decide its checks: the intervals may
	// (LR8). The first reason is the one reported when they do not either.
	if !o.Core && !o.NoIntervals {
		b := &loopAnalysis{bl: bl, fn: fn, lp: lp, lr8: true}
		if c2 := b.run(); c2 == "" {
			return b.plan, ""
		}
	}
	return nil, code
}

// naturalLoop records the predecessors of every block and returns the loop's
// blocks: the natural loop of the back edge Cont -> Head.
func (a *loopAnalysis) naturalLoop() map[int]bool {
	fn, lp := a.fn, a.lp
	a.preds = make([][]int, len(fn.Blocks))
	for bi, b := range fn.Blocks {
		for _, t := range b.Succs() {
			a.preds[t] = append(a.preds[t], bi)
		}
	}
	in := map[int]bool{lp.Head: true}
	stack := []int{}
	if !in[lp.Cont] {
		in[lp.Cont] = true
		stack = append(stack, lp.Cont)
	}
	for len(stack) > 0 {
		b := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, p := range a.preds[b] {
			if !in[p] {
				in[p] = true
				stack = append(stack, p)
			}
		}
	}
	return in
}

func (a *loopAnalysis) run() string {
	fn, lp := a.fn, a.lp
	head := (*Block)(nil)
	if lp.Kind == LoopWhile {
		if lp.Cont < 0 || lp.Head < 0 || lp.Body < 0 {
			return "unrecorded"
		}
		head = fn.Blocks[lp.Head]
	} else {
		st, ok := lp.Src.(*parse.ForStmt)
		if !ok || lp.Iter == nil || lp.Next == nil || lp.Cont < 0 || lp.Head < 0 || lp.Body < 0 {
			return "unrecorded"
		}
		a.st = st
		if len(st.Vars()) != 1 || len(lp.Next.T) != 2 || len(lp.Iter.T) != 1 {
			return "multiple-variables"
		}
		if len(st.Invariants) > 0 {
			return "invariant"
		}
		head = fn.Blocks[lp.Head]
		if len(head.Instrs) != 1 || head.Instrs[0] != lp.Next || head.Term.Tag != TCbr || head.Term.X != lp.Next.T[0] ||
			len(head.Term.To) != 2 || head.Term.To[1] != lp.Exit {
			return "head-shape"
		}
	}
	in := a.naturalLoop()
	a.pre = -1
	for _, pb := range a.preds[lp.Head] {
		if !in[pb] {
			if a.pre >= 0 {
				return "several-entries"
			}
			a.pre = pb
		}
	}
	if a.pre < 0 || fn.Blocks[a.pre].Term.Tag != TGoto {
		return "entry-shape"
	}
	if fn.Blocks[lp.Cont].Term.Tag != TGoto || fn.Blocks[lp.Cont].Term.To[0] != lp.Head {
		return "cont-shape"
	}
	for bi := range in {
		if fn.Blocks[bi].Name == "dead" {
			return "dead-block"
		}
	}
	if len(in) > 64 {
		return "too-large"
	}
	a.plan = &loopPlan{fn: fn, lp: lp, pre: a.pre, in: in, noCheck: map[*Instr]bool{}, widthKnown: map[*Instr]bool{}, armTerm: map[int]int{},
		while: lp.Kind == LoopWhile, foldCbr: map[int]int{}}
	if lp.Kind == LoopFor {
		if code := a.source(); code != "" {
			return code
		}
	}
	// uses and definitions
	a.uses = map[int]int{}
	a.defsIn = map[int][]*Instr{}
	a.usesIn = map[int][]*Instr{}
	a.defsOut = map[int]bool{}
	for _, pr := range fn.Params {
		a.defsOut[pr.V] = true
	}
	for bi, b := range fn.Blocks {
		for _, x := range b.Instrs {
			seen := map[int]bool{}
			for _, ar := range x.Args {
				a.uses[ar.V]++
				if in[bi] && !seen[ar.V] {
					seen[ar.V] = true
					a.usesIn[ar.V] = append(a.usesIn[ar.V], x)
				}
			}
			for _, t := range x.T {
				if in[bi] {
					a.defsIn[t] = append(a.defsIn[t], x)
				} else {
					a.defsOut[t] = true
				}
			}
		}
		switch b.Term.Tag {
		case TCbr, TSwitch, TPanic:
			a.uses[b.Term.X]++
		case TRet:
			for _, x := range b.Term.Xs {
				a.uses[x]++
			}
		}
	}
	if a.lr8 {
		return a.intervals()
	}
	if code := a.body(); code != "" {
		return code
	}
	return ""
}

// source classifies the iterated source: a range literal `lo..hi` of two
// scalars, or a List of word-slot-able scalars.
func (a *loopAnalysis) source() string {
	p, lp, st, fn := a.plan, a.lp, a.st, a.fn
	// a `step` is a second operand of the iterator (checked when the iteration
	// starts, which the fast copy's own iterator repeats without raising: the
	// iterator of the loop as built has already passed it)
	nargs := 1
	if st.Step != nil {
		nargs = 2
	}
	if len(lp.Iter.Args) != nargs || lp.Iter.Args[0].M != Val || (nargs == 2 && lp.Iter.Args[1].M != Val) {
		return "source-form"
	}
	if nargs == 2 && (fn.Vars[lp.Iter.Args[1].V].Kind.Ref) {
		return "step"
	}
	s := lp.Iter.Args[0].V
	if _, isRange := st.Iter.(*parse.RangeExpr); isRange {
		var def *Instr
		for _, b := range fn.Blocks {
			for _, x := range b.Instrs {
				for _, t := range x.T {
					if t == s {
						if def != nil {
							return "source-form"
						}
						def = x
					}
				}
			}
		}
		if def == nil || def.Class != CPrim || def.What != "range" || len(def.Args) != 2 {
			return "source-form"
		}
		for _, ar := range def.Args {
			if fn.Vars[ar.V].Kind.Ref || ar.M != Val {
				return "source-form"
			}
		}
		p.lo, p.hi = def.Args[0].V, def.Args[1].V
		return ""
	}
	ti := a.bl.cr.TypeOf[st.Iter]
	if ti == nil || ti.Kind != check.TkSequence || check.IsBounded(ti) {
		return "source-form"
	}
	el := elemOf(ti)
	if !scalarSlotElem(el) {
		return "element-type"
	}
	if !fn.Vars[s].Kind.Ref {
		return "source-form"
	}
	p.list, p.src, p.elem = true, s, el
	return ""
}

// scalarSlotElem: an element held in a slot of the list as a plain scalar.
func scalarSlotElem(et *check.TypeInfo) bool {
	if et == nil || check.IsWide(et) || check.IsRangeValue(et) {
		return false
	}
	switch et.Kind {
	case check.TkBoolean, check.TkIntegral, check.TkCountable, check.TkReal, check.TkChar, check.TkByte, check.TkRange:
		return true
	}
	return false
}

// intBounds are a bounded integer type's bounds.
func intBounds(ti *check.TypeInfo) (lo, hi *big.Int, ok bool) {
	if ti == nil {
		return nil, nil, false
	}
	if ti.Kind == check.TkRange && !ti.BoundsUnresolved() {
		return big.NewInt(ti.Low), big.NewInt(ti.High), true
	}
	if ti.Kind == check.TkByte {
		return big.NewInt(0), big.NewInt(255), true
	}
	if lo, hi, ok := check.ExactBounds(ti); ok {
		return lo, hi, true
	}
	return nil, nil, false
}

var two62 = new(big.Int).Lsh(big.NewInt(1), 62)

// matchChain recognises one accumulator update from its binary operation:
//
//	t1 = binary a e            ; a + e, raising
//	t2 = call 'try(t1)         ; T'try
//	check:range t2 ; n = copy t2
//	u1 = exists n ; u2 = unary(not) u1 ; cbr u2 arm other      (arm: panic, constant)
//	other...: check:range n ; a = copy n
func (a *loopAnalysis) matchChain(bin *Instr, bi int) (*accChain, string) {
	fn := a.fn
	var right parse.Expr
	switch x := bin.Src.(type) {
	case *parse.BinaryExpr:
		if x.Op == scan.PLUS {
			right = x.Right
		}
	case *parse.CompoundAssignStmt:
		if x.Op == scan.PLUS_EQ {
			right = x.RHS
		}
	}
	if right == nil || len(bin.Args) != 2 || len(bin.T) != 1 {
		return nil, "arithmetic-check"
	}
	t1 := bin.T[0]
	ch := &accChain{bin: bin, block: -1, right: right}
	acc := bin.Args[0].V
	if a.uses[t1] == 2 {
		// the plain form: the sum is range-checked at its binding
		for bj := range a.plan.in {
			b := fn.Blocks[bj]
			for k, y := range b.Instrs {
				if y.Op == IOp && y.Class == CCheck && y.What == "range" && len(y.Args) == 1 && y.Args[0].V == t1 && k+1 < len(b.Instrs) {
					c := b.Instrs[k+1]
					if c.Op == ICopy && len(c.Args) == 1 && c.Args[0].V == t1 && len(c.T) == 1 && c.T[0] == acc {
						ch.chk1, ch.cp1 = y, c
					}
				}
			}
		}
		if ch.chk1 == nil {
			return nil, "arithmetic-check"
		}
		var lhs parse.Expr
		switch st := ch.cp1.Src.(type) {
		case *parse.NameBindStmt:
			lhs = st.LHS
		case *parse.CompoundAssignStmt:
			lhs = st.LHS
		}
		if lhs == nil {
			return nil, "arithmetic-check"
		}
		ch.plain, ch.ti = true, a.bl.cr.TypeOf[lhs]
		return ch, ""
	}
	if a.uses[t1] != 1 {
		return nil, "arithmetic-check"
	}
	for bj := range a.plan.in {
		for _, y := range fn.Blocks[bj].Instrs {
			if y.Op == IOp && y.Class == CCall && len(y.Args) == 1 && y.Args[0].V == t1 {
				ch.try = y
			}
		}
	}
	if ch.try == nil || !ch.try.Raise || len(ch.try.T) != 1 {
		return nil, "arithmetic-check"
	}
	call, ok := ch.try.Src.(*parse.CallExpr)
	if !ok || check.TryAttrCall(call) == nil || check.PositionTypeCall(check.TryAttrCall(call).X) != nil {
		return nil, "arithmetic-check"
	}
	if optTI := a.bl.cr.TypeOf[call]; optTI != nil && optTI.Kind == check.TkRef {
		ch.ti = optTI.Elem
	}
	t2 := ch.try.T[0]
	if a.uses[t2] != 2 {
		return nil, "arithmetic-check"
	}
	var n int = -1
	for bj := range a.plan.in {
		b := fn.Blocks[bj]
		for k, y := range b.Instrs {
			if y.Op == IOp && y.Class == CCheck && y.What == "range" && len(y.Args) == 1 && y.Args[0].V == t2 {
				ch.chk1 = y
				if k+1 < len(b.Instrs) {
					c := b.Instrs[k+1]
					if c.Op == ICopy && len(c.Args) == 1 && c.Args[0].V == t2 && len(c.T) == 1 {
						ch.cp1, n = c, c.T[0]
					}
				}
			}
		}
	}
	if ch.chk1 == nil || ch.cp1 == nil || a.uses[n] != 3 || len(a.defsIn[n]) != 1 {
		return nil, "arithmetic-check"
	}
	for bj := range a.plan.in {
		b := fn.Blocks[bj]
		for k, y := range b.Instrs {
			if y.Op == IOp && y.Class == CPrim && y.What == "exists" && len(y.Args) == 1 && y.Args[0].V == n && len(y.T) == 1 {
				ch.exists = y
				u1 := y.T[0]
				if a.uses[u1] != 1 || k+1 >= len(b.Instrs) {
					return nil, "arithmetic-check"
				}
				un := b.Instrs[k+1]
				ux, isU := un.Src.(*parse.UnaryExpr)
				if un.Op != IOp || un.Class != CPrim || un.What != "unary" || !isU || ux.Op != scan.KW_NOT || len(un.Args) != 1 ||
					un.Args[0].V != u1 || len(un.T) != 1 || len(b.Instrs) != k+2 {
					return nil, "arithmetic-check"
				}
				ch.unary = un
				u2 := un.T[0]
				if a.uses[u2] != 1 || b.Term.Tag != TCbr || b.Term.X != u2 || len(b.Term.To) != 2 {
					return nil, "arithmetic-check"
				}
				ch.block, ch.arm, ch.other = bj, b.Term.To[0], b.Term.To[1]
			}
		}
	}
	if ch.exists == nil || ch.block < 0 || a.plan.in[ch.arm] || !a.plan.in[ch.other] || !a.constantPanicArm(ch.arm) {
		return nil, "arithmetic-check"
	}
	// the second check and the binding of the accumulator
	for bj := range a.plan.in {
		b := fn.Blocks[bj]
		for k, y := range b.Instrs {
			if y.Op == IOp && y.Class == CCheck && y.What == "range" && len(y.Args) == 1 && y.Args[0].V == n {
				ch.chk2 = y
				if k+1 < len(b.Instrs) {
					c := b.Instrs[k+1]
					if c.Op == ICopy && len(c.Args) == 1 && c.Args[0].V == n && len(c.T) == 1 && c.T[0] == acc {
						ch.cp2 = c
					}
				}
			}
		}
	}
	if ch.chk2 == nil || ch.cp2 == nil || ch.chk1 == ch.chk2 {
		return nil, "arithmetic-check"
	}
	return ch, ""
}

// constantPanicArm: a block that raises a record made of a constant.
func (a *loopAnalysis) constantPanicArm(bi int) bool {
	b := a.fn.Blocks[bi]
	if b.Term.Tag != TPanic || len(b.Instrs) != 2 {
		return false
	}
	c, r := b.Instrs[0], b.Instrs[1]
	return c.Op == IConst && r.Op == IOp && r.Class == CRecv && r.What == "panic-record" && len(r.Args) == 1 &&
		len(c.T) == 1 && r.Args[0].V == c.T[0] && len(r.T) == 1 && b.Term.X == r.T[0]
}

// addChain files a recognised update under its accumulator.
func (a *loopAnalysis) addChain(ch *accChain) string {
	p, fn := a.plan, a.fn
	acc := ch.bin.Args[0].V
	e := ch.bin.Args[1].V
	if fn.Vars[acc].Kind.Ref || fn.Vars[acc].Name == "" || fn.Vars[e].Kind.Ref || acc == e {
		return "accumulator-form"
	}
	if ch.ti != nil && ch.ti.Kind == check.TkReal {
		return a.addRealChain(ch)
	}
	iv, ok := a.addendInterval(ch.right)
	if !ok || iv.Lo.Sign() < 0 {
		return "addend-sign" // a signed addend: the partial sums are not monotone
	}
	if _, _, ok := intBounds(ch.ti); !ok {
		return "accumulator-type"
	}
	var cur *accumulator
	for _, ac := range p.accs {
		if ac.a == acc {
			cur = ac
		}
	}
	if cur == nil {
		cur = &accumulator{a: acc, tryTI: ch.ti, eHi: new(big.Int)}
		p.accs = append(p.accs, cur)
	} else if cur.tryTI != ch.ti {
		return "accumulator-type"
	}
	cur.eHi.Add(cur.eHi, iv.Hi)
	cur.chains = append(cur.chains, ch)
	if !ch.plain {
		p.armTerm[ch.block] = ch.arm
	}
	for _, c := range ch.instrs() {
		p.noCheck[c] = true
	}
	return ""
}

// checkAccs: every use and definition of an accumulator in the loop is in
// its chains.
func (a *loopAnalysis) checkAccs() string {
	p := a.plan
	for _, ac := range p.accs {
		defs := map[*Instr]bool{}
		for _, ch := range ac.chains {
			defs[ch.def()] = true
		}
		if len(a.defsIn[ac.a]) != len(defs) {
			return "accumulator-defs"
		}
		for _, d := range a.defsIn[ac.a] {
			if !defs[d] {
				return "accumulator-defs"
			}
		}
		binaries := map[*Instr]bool{}
		for _, ch := range ac.chains {
			binaries[ch.bin] = true
		}
		// a Real accumulator and a guarded one stay inside their type at every
		// step (a pre-test decides it): they may be read anywhere
		anywhere := ac.real || (p.while && p.guard != nil && p.guard.v == ac.a)
		for _, u := range a.usesIn[ac.a] {
			if anywhere {
				if binaries[u] && u.Args[1].V == ac.a {
					return "accumulator-reads"
				}
				continue
			}
			if !binaries[u] || u.Args[0].V != ac.a || u.Args[1].V == ac.a {
				return "accumulator-reads"
			}
		}
		if ac.real {
			continue
		}
		// the fast accumulator must not wrap the word: the bound on the
		// trip count (prim:lr-trip)
		lo, hi, ok := intBounds(ac.tryTI)
		if !ok {
			return "accumulator-type"
		}
		m := new(big.Int).Abs(lo)
		if h := new(big.Int).Abs(hi); h.Cmp(m) > 0 {
			m = h
		}
		room := new(big.Int).Sub(two62, m)
		if room.Sign() <= 0 {
			return "accumulator-unbounded"
		}
		limit := new(big.Int).Set(two62)
		if ac.eHi.Sign() > 0 {
			limit.Div(room, ac.eHi)
		}
		if limit.Sign() <= 0 {
			return "accumulator-unbounded"
		}
		if !limit.IsInt64() {
			limit.SetInt64(1 << 62)
		}
		_ = limit
	}
	return ""
}

// tripLimit is the largest trip count that keeps every accumulator's
// partial sums inside the word (2^62 headroom).
func (p *loopPlan) tripLimit() int64 {
	best := int64(1) << 62
	for _, ac := range p.accs {
		if ac.real || ac.guarded {
			continue
		}
		lo, hi, _ := intBounds(ac.tryTI)
		m := new(big.Int).Abs(lo)
		if h := new(big.Int).Abs(hi); h.Cmp(m) > 0 {
			m = h
		}
		room := new(big.Int).Sub(two62, m)
		limit := new(big.Int).Set(two62)
		if ac.eHi.Sign() > 0 {
			limit.Div(room, ac.eHi)
		}
		if limit.IsInt64() && limit.Int64() < best {
			best = limit.Int64()
		}
	}
	return best
}

// ---- the transformation --------------------------------------------------

// instrCopy is a shallow copy of an instruction with its own slices.
func instrCopy(x *Instr) *Instr {
	c := *x
	c.T = append([]int(nil), x.T...)
	c.Args = append([]Arg(nil), x.Args...)
	c.Pos = append([]int(nil), x.Pos...)
	return &c
}

// addendInterval is the interval of an addend: the checker's, or for the
// variable of an enclosing or over a range lo..hi (whose variable the
// checker leaves untyped) the hull of the bounds' intervals. The variable never
// leaves lo..hi: the loop assigns it once per trip and nothing else assigns it.
func (a *loopAnalysis) addendInterval(e parse.Expr) (check.IntInterval, bool) {
	if iv, ok := check.IntIntervalOf(a.bl.cr, e); ok {
		return iv, true
	}
	id, ok := e.(*parse.IdentExpr)
	if !ok {
		return check.IntInterval{}, false
	}
	sym := a.bl.cr.Refs[id]
	if sym == nil {
		return check.IntInterval{}, false
	}
	fs, ok := sym.Decl.(*parse.ForStmt)
	if !ok || len(fs.Vars()) != 1 || len(fs.More) != 0 {
		return check.IntInterval{}, false
	}
	rg, ok := fs.Iter.(*parse.RangeExpr)
	if !ok {
		return check.IntInterval{}, false
	}
	lo, ok1 := check.IntIntervalOf(a.bl.cr, rg.Low)
	hi, ok2 := check.IntIntervalOf(a.bl.cr, rg.High)
	if !ok1 || !ok2 {
		return check.IntInterval{}, false
	}
	return check.IntInterval{Lo: lo.Lo, Hi: hi.Hi, Runtime: true}, true
}
