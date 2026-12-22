package oir

// The shapes the loop pass versions (loops.go): the classification of a
// loop's instructions. Every raising instruction of the loop is decided by
// a test before the loop (a pre-test), by a test after it (a post-test of a
// pure loop, replayed when it fails) or by the checker's own interval; a
// loop with one that is not stays as built.
//
//	for loops   over a range (a step too) or a List of scalars
//	while loops with a counted guard `v < bound`, `v <= bound`: v only grows
//	            (an accumulator) and bound is not changed by the loop
//	events      an accumulator update (post-test, or pre-test for a guarded or
//	            a Real accumulator), a position `Position(xs)'try(i)` whose
//	            index is the loop's position (or the guard) plus a constant,
//	            an element read or store at such a position, arithmetic the
//	            checker's interval keeps in the word
//
// A loop whose decisions are all pre-tests may store into a list: its fast
// copy raises nothing, so there is nothing to replay.

import (
	"math"
	"math/big"
	"sort"
	"strconv"
	"strings"

	"bravac/check"
	"bravac/parse"
	"bravac/scan"
)

// body checks the loop's instructions and classifies the checks.
func (a *loopAnalysis) body() string {
	p, fn, lp := a.plan, a.fn, a.lp
	var blocks []int
	for bi := range p.in {
		blocks = append(blocks, bi)
	}
	sort.Ints(blocks)
	// the position: the element variable and its copies
	a.iv = map[int]bool{}
	a.posVars = map[int]int{}
	a.stores = map[*Instr]bool{}
	a.moves = map[*Instr]bool{}
	if lp.Kind == LoopFor {
		a.iv[lp.Next.T[1]] = true
		for changed := true; changed; {
			changed = false
			for _, bi := range blocks {
				for _, x := range fn.Blocks[bi].Instrs {
					if x.Op == ICopy && len(x.T) == 1 && len(x.Args) == 1 && a.iv[x.Args[0].V] && !a.iv[x.T[0]] &&
						len(a.defsIn[x.T[0]]) == 1 && !a.defsOut[x.T[0]] {
						a.iv[x.T[0]] = true
						changed = true
					}
				}
			}
		}
	}
	if p.while {
		if code := a.guard(); code != "" {
			return code
		}
	}
	chained := map[*Instr]bool{}
	// the stores, and the rebinding of the list each makes
	for _, bi := range blocks {
		b := fn.Blocks[bi]
		for k, x := range b.Instrs {
			if x.Op == IOp && x.Class == CUpdate && x.What == "store-element" {
				if len(x.T) != 1 || len(x.Args) != 3 || k+1 >= len(b.Instrs) {
					return "store-form"
				}
				y := b.Instrs[k+1]
				if y.Op != IMove || len(y.Args) != 1 || len(y.T) != 1 || y.Args[0].V != x.T[0] || y.T[0] != x.Args[0].V || a.uses[x.T[0]] != 1 {
					return "store-form"
				}
				a.stores[x] = true
				a.moves[y] = true
			}
		}
	}
	// the positions
	for _, bi := range blocks {
		for _, x := range fn.Blocks[bi].Instrs {
			if x.Op != IOp || x.Class != CCall {
				continue
			}
			call, ok := x.Src.(*parse.CallExpr)
			if !ok {
				continue
			}
			if at := check.TryAttrCall(call); at != nil && check.PositionTypeCall(at.X) != nil {
				if code := a.posTry(x, bi, call, at, chained); code != "" {
					return code
				}
			}
		}
	}
	// the accumulator updates first (they consume instructions); then the
	// arithmetic the checker's own interval keeps in the word
	for _, bi := range blocks {
		for _, x := range fn.Blocks[bi].Instrs {
			if x.Op == IOp && x.Class == CPrim && x.What == "binary" && x.Raise && !chained[x] {
				ch, code := a.matchChain(x, bi)
				if ch == nil {
					if a.staticSafe(x) {
						p.noCheck[x] = true
						continue
					}
					return code
				}
				for _, c := range ch.instrs() {
					chained[c] = true
				}
				if code := a.addChain(ch); code != "" {
					return code
				}
			}
		}
	}
	if code := a.checkAccs(); code != "" {
		return code
	}
	if p.while {
		g := p.guard
		found := false
		for _, ac := range p.accs {
			if ac.a == g.v && !ac.real {
				ac.guarded, found = true, true
			}
		}
		if !found {
			return "guard-not-accumulator"
		}
		for _, ac := range p.accs {
			if !ac.guarded {
				return "while-accumulator"
			}
		}
		if code := a.guardReadsOK(); code != "" {
			return code
		}
	}
	for _, bi := range blocks {
		b := fn.Blocks[bi]
		for _, x := range b.Instrs {
			switch x.Op {
			case IConst:
			case ICopy, IMove:
				if a.moves[x] {
					break
				}
				if len(x.T) != 1 || len(x.Args) != 1 || fn.Vars[x.T[0]].Kind.Ref || fn.Vars[x.Args[0].V].Kind.Ref {
					return "ref-operation"
				}
			case IDrop:
				return "drop"
			case IOp:
				switch {
				case chained[x]:
				case x == lp.Next:
				case x.Class == CPrim && x.What == "preempt":
				case x.Class == CPrim && (x.What == "binary" || x.What == "unary" || x.What == "exists" || x.What == "modular"):
					if x.Raise && !p.noCheck[x] {
						return "arithmetic-check"
					}
				case x.Class == CGet && x.What == "index":
					if code := a.index(x); code != "" {
						return code
					}
				case x.Class == CUpdate && x.What == "store-element":
					if code := a.store(x); code != "" {
						return code
					}
				case x.Class == CIter:
					return "nested-loop"
				case x.Class == CCheck:
					return "check:" + x.What
				default:
					return a.refusal(x)
				}
			}
			if x.Raise && !chained[x] && !p.noCheck[x] && x != lp.Next && !(x.Class == CPrim && x.What == "preempt") {
				return "raise:" + x.Class.String() + ":" + x.What
			}
		}
		// the terminator: normal edges stay in the loop (or leave at the head)
		t := b.Term
		switch t.Tag {
		case TGoto:
			if !p.in[t.To[0]] {
				return "exit-edge"
			}
		case TCbr:
			for k, to := range t.To {
				if p.in[to] {
					continue
				}
				if bi == lp.Head && to == lp.Exit && k == 1 {
					continue
				}
				if o, ok := p.armTerm[bi]; ok && to == o {
					continue // the accumulator update's arm
				}
				return "exit-edge"
			}
		default:
			return "exit-edge"
		}
	}
	// the iterator's list: unchanged in the loop
	if p.list {
		if len(a.defsIn[p.src]) != 0 {
			return "list-rebound"
		}
		p.tagLists = addTag(p.tagLists, tagList{p.src, p.elem})
		p.widthKnown[lp.Next] = true
	}
	p.stores = len(a.stores) > 0
	if p.stores {
		for _, ac := range p.accs {
			if !ac.guarded && !ac.real {
				return "store-with-post-test"
			}
		}
	}
	if len(p.noCheck) == 0 && len(p.accs) == 0 && !p.list {
		return "nothing-to-do"
	}
	if len(p.noCheck) == 0 && len(p.accs) == 0 {
		return "nothing-to-do" // a list walk with no check to discharge
	}
	return ""
}

// refusal is the code of an instruction the pass does not model: its class and
// operation, and for a call the leaf note of its callee (-loop-report).
func (a *loopAnalysis) refusal(x *Instr) string {
	if call, ok := x.Src.(*parse.CallExpr); ok && x.Class == CCall {
		return fmtCode(x) + a.bl.leafNote(call)
	}
	return fmtCode(x)
}

func fmtCode(x *Instr) string { return x.Class.String() + ":" + x.What }

func addTag(ts []tagList, t tagList) []tagList {
	for _, o := range ts {
		if o.v == t.v {
			return ts
		}
	}
	return append(ts, t)
}

func addIdx(ts []idxTest, t idxTest) []idxTest {
	for _, o := range ts {
		if o == t {
			return ts
		}
	}
	return append(ts, t)
}

// guard classifies the head of a `while`: `v < bound` or `v <= bound`, v an
// accumulator (checked once the updates are known) and bound a value the
// loop does not change. The constants the head defines for the comparison are
// copied before the loop for the tests.
func (a *loopAnalysis) guard() string {
	p, fn, lp := a.plan, a.fn, a.lp
	head := fn.Blocks[lp.Head]
	if head.Term.Tag != TCbr || len(head.Term.To) != 2 || head.Term.To[1] != lp.Exit || !p.in[head.Term.To[0]] {
		return "head-shape"
	}
	var cmp *Instr
	consts := map[int]bool{}
	for _, x := range head.Instrs {
		switch {
		case x.Op == IConst && len(x.T) == 1:
			consts[x.T[0]] = true
			p.hoist = append(p.hoist, x)
		case x.Op == IOp && x.Class == CCheck && x.What == "invariant":
			return "invariant"
		case x.Op == IOp && x.Class == CPrim && x.What == "binary" && !x.Raise && cmp == nil && len(x.T) == 1 && x.T[0] == head.Term.X:
			cmp = x
		default:
			return "head-shape"
		}
	}
	if cmp == nil || len(cmp.Args) != 2 {
		return "head-shape"
	}
	bx, ok := cmp.Src.(*parse.BinaryExpr)
	if !ok || (bx.Op != scan.LT && bx.Op != scan.LTEQ) {
		return "guard-form"
	}
	v, bnd := cmp.Args[0].V, cmp.Args[1].V
	if v == bnd || fn.Vars[v].Kind.Ref || fn.Vars[bnd].Kind.Ref || consts[v] || fn.Vars[v].Name == "" {
		return "guard-form"
	}
	for _, d := range a.defsIn[bnd] {
		if !(d.Op == IConst && consts[bnd]) {
			return "guard-bound"
		}
	}
	if len(a.defsIn[v]) == 0 {
		return "guard-form"
	}
	p.guard = &loopGuard{v: v, bound: bnd, strict: bx.Op == scan.LT, readAt: map[*Instr]bool{}}
	return ""
}

// guardReadsOK: each read of the guard variable an index test covers happens
// before any update of it in its iteration, so it sees a value the head's
// comparison has bounded.
func (a *loopAnalysis) guardReadsOK() string {
	p := a.plan
	g := p.guard
	if len(g.readAt) == 0 {
		return ""
	}
	var defs []*Instr
	for _, ac := range p.accs {
		if ac.a == g.v {
			for _, ch := range ac.chains {
				defs = append(defs, ch.def())
			}
		}
	}
	where := map[*Instr]int{} // block of each instruction
	index := map[*Instr]int{}
	for bi := range p.in {
		for k, x := range a.fn.Blocks[bi].Instrs {
			where[x], index[x] = bi, k
		}
	}
	for r := range g.readAt {
		rb, ok := where[r]
		if !ok {
			return "index-order"
		}
		for _, d := range defs {
			db := where[d]
			if db == rb {
				if index[d] < index[r] {
					return "index-order"
				}
				continue
			}
			if a.reaches(db, rb) {
				return "index-order"
			}
		}
	}
	return ""
}

// reaches reports a path of the loop's normal edges, without the back edge,
// from block from to block to (from != to).
func (a *loopAnalysis) reaches(from, to int) bool {
	seen := map[int]bool{from: true}
	stack := []int{from}
	for len(stack) > 0 {
		b := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, s := range a.fn.Blocks[b].Succs() {
			if s == a.lp.Head || !a.plan.in[s] || seen[s] {
				continue
			}
			if s == to {
				return true
			}
			seen[s] = true
			stack = append(stack, s)
		}
	}
	return false
}

// listStable: the loop rebinds the list only by its own stores, which keep
// its count and its slot width.
func (a *loopAnalysis) listStable(v int) bool {
	if !a.fn.Vars[v].Kind.Ref {
		return false
	}
	for _, d := range a.defsIn[v] {
		if !a.moves[d] {
			return false
		}
	}
	return true
}

func intLit(e parse.Expr) (int64, bool) {
	lit, ok := e.(*parse.IntLiteral)
	if !ok || lit.UnitOne {
		return 0, false
	}
	v, err := strconv.ParseInt(strings.ReplaceAll(lit.Text, "_", ""), 0, 64)
	if err != nil || v > 1<<40 {
		return 0, false
	}
	return v, true
}

// affine reads an index variable as the loop's position (a `for` range) or
// its guard, plus a constant: the variable itself, or `base + k` / `base - k`
// with a literal k. reader is the instruction that reads the guard.
func (a *loopAnalysis) affine(v int, reader *Instr) (guard bool, off int64, read *Instr, ok bool) {
	p := a.plan
	if a.iv[v] {
		return false, 0, nil, !p.list
	}
	if p.guard != nil && v == p.guard.v {
		return true, 0, reader, true
	}
	defs := a.defsIn[v]
	if len(defs) != 1 || a.defsOut[v] {
		return false, 0, nil, false
	}
	d := defs[0]
	if d.Op != IOp || d.Class != CPrim || d.What != "binary" || len(d.Args) != 2 || len(d.T) != 1 {
		return false, 0, nil, false
	}
	bx, isB := d.Src.(*parse.BinaryExpr)
	if !isB || (bx.Op != scan.PLUS && bx.Op != scan.MINUS) {
		return false, 0, nil, false
	}
	k, isLit := intLit(bx.Right)
	if !isLit {
		return false, 0, nil, false
	}
	base := d.Args[0].V
	switch {
	case a.iv[base] && !p.list:
		guard = false
	case p.guard != nil && base == p.guard.v:
		guard, read = true, d
	default:
		return false, 0, nil, false
	}
	if bx.Op == scan.MINUS {
		k = -k
	}
	return guard, k, read, true
}

// addPosition files an index test: the list indexed at the position (or the
// guard) plus off.
func (a *loopAnalysis) addPosition(list int, guard bool, off int64, read *Instr) {
	p := a.plan
	if guard {
		p.gposLists = addIdx(p.gposLists, idxTest{list, off})
		if read != nil {
			p.guard.readAt[read] = true
		}
		return
	}
	p.idxLists = addIdx(p.idxLists, idxTest{list, off})
}

// posTry classifies `p = Position(xs)'try(i)` followed by a test of its
// presence: the pre-test of the index shows the position exists for every
// iteration (the list's count and the loop's range, or its guard), the
// try yields its operand, and the branch on its presence takes the present
// arm.
//
//	t = call 'try(xs, i) ; check:range t ; p = copy t ; u = exists p ; cbr u present absent
func (a *loopAnalysis) posTry(x *Instr, bi int, call *parse.CallExpr, at *parse.AttrExpr, chained map[*Instr]bool) string {
	p, fn := a.plan, a.fn
	pc := check.PositionTypeCall(at.X)
	if len(x.Args) != 2 || x.Args[0].M != Val || x.Args[1].M != Val || len(x.T) != 1 || !x.Raise || pc == nil || len(pc.Args) != 1 {
		return "position-form"
	}
	list, idx := x.Args[0].V, x.Args[1].V
	if !a.listStable(list) {
		return "position-list"
	}
	lti := a.bl.cr.TypeOf[pc.Args[0].Value]
	if lti == nil || lti.Kind != check.TkSequence || check.IsBounded(lti) || !scalarSlotElem(elemOf(lti)) {
		return "element-type"
	}
	guard, off, read, ok := a.affine(idx, x)
	if !ok || off > 1<<40 || off < -(1<<40) {
		return "non-affine-index"
	}
	t := x.T[0]
	b := fn.Blocks[bi]
	k := -1
	for i, y := range b.Instrs {
		if y == x {
			k = i
		}
	}
	// the three instructions after the try end the block: check, copy, exists
	if k < 0 || k+4 != len(b.Instrs) || a.uses[t] != 2 {
		return "position-form"
	}
	chk, cp, ex := b.Instrs[k+1], b.Instrs[k+2], b.Instrs[k+3]
	if chk.Op != IOp || chk.Class != CCheck || chk.What != "range" || len(chk.Args) != 1 || chk.Args[0].V != t {
		return "position-form"
	}
	if cp.Op != ICopy || len(cp.Args) != 1 || cp.Args[0].V != t || len(cp.T) != 1 || len(a.defsIn[cp.T[0]]) != 1 {
		return "position-form"
	}
	pv := cp.T[0]
	if ex.Op != IOp || ex.Class != CPrim || ex.What != "exists" || len(ex.Args) != 1 || ex.Args[0].V != pv || len(ex.T) != 1 || a.uses[ex.T[0]] != 1 {
		return "position-form"
	}
	if b.Term.Tag != TCbr || b.Term.X != ex.T[0] || len(b.Term.To) != 2 || !p.in[b.Term.To[0]] || !p.in[b.Term.To[1]] {
		return "position-form"
	}
	p.foldCbr[bi] = b.Term.To[0]
	chained[x], chained[chk] = true, true
	p.noCheck[x], p.noCheck[chk] = true, true
	a.posVars[pv] = list
	a.addPosition(list, guard, off, read)
	p.tagLists = addTag(p.tagLists, tagList{list, elemOf(lti)})
	return ""
}

// index classifies an element read `xs[i]` of a list the loop does not
// change (but by stores that keep its count): at the loop's own position,
// at a position a decided 'try made present, or at the guard.
func (a *loopAnalysis) index(x *Instr) string {
	p, fn := a.plan, a.fn
	if len(x.Args) != 2 || x.Args[0].M != Val || x.Args[1].M != Val || len(x.T) != 1 {
		return "index-form"
	}
	ix, ok := x.Src.(*parse.IndexExpr)
	if !ok {
		return "index-form"
	}
	xs, i := x.Args[0].V, x.Args[1].V
	if p.list {
		return "index-in-walk"
	}
	if !a.listStable(xs) || fn.Vars[x.T[0]].Kind.Ref {
		return "index-list"
	}
	ti := a.bl.cr.TypeOf[ix.Array]
	if ti == nil || ti.Kind != check.TkSequence || check.IsBounded(ti) || !scalarSlotElem(elemOf(ti)) {
		return "element-type"
	}
	if l, ok := a.posVars[i]; ok && l == xs {
		// a position the 'try's test made present
	} else {
		guard, off, read, ok := a.affine(i, x)
		if !ok {
			return "index-not-position"
		}
		a.addPosition(xs, guard, off, read)
	}
	p.noCheck[x] = true
	p.widthKnown[x] = true
	p.tagLists = addTag(p.tagLists, tagList{xs, elemOf(ti)})
	return ""
}

// store classifies `xs[i] = v` of a scalar element: the same positions as an
// element read.
func (a *loopAnalysis) store(x *Instr) string {
	p, fn := a.plan, a.fn
	xs, i, v := x.Args[0].V, x.Args[1].V, x.Args[2].V
	if p.list || x.Args[0].M != Consume || x.Args[1].M != Val || x.Args[2].M != Consume || fn.Vars[v].Kind.Ref {
		return "store-form"
	}
	var lhs parse.Expr
	switch st := x.Src.(type) {
	case *parse.NameBindStmt:
		lhs = st.LHS
	case *parse.CompoundAssignStmt:
		lhs = st.LHS
	}
	ix, ok := lhs.(*parse.IndexExpr)
	if !ok || !a.listStable(xs) {
		return "store-form"
	}
	ti := a.bl.cr.TypeOf[ix.Array]
	if ti == nil || ti.Kind != check.TkSequence || check.IsBounded(ti) || !scalarSlotElem(elemOf(ti)) {
		return "element-type"
	}
	if l, ok := a.posVars[i]; ok && l == xs {
	} else {
		guard, off, read, ok := a.affine(i, x)
		if !ok {
			return "store-not-position"
		}
		a.addPosition(xs, guard, off, read)
	}
	p.noCheck[x] = true
	p.tagLists = addTag(p.tagLists, tagList{xs, elemOf(ti)})
	return ""
}

// staticSafe: the checker's own interval keeps the operation's result in
// the word (an integer) or finite and inside the result type (a Real), for
// every operand its type allows.
func (a *loopAnalysis) staticSafe(x *Instr) bool {
	sx, ok := x.Src.(*parse.BinaryExpr)
	if !ok {
		return false
	}
	switch sx.Op {
	case scan.PLUS, scan.MINUS, scan.STAR:
	default:
		return false
	}
	cr := a.bl.cr
	ti := cr.TypeOf[sx]
	if ti != nil && ti.Kind == check.TkReal {
		if check.IsSingle(ti) || ti.HardwareName != "" {
			return false
		}
		lo, hi, ok := realIntervalOf(cr, sx)
		if !ok || math.Abs(lo) > 1e300 || math.Abs(hi) > 1e300 {
			return false
		}
		// a result bound to a type lies in it (R-02-FLOAT-INF); an operand of
		// another operation is only finite
		if ti.HasRealBounds && !a.intermediate(sx) && (lo < ti.RealLow || hi > ti.RealHigh) {
			return false
		}
		return true
	}
	iv, ok := check.IntIntervalOf(cr, sx)
	if !ok {
		return false
	}
	return iv.Lo.Cmp(new(big.Int).Neg(two62)) >= 0 && iv.Hi.Cmp(two62) <= 0
}

// realIntervalOf is a worst-case interval of a Real expression: literals,
// values of a bounded Real type, `+ - *` and negation, each end moved one
// ulp outward after every operation (every operation rounds to nearest, so
// the computed result lies inside).
func realIntervalOf(cr *check.CheckResult, e parse.Expr) (lo, hi float64, ok bool) {
	fin := func(v float64) bool { return !math.IsNaN(v) && !math.IsInf(v, 0) }
	out := func(l, h float64) (float64, float64, bool) {
		l, h = math.Nextafter(l, math.Inf(-1)), math.Nextafter(h, math.Inf(1))
		return l, h, fin(l) && fin(h)
	}
	switch x := e.(type) {
	case *parse.RealLiteral:
		v, err := strconv.ParseFloat(strings.ReplaceAll(x.Text, "_", ""), 64)
		if err != nil || !fin(v) {
			return 0, 0, false
		}
		return v, v, true
	case *parse.IntLiteral:
		v, err := strconv.ParseInt(strings.ReplaceAll(x.Text, "_", ""), 0, 64)
		if err != nil || v > 1<<52 || v < -(1<<52) {
			return 0, 0, false
		}
		return float64(v), float64(v), true
	case *parse.UnaryExpr:
		if x.Op != scan.MINUS {
			return 0, 0, false
		}
		l, h, ok := realIntervalOf(cr, x.X)
		return -h, -l, ok
	case *parse.BinaryExpr:
		al, ah, ok1 := realIntervalOf(cr, x.Left)
		bl, bh, ok2 := realIntervalOf(cr, x.Right)
		if !ok1 || !ok2 {
			return 0, 0, false
		}
		switch x.Op {
		case scan.PLUS:
			return out(al+bl, ah+bh)
		case scan.MINUS:
			return out(al-bh, ah-bl)
		case scan.STAR:
			c := []float64{al * bl, al * bh, ah * bl, ah * bh}
			l, h := c[0], c[0]
			for _, v := range c[1:] {
				l, h = math.Min(l, v), math.Max(h, v)
			}
			return out(l, h)
		}
		return 0, 0, false
	}
	ti := cr.TypeOf[e]
	if ti == nil || ti.Kind != check.TkReal || !ti.HasRealBounds || check.IsSingle(ti) || ti.HardwareName != "" ||
		!fin(ti.RealLow) || !fin(ti.RealHigh) {
		return 0, 0, false
	}
	return ti.RealLow, ti.RealHigh, true
}

// addRealChain files an update of a Real accumulator `a = T'try(a + e)`:
// its partial sums are decided by a budget (a pre-test): the trip count times
// the largest magnitude of e keeps them inside T with a margin for the
// rounding, which the fast copy makes exactly as the loop as built does.
func (a *loopAnalysis) addRealChain(ch *accChain) string {
	p := a.plan
	acc := ch.bin.Args[0].V
	ti := ch.ti
	if check.IsSingle(ti) || !ti.HasRealBounds || ti.HardwareName != "" ||
		math.IsInf(ti.RealLow, 0) || math.IsInf(ti.RealHigh, 0) || math.IsNaN(ti.RealLow) || math.IsNaN(ti.RealHigh) {
		return "accumulator-type"
	}
	lo, hi, ok := realIntervalOf(a.bl.cr, ch.right)
	if !ok {
		return "addend-unbounded"
	}
	var cur *accumulator
	for _, ac := range p.accs {
		if ac.a == acc {
			cur = ac
		}
	}
	if cur == nil {
		cur = &accumulator{a: acc, tryTI: ti, real: true}
		p.accs = append(p.accs, cur)
	} else if cur.tryTI != ti || !cur.real {
		return "accumulator-type"
	}
	cur.eAbs += math.Max(math.Abs(lo), math.Abs(hi))
	cur.chains = append(cur.chains, ch)
	if !ch.plain {
		p.armTerm[ch.block] = ch.arm
	}
	for _, c := range ch.instrs() {
		p.noCheck[c] = true
	}
	return ""
}

// budget is the pre-test of a Real accumulator: with n the trip count (at
// most 2^40), acc0 - n*M >= FLo and acc0 + n*M <= FHi, where the bounds are
// the type's, drawn in by the rounding of at most n additions
// (n * 2^-53 of the largest magnitude, 2^-10 of it here).
func (ac *accumulator) budget() (flo, fhi, fm float64) {
	t := ac.tryTI
	mx := math.Max(math.Abs(t.RealLow), math.Abs(t.RealHigh))
	delta := mx / 1024
	return t.RealLow + delta, t.RealHigh - delta, ac.eAbs
}

// maxTrips is the trip count the budget allows at most.
const maxTrips = int64(1) << 40

// intermediate reports whether e is an operand of an operator, a unary
// minus or the right side of a compound assignment of the function: an
// intermediate result is not checked against its type's range (R-02-ARITH-5,
// R-02-FLOAT-INF; lower/intermediates.go marks the same operands).
func (a *loopAnalysis) intermediate(e parse.Expr) bool {
	if a.interm == nil {
		a.interm = map[parse.Expr]bool{}
		if a.fn.Decl != nil {
			parse.Walk(a.fn.Decl, func(n parse.Node) {
				switch x := n.(type) {
				case *parse.CompoundAssignStmt:
					if x.Op != scan.AMP_EQ {
						a.interm[x.RHS] = true
					}
				case *parse.BinaryExpr:
					if x.Op == scan.KW_AND || x.Op == scan.KW_OR || x.Op == scan.KW_XOR {
						return
					}
					a.interm[x.Left], a.interm[x.Right] = true, true
				case *parse.UnaryExpr:
					if x.Op == scan.MINUS {
						a.interm[x.X] = true
					}
				}
			})
		}
	}
	return a.interm[e]
}
