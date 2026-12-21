package prove

import (
	"fmt"
	"math/big"
	"strings"
)

// Flow is where control goes out of a statement: on to the next one, or to
// the enclosing loop's next iteration or exit (Proof.lean `Flow`).
type Flow struct {
	Fall   AState
	FallOK bool
	Next   []fstate
	Exits  []fstate
	// F: the relational facts of Fall (finding #701): kept by declarations,
	// assignments, loans, the end of a block, an `if` and a `case`; every
	// other construct drops them.
	F Facts
}

// fstate: an analysis state with its relational facts (Lean `AFState`), the
// state a `next` or an `exit` leaves with (finding #1332).
type fstate struct {
	S AState
	F Facts
}

var flowStop = Flow{}

func (a Flow) merge(b Flow) Flow {
	f, ok := joinOpt(a.Fall, b.Fall, a.FallOK, b.FallOK)
	return Flow{f, ok, append(append([]fstate{}, a.Next...), b.Next...), append(append([]fstate{}, a.Exits...), b.Exits...), nil}
}

func (f Flow) outer(n int) Flow {
	out := Flow{FallOK: f.FallOK}
	if f.FallOK {
		out.Fall = f.Fall.outer(n)
	}
	for _, s := range f.Next {
		out.Next = append(out.Next, fstate{S: s.S.outer(n)})
	}
	for _, s := range f.Exits {
		out.Exits = append(out.Exits, fstate{S: s.S.outer(n)})
	}
	return out
}

// outerK: the flow of a branch seen from the enclosing state st (Lean
// `Flow.outerK`, `AFState.outerIn`): every state back to st's bindings, its
// facts over the popped bindings eliminated (`popFacts`) and the facts over
// st's variables kept.
func (f Flow) outerK(st AState) Flow {
	n := len(st)
	out := Flow{FallOK: f.FallOK}
	if f.FallOK {
		out.Fall = f.Fall.outer(n)
		out.F = popFacts(f.F, f.Fall, st)
	}
	for _, s := range f.Next {
		out.Next = append(out.Next, fstate{S: s.S.outer(n), F: popFacts(s.F, s.S, st)})
	}
	for _, s := range f.Exits {
		out.Exits = append(out.Exits, fstate{S: s.S.outer(n), F: popFacts(s.F, s.S, st)})
	}
	return out
}

// mergeK: two flows at the same depth, the fall states joined with their facts
// (Lean `Flow.mergeK`, `joinFall`): where only one falls through its facts
// stay, where both do the facts both hold.
func (a Flow) mergeK(b Flow) Flow {
	f, ok := joinOpt(a.Fall, b.Fall, a.FallOK, b.FallOK)
	out := Flow{Fall: f, FallOK: ok,
		Next:  append(append([]fstate{}, a.Next...), b.Next...),
		Exits: append(append([]fstate{}, a.Exits...), b.Exits...)}
	switch {
	case a.FallOK && b.FallOK:
		out.F = joinFacts(a.F, b.F)
	case a.FallOK:
		out.F = a.F
	case b.FallOK:
		out.F = b.F
	}
	return out
}

func fallTo(st AState) Flow { return Flow{Fall: st, FallOK: true} }

// flatten: every statement, nested ones included, in order.
func flatten(b []*Stmt) []*Stmt {
	var out []*Stmt
	for _, s := range b {
		out = append(out, s)
		switch s.K {
		case SCond:
			out = append(out, flatten(s.Then)...)
			out = append(out, flatten(s.Else)...)
		case SCase:
			for _, a := range s.Arms {
				out = append(out, flatten(a.Body)...)
			}
		case SWhile, SWith, SMapTake:
			out = append(out, flatten(s.Body)...)
		case SWithMatch:
			out = append(out, flatten(s.Then)...)
			out = append(out, flatten(s.Else)...)
		case STry:
			out = append(out, flatten(s.Body)...)
			for _, h := range s.Hs {
				out = append(out, flatten(h.Body)...)
			}
		case SOpaqueBlock:
			out = append(out, flatten(s.Body)...)
		}
	}
	return out
}

// assignedIn: variables a block assigns or lends, at any depth.
func assignedIn(b []*Stmt) []string {
	var out []string
	for _, s := range flatten(b) {
		switch s.K {
		case SAssign:
			out = append(out, s.X)
		case SLoanCall:
			for _, a := range s.Args {
				if a.Loan {
					out = append(out, a.X)
				}
			}
		case SMapRelease, SMapClear, SMapPut, SMapTake:
			out = append(out, s.X)
		case SMapMerge:
			out = append(out, s.X, s.Dst)
		case SOpaque:
			out = append(out, s.Assigns...)
		}
	}
	return out
}

// ---- lists a loop only grows (finding #820, R-10-LOOP-5) ------------------------

// growSafe: a block rebinds x only by x = append(x, _), at any depth: never
// another assignment, a loan or an opaque statement that assigns it (Lean
// `growSafe`).
func growSafe(x string, b []*Stmt) bool {
	for _, s := range flatten(b) {
		switch s.K {
		case SAssign:
			if s.X == x && !(isPrim(s.E, "append", 2) && s.E.Args[0].K == EVar && s.E.Args[0].X == x) {
				return false
			}
		case SLoanCall:
			for _, a := range s.Args {
				if a.Loan && a.X == x {
					return false
				}
			}
		case SMapRelease, SMapClear, SMapPut, SMapTake, SWithMatch:
			if s.X == x {
				return false
			}
		case SMapMerge:
			if s.X == x || s.Dst == x {
				return false
			}
		case SOpaque:
			if contains(s.Assigns, x) {
				return false
			}
		}
	}
	return true
}

// growSet: the variables a loop body assigns only by growing them (Lean `growSet`).
func growSet(body []*Stmt) []string {
	var out []string
	for _, x := range assignedIn(body) {
		if growSafe(x, body) {
			out = append(out, x)
		}
	}
	return out
}

// growAV: a collection's length at the head, at least the entry's lower bound
// and at most the havocked value's upper bound (Lean `AVal.grow`).
func growAV(old, n *AVal) *AVal {
	if old.K == AColl && n.K == AColl {
		return acoll(Itv{Lo: old.I.Lo, Hi: n.I.Hi}, n.Elem)
	}
	return n
}

// loopHead0: the head of every iteration of a loop entered in st: what the
// body assigns is havocked, except that a list it only grows keeps its entry
// length as a lower bound (Lean `loopHead0`).
func loopHead0(st AState, body []*Stmt) AState {
	h := st.havoc(assignedIn(body))
	g := growSet(body)
	for i, b := range h {
		if contains(g, b.X) {
			b.V = growAV(st.get(b.X), b.V)
			h[i] = b
		}
	}
	return h
}

// ---- the trip-count rule (R-10-INVARIANT-1, findings #451, #483, #484) ------------

func tripDir(down bool, i Itv) Itv {
	if down {
		return i.neg()
	}
	return i
}

type counted struct {
	pre  []*Stmt
	h    *Expr
	i    string
	k    *big.Int
	down bool
}

func isIntVal(e *Expr) bool { return e.K == EVal && e.V.K == VInt }

// countedLoop recognises a counted loop body: pre, then the exit test and
// the step.
func countedLoop(body []*Stmt) (counted, bool) {
	n := len(body)
	if n < 2 {
		return counted{}, false
	}
	step, test := body[n-1], body[n-2]
	pre := body[:n-2]
	if step.K != SAssign || test.K != SCond || len(test.Then) != 1 || test.Then[0].K != SExit || len(test.Else) != 0 {
		return counted{}, false
	}
	se, tc := step.E, test.E
	if !isPrim(tc, "lt", 2) {
		return counted{}, false
	}
	i := step.X
	switch {
	case isPrim(se, "add", 2) && se.Args[0].K == EVar && isIntVal(se.Args[1]):
		if se.Args[0].X == i && tc.Args[1].K == EVar && tc.Args[1].X == i && se.Args[1].V.N.Sign() > 0 && !contains(assignedIn(pre), i) {
			return counted{pre, tc.Args[0], i, se.Args[1].V.N, false}, true
		}
	case isPrim(se, "sub", 2) && se.Args[0].K == EVar && isIntVal(se.Args[1]):
		if se.Args[0].X == i && tc.Args[0].K == EVar && tc.Args[0].X == i && se.Args[1].V.N.Sign() > 0 && !contains(assignedIn(pre), i) {
			return counted{pre, tc.Args[1], i, se.Args[1].V.N, true}, true
		}
	}
	return counted{}, false
}

type acc struct {
	a      string
	e      *Expr
	g      bool // subtracted
	before []*Stmt
}

func cat(a, b []*Stmt) []*Stmt { return append(append([]*Stmt{}, a...), b...) }

// accTop: the additive updates among a block's statements, each its
// variable's only assignment there.
func accTop(before, ss []*Stmt) []acc {
	var out []acc
	for idx, s := range ss {
		bef := cat(before, ss[:idx])
		after := ss[idx+1:]
		if s.K == SAssign && (isPrim(s.E, "add", 2) || isPrim(s.E, "sub", 2)) && s.E.Args[0].K == EVar && s.E.Args[0].X == s.X {
			if !contains(assignedIn(bef), s.X) && !contains(assignedIn(after), s.X) {
				out = append(out, acc{s.X, s.E.Args[1], s.E.Op.Op == "sub", bef})
			}
		}
	}
	return out
}

// twoWay: the two blocks of a statement that runs exactly one of them when it
// completes, as an `if` runs one branch: the branches of a `cond`, or the arms
// of the optional `case` the translation of a narrowing `if x?` emits
// (`case x [some b => T, none => E]`, or `[none => T, some b => E]` for
// `if not x?`), the binder b declared only for its own arm (Lean `twoWay`,
// finding #2249).
func twoWay(s *Stmt) ([]*Stmt, []*Stmt, bool) {
	switch s.K {
	case SCond:
		return s.Then, s.Else, true
	case SCase:
		if len(s.Arms) == 2 {
			a0, a1 := s.Arms[0], s.Arms[1]
			if (a0.Pat.K == PSome && a1.Pat.K == PNone) || (a0.Pat.K == PNone && a1.Pat.K == PSome) {
				return a0.Body, a1.Body, true
			}
		}
	}
	return nil, nil, false
}

// condTop: the additive updates at the top of a branch of an `if` (or of an
// arm of a narrowing optional `case`, twoWay) among a block's statements, or
// (recursively) a conditional update of such a branch, the variable assigned
// nowhere else in the block (nor in the other branch): each pass adds an
// increment or 0 (Lean `condTop`, findings #876, #880, #2249).
func condTop(before, ss []*Stmt) []acc {
	var out []acc
	for idx, s := range ss {
		bef := cat(before, ss[:idx])
		after := ss[idx+1:]
		t, f, ok := twoWay(s)
		if !ok {
			continue
		}
		for _, br := range [][2][]*Stmt{{t, f}, {f, t}} {
			for _, q := range append(accTop(nil, br[0]), condTop(nil, br[0])...) {
				if !contains(assignedIn(br[1]), q.a) && !contains(assignedIn(bef), q.a) && !contains(assignedIn(after), q.a) {
					out = append(out, acc{q.a, q.e, q.g, cat(bef, q.before)})
				}
			}
		}
	}
	return out
}

// condAccs: the conditional updates of a counted loop's body before its test,
// at its top or at the top of a `for` element arm (Lean `condAccs`).
func condAccs(ss []*Stmt) []acc {
	var out []acc
	for idx, s := range ss {
		before := ss[:idx]
		after := ss[idx+1:]
		if x, arm, ok := forEachCase(s); ok {
			for _, q := range condTop(nil, arm) {
				if !contains(assignedIn(before), q.a) && !contains(assignedIn(after), q.a) && q.a != x {
					out = append(out, acc{q.a, q.e, q.g, cat(before, q.before)})
				}
			}
			continue
		}
		for _, q := range condTop(before, []*Stmt{s}) {
			if !contains(assignedIn(after), q.a) {
				out = append(out, q)
			}
		}
	}
	return out
}

// forEachCase recognises `case item [NONE => panic, x => arm]`.
func forEachCase(s *Stmt) (string, []*Stmt, bool) {
	if s.K != SCase || len(s.Arms) != 2 {
		return "", nil, false
	}
	a0, a1 := s.Arms[0], s.Arms[1]
	if a0.Pat.K != PNone || len(a0.Body) != 1 || a0.Body[0].K != SPanic || a1.Pat.K != PSome {
		return "", nil, false
	}
	return a1.Pat.Binder, a1.Body, true
}

// accumulators: the additive updates of a counted loop's body before its test.
func accumulators(ss []*Stmt) []acc {
	var out []acc
	for idx, s := range ss {
		before := ss[:idx]
		after := ss[idx+1:]
		if x, arm, ok := forEachCase(s); ok {
			for _, q := range accTop(nil, arm) {
				if !contains(assignedIn(before), q.a) && !contains(assignedIn(after), q.a) && q.a != x {
					out = append(out, acc{q.a, q.e, q.g, cat(before, q.before)})
				}
			}
			continue
		}
		for _, q := range accTop(before, []*Stmt{s}) {
			if !contains(assignedIn(after), q.a) {
				out = append(out, q)
			}
		}
	}
	return out
}

// hasPosition: a type with a position inside (Lean `Ty.hasPosition`).
func hasPosition(t *Ty) bool {
	if t == nil {
		return false
	}
	switch t.K {
	case TPosition:
		return true
	case TRecord, TUnion:
		for _, f := range t.Fields {
			if hasPosition(f.Ty) {
				return true
			}
		}
	case TOpt, TList, TSet, TIter:
		return hasPosition(t.Elem)
	case TMap:
		return hasPosition(t.Key) || hasPosition(t.Val)
	case TFn:
		for _, p := range t.Params {
			if hasPosition(p) {
				return true
			}
		}
		return hasPosition(t.Result)
	}
	return false
}

// declTops: the typed declarations at the top level of the statements before
// an update, of names those statements never assign and of types with no
// position, each pushed with its declared range (Lean `declTops`, finding
// #876): a declaration binds a value of its type, kept while nothing assigns it.
func declTops(before []*Stmt, st AState) AState {
	asg := assignedIn(before)
	for _, s := range before {
		if s.K == SDecl && !contains(asg, s.X) && !hasPosition(s.Ty) {
			st = st.push(s.X, s.Ty, topOf(s.Ty))
		}
	}
	return st
}

func accStep(head0 AState, q acc) Itv {
	return tripDir(q.g, peval(declTops(q.before, head0.forget(append([]string{q.a}, assignedIn(q.before)...))), q.e).itv())
}

// specLen: the length R-10-INVARIANT-1 gives a collection iterated by
// `for x in c`: for a parameter, what the function's require alone says.
func specLen(fn *Fn, c string) Itv {
	isParam := false
	for _, p := range fn.Params {
		if p.Name == c {
			isParam = true
		}
	}
	if !isParam {
		return itvLen
	}
	var st AState
	for _, q := range fn.Params {
		st = st.push(q.Name, q.Ty, topOf(q.Ty))
	}
	if s, ok := assumeAll(st, fn.Require); ok {
		st = s
	}
	v := st.get(c)
	if v.K == AColl || v.K == ADict {
		return v.I
	}
	return itvLen
}

func forEachSpec(fn *Fn, pre []*Stmt, h *Expr) (Itv, bool) {
	if len(pre) < 2 || pre[0].K != SLoanCall {
		return Itv{}, false
	}
	if _, _, ok := forEachCase(pre[1]); !ok {
		return Itv{}, false
	}
	if isPrim(h, "sub", 2) && isPrim(h.Args[0], "count", 1) && h.Args[0].Args[0].K == EVar && isIntVal(h.Args[1]) && h.Args[1].V.N.Cmp(bi(1)) == 0 {
		return specLen(fn, h.Args[0].Args[0].X).sub(ptI(1)), true
	}
	if isIntVal(h) && boundedForm(pre[2:], h.V.N) {
		return pt(h.V.N), true
	}
	return itvTop, true
}

// boundedForm: the statements of a `for x in c` over a bounded source
// between the element `case` and the counted test (Lean `boundedForm`): the
// count test `if count(c) - 1 < k exit`, then `if b < k panic`, `b` the
// counted test's bound `N - 1` (R-10-INVARIANT-1, R-17-BOUNDED-2).
func boundedForm(rest []*Stmt, b *big.Int) bool {
	if len(rest) != 2 {
		return false
	}
	a, p := rest[0], rest[1]
	if a.K != SCond || len(a.Then) != 1 || a.Then[0].K != SExit || len(a.Else) != 0 {
		return false
	}
	if p.K != SCond || len(p.Then) != 1 || p.Then[0].K != SPanic || len(p.Else) != 0 {
		return false
	}
	ae, pe := a.E, p.E
	if !isPrim(ae, "lt", 2) || ae.Args[1].K != EVar || !isPrim(ae.Args[0], "sub", 2) ||
		!isPrim(ae.Args[0].Args[0], "count", 1) || ae.Args[0].Args[0].Args[0].K != EVar ||
		!isIntVal(ae.Args[0].Args[1]) || ae.Args[0].Args[1].V.N.Cmp(bi(1)) != 0 {
		return false
	}
	return isPrim(pe, "lt", 2) && isIntVal(pe.Args[0]) && pe.Args[0].V.N.Cmp(b) == 0 &&
		pe.Args[1].K == EVar && pe.Args[1].X == ae.Args[1].X
}

func tripBound(fn *Fn, head0 AState, c counted) Itv {
	t := peval(head0.forget(assignedIn(c.pre)), c.h).itv()
	if s, ok := forEachSpec(fn, c.pre, c.h); ok {
		t = t.join(s)
	}
	return tripDir(c.down, t)
}

func toNat(n *big.Int) *big.Int {
	if n.Sign() < 0 {
		return bi(0)
	}
	return n
}

func tripMax(fn *Fn, st0, head0 AState, c counted) *big.Int {
	v := st0.get(c.i)
	if v.K != ANum {
		return nil
	}
	lo, hi := tripDir(c.down, v.I).Lo, tripBound(fn, head0, c).Hi
	if lo == nil || hi == nil {
		return nil
	}
	return toNat(add(ediv(sub(hi, lo), c.k), bi(1)))
}

func tripMin(fn *Fn, st0, head0 AState, c counted) *big.Int {
	v := st0.get(c.i)
	if v.K != ANum {
		return nil
	}
	hi, lo := tripDir(c.down, v.I).Hi, tripBound(fn, head0, c).Lo
	if lo == nil || hi == nil {
		return nil
	}
	return toNat(add(ediv(sub(lo, hi), c.k), bi(2)))
}

// tripHead: the head of a counted loop, each accumulator narrowed to
// init + J * (E ∪ 0).
func tripHead(fn *Fn, st0, head0 AState, body []*Stmt) (AState, bool) {
	c, ok := countedLoop(body)
	if !ok {
		return nil, false
	}
	J := tripMax(fn, st0, head0, c)
	if J == nil {
		return nil, false
	}
	accs := accumulators(c.pre)
	cds := condAccs(c.pre)
	if len(accs) == 0 && len(cds) == 0 {
		return nil, false
	}
	hd := head0
	// a conditional update adds an increment or 0 per pass: the same range
	for _, q := range append(append([]acc{}, accs...), cds...) {
		cur, init := head0.get(q.a), st0.get(q.a)
		if cur.K == ANum && init.K == ANum {
			r := init.I.add(accStep(head0, q).join(ptI(0)).scale(J))
			hd = hd.set(q.a, anum(cur.I.meet(r)))
		}
	}
	return hd, true
}

func stmtExitFree(s *Stmt) bool {
	switch s.K {
	case SExit:
		return false
	case SCond:
		return exitFreeB(s.Then) && exitFreeB(s.Else)
	case SCase:
		for _, a := range s.Arms {
			if !exitFreeB(a.Body) {
				return false
			}
		}
	case STry:
		if !exitFreeB(s.Body) {
			return false
		}
		for _, h := range s.Hs {
			if !exitFreeB(h.Body) {
				return false
			}
		}
	case SWith, SMapTake:
		return exitFreeB(s.Body)
	case SWithMatch:
		return exitFreeB(s.Then) && exitFreeB(s.Else)
	case SOpaqueBlock:
		return exitFreeB(s.Body)
	}
	return true
}

func exitFreeB(b []*Stmt) bool {
	for _, s := range b {
		if !stmtExitFree(s) {
			return false
		}
	}
	return true
}

// tripLeave narrows each accumulator where a counted loop with no other
// exit is left: init + u * E over m <= u <= J + 1.
func tripLeave(fn *Fn, st0, head0 AState, body []*Stmt) func(AState) AState {
	return func(s AState) AState {
		c, ok := countedLoop(body)
		if !ok {
			return s
		}
		J, m := tripMax(fn, st0, head0, c), tripMin(fn, st0, head0, c)
		if J == nil || m == nil || !exitFreeB(c.pre) {
			return s
		}
		for _, q := range accumulators(c.pre) {
			cur, init := s.get(q.a), st0.get(q.a)
			if cur.K == ANum && init.K == ANum {
				s = s.set(q.a, anum(cur.I.meet(init.I.add(accStep(head0, q).scaleRange(m, add(J, bi(1)))))))
			}
		}
		// a conditional accumulator: at most J + 1 increments or zeros (Lean `tripExitNarrowC`)
		for _, q := range condAccs(c.pre) {
			cur, init := s.get(q.a), st0.get(q.a)
			if cur.K == ANum && init.K == ANum {
				s = s.set(q.a, anum(cur.I.meet(init.I.add(accStep(head0, q).join(ptI(0)).scale(add(J, bi(1)))))))
			}
		}
		return s
	}
}

// ---- loops -------------------------------------------------------------------------

func (fc *pcx) aloop(c *Expr, invs []*Expr, carry Facts, n int, body []*Stmt, head AState, isCounted bool, leave func(AState) AState) (Flow, *Unproven) {
	if _, err := aexpr(fc.withF(nil), head, c); err != nil {
		return Flow{}, err
	}
	fb := flowStop
	// the invariants' facts hold at every head (Lean `aloopBody`, `loopLeave`)
	invF := reqFacts(fc.prog, head, invs)
	if s, ok := refine(head, c, true); ok {
		var err *Unproven
		// the body knows the invariants' and the condition's facts (Lean `aloopBody`)
		if fb, err = fc.ablockF(s, append(append(append(Facts{}, carry...), invF...), condFacts(fc.prog, head, c, true)...), body); err != nil {
			return Flow{}, err
		}
	}
	fo := fb.outer(n)
	if isCounted && len(fo.Next) > 0 {
		return Flow{}, unproven("a counted loop left by `next`")
	}
	// each end of an iteration, with the facts over the loop's variables
	// (Lean `aloopTail` on `outerF`, finding #777)
	type end struct {
		st AState
		f  Facts
	}
	var ends []end
	if fo.FallOK {
		ends = append(ends, end{fo.Fall, fb.F.keepIn(fo.Fall)})
	}
	for _, s := range fb.Next {
		o := s.S.outer(n)
		ends = append(ends, end{o, s.F.keepIn(o)})
	}
	for _, e := range ends {
		// the entry facts carried to every head are kept by every iteration
		// (Lean `carryKept`)
		if !carryKept(carry, e.f) {
			return Flow{}, unproven("a loop's entry facts not kept by an iteration")
		}
		for _, inv := range invs {
			if !provenF(fc.prog, e.f, e.st, inv) {
				return Flow{}, unproven("AssertError: invariant %s after an iteration", ShowExpr(inv))
			}
		}
	}
	// the state the loop is left in (Lean `loopLeave`): where the condition fails at a
	// head, the invariants' facts and the negated condition's hold; joined with each
	// state left by an `exit` (narrowed by `leave`, its facts over the loop's variables)
	out, ok := refine(head, c, false)
	var outF Facts
	if ok {
		outF = append(append(append(Facts{}, carry...), invF...), condFacts(fc.prog, head, c, false)...)
	}
	for _, s := range fb.Exits {
		y := s.S.outer(n)
		yF := s.F.keepIn(y)
		y = leave(y)
		if ok {
			out, outF = out.join(y), joinFacts(outF, yF)
		} else {
			out, outF, ok = y, yF, true
		}
	}
	return Flow{Fall: out, FallOK: ok, F: outF}, nil
}

// bindFacts: the facts after binding x of type t to e (Lean `astmt .decl`,
// `assignF`): x = e and the call's ensure (eqFactsC), the length of a list
// copy (lenEqFacts), each of the defining facts summed with a fact that
// shares an atom of opposite sign (elimSteps, finding #996: the bound of e
// carried to x), and the facts that do not mention x.
func bindFacts(p *Program, x string, t *Ty, e *Expr, v *AVal, fs Facts) Facts {
	kept := fs.kill(x)
	lc := lenCallFacts(p, x, t, e)
	// the pivots are the length facts: a list's length carried to the
	// new name (Lean `bindFacts`)
	// and the bound of a linear e or a call's ensure carried to x, so that a
	// chain of copies `lo = a; hi = b` under `a <= b` gives `lo <= hi`
	// (finding #815)
	eq := append(eqFacts(p, x, e, v), callFacts(p, x, e)...)
	piv := append(append(Facts{}, lenEqFacts(x, t, e)...), lc...)
	if e.K == EVar || e.K == EField || e.K == ECall {
		piv = append(append(Facts{}, eq...), piv...)
	}
	out := eq
	out = append(out, lenEqFacts(x, t, e)...)
	out = append(out, lc...)
	out = append(out, elimSteps(piv, kept)...)
	out = append(out, projectedGroupFacts(x, t, e, kept)...)
	return append(out, kept...)
}

// projectedGroupFacts mirrors Lean projectionFacts for a group copied from a field.
func projectedGroupFacts(x string, t *Ty, e *Expr, fs Facts) Facts {
	if t == nil || t.K != TRecord || !confId(t) || e.K != EField || e.E.K != EVar || e.E.X == x {
		return nil
	}
	prefix := "." + e.X + "."
	var out Facts
	for _, f := range fs {
		copy := Lin{C: f.C, Ts: append([]term(nil), f.Ts...)}
		changed := false
		for i, term := range copy.Ts {
			a := term.A
			if a.X != e.E.X || !strings.HasPrefix(a.Path, prefix) || !allOkStep(a.steps()) {
				continue
			}
			a = atom{X: x, Path: a.Path[len(prefix)-1:]}
			if !numRen(atPath(t, a.steps())) {
				continue
			}
			copy.Ts[i].A = a
			changed = true
		}
		if changed {
			out = append(out, copy)
		}
	}
	return out
}

// loopCarry: the facts before a loop that mention nothing its body assigns,
// or a list it changes element by element only through its length (Lean
// `loopCarry`, `lenKept`, finding #996).
func loopCarry(fs Facts, body []*Stmt) Facts {
	for _, x := range assignedIn(body) {
		if lenKept(x, body) {
			fs = fs.onlyCount(x)
		} else {
			fs = fs.kill(x)
		}
	}
	return fs
}

// lenKept: the body changes x only element by element, `x[i] = v` (Lean
// `lenKept`).
func lenKept(x string, body []*Stmt) bool {
	for _, s := range flatten(body) {
		switch s.K {
		case SAssign:
			if s.X == x && !(isPrim(s.E, "update", 3) && s.E.Args[0].K == EVar && s.E.Args[0].X == x) {
				return false
			}
		case SLoanCall:
			for _, a := range s.Args {
				if a.Loan && a.X == x {
					return false
				}
			}
		case SMapRelease, SMapClear, SMapPut, SMapTake, SWithMatch:
			if s.X == x {
				return false
			}
		case SMapMerge:
			if s.X == x || s.Dst == x {
				return false
			}
		case SOpaque:
			if contains(s.Assigns, x) {
				return false
			}
		}
	}
	return true
}

// carryKept: every carried fact is among the facts an iteration ends with
// (Lean `carryKept`).
func carryKept(carry, fs Facts) bool {
	for _, h := range carry {
		in := false
		for _, f := range fs {
			if (stageLoopCands && keepsFact(h, f)) || (!stageLoopCands && sameLin(h, f)) {
				in = true
				break
			}
		}
		if !in {
			return false
		}
	}
	return true
}

// keepsFact: f says what h says, or more: the same terms and a constant at
// least h's (Lean `carryKept`'s comparison).
func keepsFact(h, f Lin) bool {
	if f.C.Cmp(h.C) < 0 || len(f.Ts) != len(h.Ts) {
		return false
	}
	for i := range f.Ts {
		if f.Ts[i].A != h.Ts[i].A || f.Ts[i].K.Cmp(h.Ts[i].K) != 0 {
			return false
		}
	}
	return true
}

// ensProj: the sums of two facts (combos), normalised, that read the
// variables names alone: a local eliminated between two facts (Lean
// `ensProj`, finding #996).
func ensProj(fs Facts, names []string) Facts {
	// the first maxProj kept facts of the eager list (Lean `ensProj`: combos, normalised, then
	// elimStep1, those over names, `take maxProj`), generated in the same order and stopped
	// when full, so the quadratic list is never built
	var k Facts
	full := func() bool { return len(k) >= maxProj }
	in := make(map[string]bool, len(names))
	for _, name := range names {
		in[name] = true
	}
	allowed := map[atom]bool{}
	keep := func(f Lin) {
		if full() {
			return
		}
		for _, term := range f.Ts {
			ok, seen := allowed[term.A]
			if !seen {
				ok = atomReadsNames(term.A, in)
				allowed[term.A] = ok
			}
			if !ok {
				return
			}
		}
		k = append(k, f)
	}
	all := make([]Lin, 0, len(fs))
	for _, f := range fs {
		if full() {
			return k
		}
		n := f.norm()
		all = append(all, n)
		keep(n)
	}
	for _, f := range fs {
		for _, g := range fs {
			if full() {
				return k
			}
			h := f.addNormalized(g)
			all = append(all, h)
			keep(h)
		}
	}
	for _, f := range all {
		if full() {
			return k
		}
		if t, ok := tightenNormalized(f); ok {
			keep(t.norm())
		}
	}
	for _, f := range elimStep1(fs, fs) {
		keep(f)
	}
	return k
}

// maxProj: Lean `maxProj`, the most facts ensProj keeps (finding #1354).
const maxProj = 64

// ---- statements ----------------------------------------------------------------------

// ensNames: the parameters and their 'old copies (Lean `ensNames`), bound at
// the ensure as at any return point.
func ensNames(fn *Fn) []string {
	var ns []string
	for _, q := range fn.Params {
		ns = append(ns, q.Name, q.Name+"'old")
	}
	return ns
}

// retFacts: the facts result = e at `return e` (Lean `retFacts`, finding #814
// (c)(3)(ii)): for a result type whose binding keeps the number (numRen) and
// an e linear over guarded atoms not mentioning result.
func retFacts(p *Program, st AState, t *Ty, e *Expr) Facts {
	fs := append(retFactsNum(p, st, t, e), retFactsQuot(p, t, e)...)
	fs = append(fs, retFactsLen(st, t, e)...)
	fs = append(fs, retFactsRec(p, st, t, e)...)
	fs = append(fs, retFactsNest(st, t, e)...)
	// `return f(...)`: the callee's ensure over its result, renamed to result (Lean
	// `retFacts`, finding #1353)
	return append(fs, lenCallFacts(p, "result", t, e)...)
}

// retFactsWith mirrors Lean's preservation of call facts when a returned
// variable binds without changing its value.
func retFactsWith(p *Program, st AState, t *Ty, e *Expr, facts Facts) Facts {
	out := retFacts(p, st, t, e)
	if !confId(t) {
		return out
	}
	var roots []string
	switch e.K {
	case EVar:
		roots = []string{e.X}
	case ERecord:
		for _, f := range e.Fields {
			if f.E.K == EField && f.E.X == f.Name && f.E.E != nil && f.E.E.K == EVar &&
				!contains(roots, f.E.E.X) {
				roots = append(roots, f.E.E.X)
			}
		}
	}
	for _, src := range roots {
		if src == "result" || isKey(src) {
			continue
		}
		fields := copiedFields(src, t, e)
		for _, f := range facts {
			if f.mentions("result") || !f.mentions(src) {
				continue
			}
			callOnly := true
			for _, tr := range f.Ts {
				if !tr.A.isCallA() || e.K == ERecord && tr.A.mentionsA(src) && !keepA(src, fields, tr.A) {
					callOnly = false
					break
				}
			}
			if !callOnly {
				continue
			}
			fact := Lin{C: f.C, Ts: append([]term(nil), f.Ts...)}
			for i, tr := range fact.Ts {
				steps := tr.A.steps()
				for j := 1; j < len(steps); j++ {
					if argBase(steps[j]) == src {
						steps[j] = renamedArg(steps[j], "result")
					}
				}
				fact.Ts[i].A = pathAtom(tr.A.X, steps)
			}
			out = append(out, fact)
		}
	}
	return out
}

// okStep: a field name that is an ordinary path step (Lean `okStep`).
func okStep(f string) bool {
	return f != callF && f != mulF && f != powF && f != powFm
}

// leafPaths: the field paths of a record type that end at a field of a
// non-record type, to depth n (Lean `leafPaths`; a field of the name is the
// first of that name).
func leafPaths(n int, t *Ty) [][]string {
	if n == 0 || t == nil || t.K != TRecord {
		return nil
	}
	var out [][]string
	for _, ft := range t.Fields {
		var tf *Ty
		for _, g := range t.Fields {
			if g.Name == ft.Name {
				tf = g.Ty
				break
			}
		}
		switch {
		case tf == nil:
		case tf.K == TRecord:
			for _, q := range leafPaths(n-1, tf) {
				out = append(out, append([]string{ft.Name}, q...))
			}
		default:
			out = append(out, []string{ft.Name})
		}
	}
	return out
}

// pathOf: the variable and field path an expression reads (Lean `pathOf`).
func pathOf(e *Expr) (string, []string, bool) {
	switch e.K {
	case EVar:
		return e.X, nil, true
	case EField:
		x, q, ok := pathOf(e.E)
		if !ok {
			return "", nil, false
		}
		return x, append(append([]string{}, q...), e.X), true
	}
	return "", nil, false
}

func pathAtom(x string, ps ...[]string) atom {
	path := ""
	for _, p := range ps {
		for _, f := range p {
			path += "." + f
		}
	}
	return atom{X: x, Path: path}
}

func allOkStep(ps []string) bool {
	for _, f := range ps {
		if !okStep(f) {
			return false
		}
	}
	return true
}

// retFactsNest: result.f.P = x.Q.P at `return T(..., f = x.Q, ...)` where
// field f is a group, for each numeric leaf path P of f's type the binding
// keeps (Lean `retFactsNest`, finding #1337).
func retFactsNest(st AState, t *Ty, e *Expr) Facts {
	if e.K != ERecord || t == nil || t.K != TRecord {
		return nil
	}
	var out Facts
	for _, ft := range t.Fields {
		var tf *Ty
		for _, g := range t.Fields {
			if g.Name == ft.Name {
				tf = g.Ty
				break
			}
		}
		var src *Expr
		for _, g := range e.Fields {
			if g.Name == ft.Name {
				src = g.E
				break
			}
		}
		if tf == nil || tf.K != TRecord || src == nil {
			continue
		}
		x, q, ok := pathOf(src)
		if !ok {
			continue
		}
		for _, pth := range leafPaths(4, tf) {
			t2 := atPath(tf, pth)
			if t2 == nil || x == "result" || !okStep(ft.Name) || !confId(t2) || !allOkStep(pth) || !allOkStep(q) {
				continue
			}
			sa := pathAtom(x, q, pth)
			if !numA(st, sa) {
				continue
			}
			r := linAtom(pathAtom("result", []string{ft.Name}, pth))
			l := linAtom(sa)
			out = append(out, r.sub(l), l.sub(r))
		}
	}
	return out
}

// retFactsRec records linear field expressions in a returned record and in
// constructed components of that record. The field binding preserves the value
// and the source expression cannot mention result (Lean retFactsRec).
func retFactsRec(p *Program, st AState, t *Ty, e *Expr) Facts {
	return retFactsRecAt(p, st, t, e, nil, 2)
}

func retFactsRecAt(p *Program, st AState, t *Ty, e *Expr, prefix []string, depth int) Facts {
	if depth == 0 || e.K != ERecord || t == nil || t.K != TRecord {
		return nil
	}
	var out Facts
	for _, ft := range t.Fields {
		var fe *Expr
		for _, g := range e.Fields {
			if g.Name == ft.Name {
				fe = g.E
				break
			}
		}
		var tf *Ty
		for _, g := range t.Fields {
			if g.Name == ft.Name {
				tf = g.Ty
				break
			}
		}
		if fe == nil || ft.Name == callF || ft.Name == mulF || ft.Name == powF || ft.Name == powFm {
			continue
		}
		path := append(append([]string{}, prefix...), ft.Name)
		if l, ok := linOf(p, fe); ok && confId(tf) && guarded(st, l) && !l.mentions("result") {
			r := linAtom(pathAtom("result", path))
			out = append(out, r.sub(l), l.sub(r))
		}
		out = append(out, retFactsRecAt(p, st, tf, fe, path, depth-1)...)
	}
	return out
}

// retFactsLen: count(result) = count(y) at `return y` of a list or string
// variable the state knows of (Lean `retFactsLen`, finding #996).
func retFactsLen(st AState, t *Ty, e *Expr) Facts {
	if isPrim(e, "append", 2) && e.Args[0].K == EVar {
		// `return append(y, w)`: count(result) = count(y) + 1 (Lean `retFactsLen`, finding #1357)
		y := e.Args[0].X
		if st.get(y).K == ATop || !lenRen(t) || y == "result" {
			return nil
		}
		d := linAtom(atom{"result", "." + countF}).sub(linAtom(atom{y, "." + countF}))
		return Facts{d.add(linConst(bi(-1))), d.scale(bi(-1)).add(linConst(bi(1)))}
	}
	if e.K != EVar || st.get(e.X).K == ATop {
		return nil
	}
	return lenEqFacts("result", t, e)
}

func retFactsNum(p *Program, st AState, t *Ty, e *Expr) Facts {
	if !numRen(t) {
		return nil
	}
	l, ok := linOf(p, e)
	if !ok || !guarded(st, l) || l.mentions("result") {
		return nil
	}
	r := linAtom(atom{X: "result"})
	return Facts{r.sub(l), l.sub(r)}
}

// retFactsQuot: the facts of `return quotient(y, c)` of a linear y by a
// positive literal c, for a result type whose binding keeps the number:
// c·result <= y <= c·result + c - 1 (Lean `retFactsQuot`, quotFacts at
// `result`, finding #756).
func retFactsQuot(p *Program, t *Ty, e *Expr) Facts {
	if !numRen(t) {
		return nil
	}
	return quotFacts(p, "result", e)
}

// retSplit: Lean `retSplit`, a `return e` of a Boolean result whose e is a
// computed condition (a primitive) is analysed as two returns (finding #1328).
func retSplit(t *Ty, e *Expr) bool {
	return t != nil && t.K == TBoolean && e != nil && (e.K == EPrim || e.K == ECall)
}

// copyAtom: a Boolean or enumeration field of a returned record whose value
// expression is a variable or a field of a variable (Lean `copyAtoms`).
type copyAtom struct {
	T *Ty
	A *Expr
}

// copyAtoms: Lean `copyAtoms`, the atoms a `return T(f = bx.f, ...)` copies into
// Boolean or enumeration fields of its record type (finding #1329), in the
// order of the type's fields; the first expression of a field's name is read.
func copyAtoms(t *Ty, e *Expr) []copyAtom {
	if t == nil || t.K != TRecord || e == nil || e.K != ERecord {
		return nil
	}
	var out []copyAtom
	for _, ft := range t.Fields {
		if ft.Ty.K != TBoolean && ft.Ty.K != TEnum {
			continue
		}
		for _, g := range e.Fields {
			if g.Name == ft.Name {
				if g.E.K == EVar || (g.E.K == EField && g.E.E.K == EVar) {
					out = append(out, copyAtom{ft.Ty, g.E})
				}
				break
			}
		}
	}
	return out
}

// atomAlts: Lean `atomAlts`, the states one per value a copied atom of type t can
// take: its two Boolean values (`refine` of the atom as a condition), or each
// literal of its enumeration (`refineBoolEq` of the atom and the literal); any
// other type is not split.
func atomAlts(t *Ty, a *Expr, st AState) []AState {
	var out []AState
	switch t.K {
	case TBoolean:
		for _, b := range []bool{true, false} {
			if s, ok := refine(st, a, b); ok {
				out = append(out, s)
			}
		}
		return out
	case TEnum:
		for _, k := range t.enumOrds() {
			lit := &Expr{K: EVal, V: &Val{K: VLit, Enum: t.Name, Ord: k}}
			if s, ok := refineBoolEq(st, a, lit, true); ok {
				out = append(out, s)
			}
		}
		return out
	}
	return []AState{st}
}

// maxRetAlts: Lean `maxRetAlts`, the most states a record return is split into.
const maxRetAlts = 64

// recAlts: Lean `recAlts`, the states a `return T(f = bx.f, ...)` is split into
// by the values of the atoms it copies, one atom after another; an atom whose
// split would pass maxRetAlts states is left unsplit.
func recAlts(st AState, t *Ty, e *Expr) []AState {
	sts := []AState{st}
	for _, ca := range copyAtoms(t, e) {
		var n []AState
		for _, s := range sts {
			n = append(n, atomAlts(ca.T, ca.A, s)...)
		}
		if len(n) <= maxRetAlts {
			sts = n
		}
	}
	return sts
}

// proveEnsures: obligation 4 at a normal return (Lean `proveEnsures`): each
// ensure proven from the box, or from the return point's facts over the
// parameters and their 'old copies (finding #814).
func (fc *pcx) proveEnsures(fs Facts, kv *Val, st AState, result *AVal, rf Facts) *Unproven {
	return fc.proveEnsuresFor(fc.fn.Ensure, fs, kv, st, result, rf)
}

func (fc *pcx) proveEnsuresFor(checks []*Expr, fs Facts, kv *Val, st AState, result *AVal, rf Facts) *Unproven {
	if fc.fn.Result != nil && result != nil {
		st = st.push("result", fc.fn.Result, result)
	}
	// Lean `ensSigma`: the known value of result at this return (`retKnown`)
	var sigma map[string]*Val
	if fc.fn.Result != nil && kv != nil {
		sigma = map[string]*Val{"result": kv}
	}
	if _, _, err := acheckAll(fc.withF(fs.kill("result")), st, fc.fn.Ensure); err != nil {
		return err
	}
	rn := append([]string{"result"}, ensNames(fc.fn)...)
	kf := append(fs.keepNames(ensNames(fc.fn)), rf.keepNames(rn)...)
	// the return point's facts with one local eliminated: the sums of two that read the
	// parameters (and result, where the return binds it) alone (Lean `ensProj`,
	// `ensProjNames`, finding #996), of the cone of the operand tested (finding #1357)
	pn := ensNames(fc.fn)
	if fc.fn.Result != nil && result != nil {
		pn = rn
	}
	var raw Facts
	if len(fc.fn.Ensure) > 0 {
		raw = append(fs.kill("result"), rf...)
	}
	for _, e := range checks {
		cv := callVals(fc.prog, sigma, guardedF(fc.prog, st, e, false))
		mk := func(c *Expr) Facts {
			seed := append(condFacts(fc.prog, st, c, false), condFacts(fc.prog, st, c, true)...)
			return append(append(coneOf(seed, kf), ensProj(coneOf(seed, raw), pn)...), cv...)
		}
		if !proven(st, expandC(fc.prog, e)) && !provenFPm(fc.prog, mk, st, e) {
			return unproven("AssertError: ensure %s of %s at this return", ShowExpr(e), fc.fn.Name)
		}
	}
	return nil
}

func (fc *pcx) scrutTy(st AState, e *Expr) *Ty {
	if t := exprTyC(fc, st, e); t != nil {
		return t
	}
	return &Ty{K: TIntegral}
}

// binderVal: the binder a case pattern introduces and what is known of it.
func binderVal(scr *Ty, v *AVal, p Pat) (Binding, bool) {
	switch p.K {
	case PSome:
		if scr.K != TOpt {
			return Binding{}, false
		}
		switch v.K {
		case AOpt, APresent:
			return Binding{p.Binder, scr.Elem, v.Elem}, true
		case ABot:
			return Binding{p.Binder, scr.Elem, aBot}, true
		}
		return Binding{p.Binder, scr.Elem, aTop}, true
	case PTag:
		mems, named := scr, false
		if scr.K == TNamed {
			// a recursive group's union member (#993): a member of its
			// definition closed with the group (Lean binderVal .named)
			mems, named = scr.unfold(), true
			if mems == nil || mems.K != TUnion {
				return Binding{}, false
			}
		} else if scr.K != TUnion {
			return Binding{}, false
		}
		for _, m := range mems.Fields {
			if m.Name != p.Tag {
				continue
			}
			switch v.K {
			case ATagged:
				if v.Tag == p.Tag {
					return Binding{p.Binder, m.Ty, v.Elem}, true
				}
				return Binding{p.Binder, m.Ty, aBot}, true
			case ATags:
				return Binding{p.Binder, m.Ty, tagsAt(p.Tag, v.Fields)}, true
			case AOfTy:
				if named {
					// a value known by a member's type: a payload of that
					// member's type
					if u := v.Ty.unfold(); v.Ty.K == TNamed && u != nil && u.K == TUnion {
						for _, m2 := range u.Fields {
							if m2.Name == p.Tag {
								return Binding{p.Binder, m.Ty, topOf(m2.Ty)}, true
							}
						}
						return Binding{p.Binder, m.Ty, aBot}, true
					}
					return Binding{p.Binder, m.Ty, aTop}, true
				}
				if v.Ty.K == TUnion {
					for _, m2 := range v.Ty.Fields {
						if m2.Name == p.Tag {
							return Binding{p.Binder, m.Ty, topOf(m2.Ty)}, true
						}
					}
					return Binding{p.Binder, m.Ty, aBot}, true
				}
			case ABot:
				return Binding{p.Binder, m.Ty, aBot}, true
			}
			return Binding{p.Binder, m.Ty, aTop}, true
		}
	}
	return Binding{}, false
}

// aloan: arguments copied in, the callee's require proven, each lent
// variable receiving the parameter's final value bound to its own type.
func (fc *pcx) aloan(st AState, f string, args []Arg) (AState, *Unproven) {
	callee, err := findFn(fc.prog, f)
	if err != nil {
		return nil, err
	}
	avs := make([]*AVal, len(args))
	for i, a := range args {
		if a.Loan {
			avs[i] = st.get(a.X)
		} else {
			v, err := aexpr(fc, st, a.E)
			if err != nil {
				return nil, err
			}
			avs[i] = v
		}
	}
	frame, err := calleeFrame(callee, avs)
	if err != nil {
		return nil, err
	}
	names := make([]string, len(args))
	for i, a := range args {
		if a.Loan {
			names[i] = a.X
		} else if a.E != nil && a.E.K == EVar {
			names[i] = a.E.X
		}
	}
	if err := proveRequiresAt(fc.prog, fc.fs, st, argRen(callee, names), callee, frame); err != nil {
		return nil, err
	}
	after := make(AState, len(frame))
	for i, b := range frame {
		for _, p := range callee.Params {
			if p.Mutable && p.Name == b.X {
				b.V = topOf(b.Ty)
			}
		}
		after[i] = b
	}
	if s, ok := assumeAll(after, callee.Ensure); ok {
		after = s
	}
	for i, p := range callee.Params {
		if i >= len(args) || !args[i].Loan {
			continue
		}
		x := args[i].X
		t, ok := st.tyOf(x)
		if !ok {
			return nil, unproven("%s is not declared", x)
		}
		v, err := bindTo(fmt.Sprintf("copy-back of %s from %s", x, f), t, after.get(p.Name))
		if err != nil {
			return nil, err
		}
		st = st.set(x, v)
	}
	return st, nil
}

func at(s *Stmt, err *Unproven) *Unproven {
	if err != nil && err.At == "" {
		err.At = s.At
	}
	return err
}

func (fc *pcx) astmt(st AState, fs Facts, s *Stmt) (Flow, *Unproven) {
	f, err := fc.astmt1(st, fs, s)
	return f, at(s, err)
}

func (fc *pcx) astmt1(st AState, fs Facts, s *Stmt) (Flow, *Unproven) {
	switch s.K {
	case SDecl:
		e, err := aexpr(fc.withF(fs), st, s.E)
		if err != nil {
			return Flow{}, err
		}
		v, err := bindTo("declaration of "+s.X, s.Ty, relMeet(fc.prog, fs, st, s.E, e))
		if err != nil {
			return Flow{}, err
		}
		out := fallTo(st.push(s.X, s.Ty, v))
		out.F = bindFacts(fc.prog, s.X, s.Ty, s.E, e, fs)
		return out, nil
	case SAssign:
		t, ok := st.tyOf(s.X)
		if !ok {
			return Flow{}, unproven("%s is not declared", s.X)
		}
		e, err := aexpr(fc.withF(fs), st, s.E)
		if err != nil {
			return Flow{}, err
		}
		v, err := bindTo("assignment to "+s.X, t, relMeet(fc.prog, fs, st, s.E, e))
		if err != nil {
			return Flow{}, err
		}
		out := fallTo(st.set(s.X, v))
		// the facts over the fields `x = T(from x, ...)` copies unchanged stay (Lean `assignF`,
		// `partKeep`, finding #1343)
		keep := partKeep(s.X, copiedFields(s.X, t, s.E), fs)
		if grown, ok := appendGrow(t, s.X, s.E); ok {
			out.F = append(fs.grow(s.X, grown), keep...)
			return out, nil
		}
		if t.K == TList && isPrim(s.E, "update", 3) && s.E.Args[0].K == EVar && s.E.Args[0].X == s.X {
			// x[i] = w keeps the length: the facts over count(x) stay
			// (Lean `keepsLength`, `sameLenFacts`)
			out.F = append(fs.grow(s.X, bi(0)), keep...)
			return out, nil
		}
		if c, ok := shiftOf(s.X, s.E); ok && numAV(e) {
			// x = x ± c: the facts over x shifted (Lean `shiftFacts`, finding #777)
			out.F = append(fs.shift(s.X, c), keep...)
			return out, nil
		}
		if inc, neg, ok := incOf(s.X, s.E); stageIncrement && ok && numAV(e) {
			// x = x ± e' of a bounded increment: the facts over x shifted, each by the
			// bound of the increment its coefficient needs (Lean `shiftFactsI`)
			// the increment's interval is its relational one (Lean `incBounds`)
			if _, lok := linOf(fc.prog, inc); lok {
				it := relItv(fc.prog, fs, boxOf(st), inc)
				lo, hi := it.Lo, it.Hi
				if neg {
					lo, hi = negOpt(hi), negOpt(lo)
				}
				out.F = append(fs.shiftI(s.X, lo, hi), keep...)
				return out, nil
			}
		}
		out.F = append(bindFacts(fc.prog, s.X, t, s.E, e, fs), keep...)
		return out, nil
	case SLoanCall:
		s2, err := fc.withF(fs).aloan(st, s.Fn, s.Args)
		if err != nil {
			return Flow{}, err
		}
		// the facts over what the call did not lend stay (Lean `lentKill`)
		out := fallTo(s2)
		out.F = lentKill(s.Args, fs)
		return out, nil
	case SCond:
		if _, err := aexpr(fc.withF(fs), st, s.E); err != nil {
			return Flow{}, err
		}
		n := len(st)
		ft, ff := flowStop, flowStop
		// a branch whose facts contradict each other is infeasible (Lean `refineF`)
		if s1, f1, ok := refineF(fc.prog, fs, st, s.E, true); ok {
			var err *Unproven
			if ft, err = fc.ablockF(s1, f1, s.Then); err != nil {
				return Flow{}, err
			}
		}
		if s2, f2, ok := refineF(fc.prog, fs, st, s.E, false); ok {
			var err *Unproven
			if ff, err = fc.ablockF(s2, f2, s.Else); err != nil {
				return Flow{}, err
			}
		}
		// Lean `Flow.condJoin`: each branch seen from st (its facts over the
		// popped bindings eliminated, those over st's variables kept), the fall
		// states joined with the facts one holds that the other entails
		_ = n
		return ft.outerK(st).mergeK(ff.outerK(st)), nil
	case SAssert:
		if _, err := aexpr(fc.withF(fs), st, s.E); err != nil {
			return Flow{}, err
		}
		if !provenF(fc.prog, fs, st, s.E) {
			return Flow{}, unproven("AssertError: assertion %s", ShowExpr(s.E))
		}
		next, facts, reachable := refineF(fc.prog, fs, st, s.E, true)
		if !reachable {
			return flowStop, nil
		}
		out := fallTo(next)
		out.F = facts
		return out, nil
	case SCase:
		v, err := aexpr(fc.withF(fs), st, s.E)
		if err != nil {
			return Flow{}, err
		}
		t := fc.scrutTy(st, s.E)
		n := len(st)
		out := flowStop
		for _, arm := range s.Arms {
			s1 := st
			if b, ok := binderVal(t, v, arm.Pat); ok {
				s1 = st.push(b.X, b.Ty, b.V)
			}
			// an arm knows the facts before the `case`; its binder is a fresh name
			// (Lean `aarms`)
			fl, err := fc.ablockF(s1, fs, arm.Body)
			if err != nil {
				return Flow{}, err
			}
			out = out.mergeK(fl.outerK(st))
		}
		_ = n
		return out, nil
	case SWhile:
		n := len(st)
		for _, inv := range s.Invs {
			if !provenF(fc.prog, fs, st, inv) {
				return Flow{}, unproven("AssertError: invariant %s on loop entry", ShowExpr(inv))
			}
		}
		head0, ok, err := acheckAll(fc.withF(nil), loopHead0(st, s.Body), s.Invs)
		if err != nil {
			return Flow{}, err
		}
		if !ok {
			return flowStop, nil
		}
		run := func(carry Facts) (Flow, *Unproven) {
			if head, ok := tripHead(fc.fn, st, head0, s.Body); ok {
				if f, err := fc.aloop(s.E, s.Invs, carry, n, s.Body, head, true, tripLeave(fc.fn, st, head0, s.Body)); err == nil {
					return f, nil
				}
			}
			return fc.aloop(s.E, s.Invs, carry, n, s.Body, head0, false, func(a AState) AState { return a })
		}
		// the entry facts over what the body does not assign hold at every
		// head the body keeps them to (Lean `loopCarry`, finding #996)
		carry := loopCarry(fs, s.Body)
		// a counted `for x in c` adds the facts relating its accumulators to its
		// counter and the counter to count(c), derived from the entry facts (Lean
		// `loopCands`, finding #1332): kept by every iteration, they bound each
		// accumulator by the number of its updates where the loop is left
		if cands := loopCands(fc.fn, st, head0, fs, s.Body); stageLoopCands && len(cands) > 0 {
			if f, err := run(append(append(Facts{}, carry...), cands...)); err == nil {
				return f, nil
			}
		}
		if len(carry) > 0 {
			if f, err := run(carry); err == nil {
				return f, nil
			}
		}
		return run(nil)
	case SExit:
		return Flow{Exits: []fstate{{st, fs}}}, nil
	case SNext:
		return Flow{Next: []fstate{{st, fs}}}, nil
	case SRet:
		v, err := aexpr(fc.withF(fs), st, s.E)
		if err != nil {
			return Flow{}, err
		}
		v = relMeet(fc.prog, fs, st, s.E, v)
		if fc.fn.Result != nil && retSplit(fc.fn.Result, s.E) {
			// Lean `retSplit`/`retBranch` (finding #1328): `return e` of a computed Boolean
			// is `if e return TRUE end if; return FALSE`; each alternative the condition
			// can take (`refineAlts`) is proven from its state and the facts it narrows
			for _, b := range []bool{true, false} {
				f1 := append(append(Facts{}, fs...), condFacts(fc.prog, st, s.E, b)...)
				for _, s1 := range refineAlts(fc.prog, st, s.E, b) {
					if infeasible(f1, boxOf(s1)) {
						continue
					}
					w, err := bindTo("return", fc.fn.Result, abool(b))
					if err != nil {
						return Flow{}, err
					}
					if err := fc.proveEnsures(f1, nil, s1, w, nil); err != nil {
						return Flow{}, err
					}
				}
			}
			return flowStop, nil
		}
		if fc.fn.Result != nil && len(copyAtoms(fc.fn.Result, s.E)) > 0 {
			// Lean `retRecAlts` (finding #1329): `return T(f = bx.f, ...)` copying Boolean or
			// enumeration fields is analysed once per combination of their values
			// (`recAlts`), each copied field then known exactly in the result
			// the unsplit value is bound to the result type too (obligation 1)
			if _, err := bindTo("return", fc.fn.Result, v); err != nil {
				return Flow{}, err
			}
			for _, s1 := range recAlts(st, fc.fn.Result, s.E) {
				if infeasible(fs, boxOf(s1)) {
					continue
				}
				a, err := aexpr(fc.withF(fs), s1, s.E)
				if err != nil {
					return Flow{}, err
				}
				a = relMeet(fc.prog, fs, s1, s.E, a)
				w, err := bindTo("return", fc.fn.Result, a)
				if err != nil {
					return Flow{}, err
				}
				var kv *Val
				if k, ok := retKnown(fc.prog, fc.fn.Result, s.E); ok {
					kv = k
				}
				if err := fc.proveReturnEnsures(fs, kv, s1, w, retFactsWith(fc.prog, s1, fc.fn.Result, s.E, fs), fc.fn.Result, s.E); err != nil {
					return Flow{}, err
				}
			}
			return flowStop, nil
		}
		if fc.fn.Result != nil {
			v, err = bindTo("return", fc.fn.Result, v)
			if err != nil {
				return Flow{}, err
			}
			var kv *Val
			if w, ok := retKnown(fc.prog, fc.fn.Result, s.E); ok {
				kv = w
			}
			if err := fc.proveReturnEnsures(fs, kv, st, v, retFactsWith(fc.prog, st, fc.fn.Result, s.E, fs), fc.fn.Result, s.E); err != nil {
				return Flow{}, err
			}
		} else {
			// an early return from a procedure checks its ensure too
			// (R-11-ENSURE-5; Lean `astmt .ret`)
			if err := fc.proveEnsures(fs, nil, st, nil, nil); err != nil {
				return Flow{}, err
			}
		}
		return flowStop, nil
	case SPanic:
		if _, err := aexpr(fc.withF(fs), st, s.E); err != nil {
			return Flow{}, err
		}
		return flowStop, nil
	case SRaise:
		panicGroup := catalogueRaises[s.X]
		if panicGroup.logic {
			return Flow{}, unproven("raise of the logic group %s (R-00-VERIFY-5)", panicGroup.name)
		}
		return flowStop, nil
	case STry:
		n := len(st)
		fb, err := fc.ablockF(st, fs, s.Body)
		if err != nil {
			return Flow{}, err
		}
		hst := st.havoc(assignedIn(s.Body))
		out := fb.outer(n)
		for _, h := range s.Hs {
			name := ""
			switch {
			case len(h.Catch) > 8 && h.Catch[:8] == "payload:":
				name = h.Catch[8:]
			case len(h.Catch) > 6 && h.Catch[:6] == "group:":
				name = h.Catch[6:]
			}
			fh, err := fc.ablock(hst.push(h.Binder, &Ty{K: TRecord, Name: name}, aTop), h.Body)
			if err != nil {
				return Flow{}, err
			}
			out = out.merge(fh.outer(n))
		}
		return out, nil
	case SWith:
		e, err := aexpr(fc.withF(fs), st, s.E)
		if err != nil {
			return Flow{}, err
		}
		v, err := bindTo("with "+s.X, s.Ty, e)
		if err != nil {
			return Flow{}, err
		}
		fb, err := fc.ablock(st.push(s.X, s.Ty, v), s.Body)
		if err != nil {
			return Flow{}, err
		}
		return fb.outer(len(st)), nil
	case SMove, SRelease:
		return fallTo(st), nil
	case SMapRelease, SMapPut:
		// `put(m, k, x)` and the key of a `mapRelease`: the key's obligations (a put also binds it
		// to the key type, R-17-MAP-2); the map owner is havocked (Proof.lean astmt)
		k, err := aexpr(fc.withF(fs), st, s.E)
		if err != nil {
			return Flow{}, err
		}
		if s.K == SMapPut {
			t, _ := st.tyOf(s.X)
			if t == nil || t.K != TMap {
				return Flow{}, unproven("put into %s, which is not a map", s.X)
			}
			if _, err := bindTo("put key into "+s.X, t.Key, k); err != nil {
				return Flow{}, err
			}
		}
		return fallTo(st.havoc([]string{s.X})), nil
	case SMapClear:
		return fallTo(st.havoc([]string{s.X})), nil
	case SMapMerge:
		// the resolver is called on every shared key with arguments of its parameter types only,
		// so its require must hold for them from their declared ranges (Proof.lean astmt)
		callee, err := findFn(fc.prog, s.Fn)
		if err != nil {
			return Flow{}, err
		}
		top := make([]*AVal, len(callee.Params))
		for i, q := range callee.Params {
			top[i] = topOf(q.Ty)
		}
		if _, err := calleeFrame(callee, top); err != nil {
			return Flow{}, err
		}
		init := stInit(callee)
		for _, r := range callee.Require {
			if !proven(init, r) {
				return Flow{}, unproven("AssertError: a require of %s, which resolves a merge (it must hold for every argument of the parameter types)", s.Fn)
			}
		}
		return fallTo(st.havoc([]string{s.X, s.Dst})), nil
	case SWithMatch:
		// a consuming match of a fallible owner (Lean astmt `withMatch`): the success block with
		// the binder anything of the payload type, the failure block with the error binder (when
		// there is one) anything of the error type, their flows joined
		t, _ := st.tyOf(s.X)
		if t == nil {
			return Flow{}, unproven("%s has no type", s.X)
		}
		a, et, ok := fallibleOwner(t)
		if !ok {
			return Flow{}, unproven("%s is not a fallible owner (%s)", s.X, t)
		}
		ft, err := fc.ablock(st.push(s.Dst, a, topOf(a)), s.Then)
		if err != nil {
			return Flow{}, err
		}
		est := st
		if s.Fn != "" && et != nil {
			est = st.push(s.Fn, et, topOf(et))
		}
		ff, err := fc.ablock(est, s.Else)
		if err != nil {
			return Flow{}, err
		}
		return ft.outer(len(st)).merge(ff.outer(len(st))), nil
	case SMapTake:
		// `with x: @V = take(mutable m, k)`: the key's obligations; the map owner havocked, and the
		// body analysed with x anything of type `@V` (the taken value or NONE)
		if _, err := aexpr(fc.withF(fs), st, s.E); err != nil {
			return Flow{}, err
		}
		t, _ := st.tyOf(s.X)
		if t == nil || t.K != TMap {
			return Flow{}, unproven("take from %s, which is not a map", s.X)
		}
		opt := &Ty{K: TOpt, Elem: t.Val}
		hst := st.havoc([]string{s.X})
		fb, err := fc.ablock(hst.push(s.Dst, opt, topOf(opt)), s.Body)
		if err != nil {
			return Flow{}, err
		}
		return fb.outer(len(st)), nil
	case SOpaque:
		// Proof mode: a statement the core does not model (prover.md).
		for _, e := range s.Exprs {
			if _, err := aexpr(fc.withF(fs), st, e); err != nil {
				return Flow{}, err
			}
		}
		out := fallTo(st.havoc(s.Assigns))
		// the facts over what it does not assign stay (as `kill` keeps them)
		kept := fs
		for _, x := range s.Assigns {
			kept = kept.kill(x)
		}
		out.F = kept
		return out, nil
	case SOpaqueBlock:
		// Proof mode: a block an opaque statement runs (Lean `opaqueBlock`):
		// analysed from here with what it assigns forgotten, its next and
		// exit states to the enclosing loop; the state after it is this one
		// with the facts over what it assigns dropped
		as := assignedIn(s.Body)
		fb, err := fc.ablock(st.havoc(as), s.Body)
		if err != nil {
			return Flow{}, err
		}
		fo := fb.outer(len(st))
		out := fallTo(st)
		kept := fs
		for _, x := range as {
			kept = kept.kill(x)
		}
		out.F = kept
		out.Next, out.Exits = fo.Next, fo.Exits
		return out, nil
	}
	return fallTo(st), nil
}

func (fc *pcx) ablock(st AState, ss []*Stmt) (Flow, *Unproven) { return fc.ablockF(st, nil, ss) }

// ablockF: a block from a state with facts fs (Lean `ablock`). After a statement that binds a
// call's result to a variable the rest is analysed from the joined state (`splitRest`), and,
// when that fails, once per alternative of the callee's `ensure` (finding #1359).
func (fc *pcx) ablockF(st AState, fs Facts, ss []*Stmt) (Flow, *Unproven) {
	if len(ss) == 0 {
		// the end of a block keeps its facts (Lean `ablock []`)
		return Flow{Fall: st, FallOK: true, F: fs}, nil
	}
	s := ss[0]
	if s.K == SMove && len(ss) > 1 && ss[1].K == SRet && ss[1].E != nil && ss[1].E.K == EVar {
		if len(ss) != 2 || ss[1].E.X != s.Dst {
			return Flow{}, unproven("a move must return its destination at once")
		}
		if fc.fn.Result == nil {
			return Flow{}, unproven("an owner must be moved into a function result")
		}
		v, err := bindTo("return", fc.fn.Result, st.get(s.X))
		if err != nil {
			return Flow{}, err
		}
		return flowStop, fc.proveEnsures(nil, nil, st, v, nil)
	}
	f, err := fc.astmt(st, fs, s)
	if err != nil {
		return Flow{}, err
	}
	if !f.FallOK {
		return Flow{Next: f.Next, Exits: f.Exits}, nil
	}
	s1 := fstate{S: f.Fall, F: dropDestrFacts(s, ss[1:], f.F)}
	rest, err := fc.splitRest(s1, fc.stmEns(st, s),
		func() (Flow, *Unproven) { return fc.ablockF(s1.S, s1.F, ss[1:]) },
		func(alts []fstate) (Flow, *Unproven) { return fc.ablockL(alts, ss[1:]) })
	if err != nil {
		return Flow{}, err
	}
	rest.Next = append(append([]fstate{}, f.Next...), rest.Next...)
	rest.Exits = append(append([]fstate{}, f.Exits...), rest.Exits...)
	return rest, nil
}

// destrPrefix: the name prefix of the hidden record local a destructuring of a call with several
// results binds (core/translate.go `destructure`): `destr__N`, read by the field declarations that
// follow it and by nothing else.
const destrPrefix = "destr__"

// destrRead: the hidden destructuring local a statement reads a field of, "" when it reads none.
func destrRead(s *Stmt) string {
	if s == nil || (s.K != SDecl && s.K != SAssign) || s.E == nil || s.E.K != EField ||
		s.E.E == nil || s.E.E.K != EVar || !strings.HasPrefix(s.E.E.X, destrPrefix) {
		return ""
	}
	return s.E.E.X
}

// dropDestrFacts: the facts after statement s, without those over a hidden destructuring local
// that no statement of rest reads (finding #1430). Binding each name (bindFacts) already carried
// the callee's ensure from the local's fields to the name, so the facts over the dead local only
// grow the fact set the analysis combines in pairs (two to four per destructuring: 424 facts of
// which 312 over dead locals in one 250-line Math kernel, a proof of minutes). Dropping facts
// is sound: a fact set only ever narrows what is known.
func dropDestrFacts(s *Stmt, rest []*Stmt, fs Facts) Facts {
	tmp := destrRead(s)
	if tmp == "" && s.K == SDecl && strings.HasPrefix(s.X, destrPrefix) {
		tmp = s.X
	}
	if tmp == "" || (len(rest) > 0 && destrRead(rest[0]) == tmp) {
		return fs
	}
	return fs.kill(tmp)
}

// resEnsCalls: Lean `resEnsCalls`, the clauses `g(result)` of fn's ensure read at x.
func resEnsCalls(fn *Fn, x string) []*Expr {
	var out []*Expr
	for _, c := range fn.Ensure {
		if c.K == ECall && len(c.Args) == 1 && c.Args[0].K == EVar && c.Args[0].X == "result" {
			out = append(out, &Expr{K: ECall, X: c.X, Args: []*Expr{{K: EVar, X: x}}})
		}
	}
	return out
}

// stmEns: Lean `stmEns`, the clauses a statement `x = f(..)` or `x: T = f(..)` adds: the callee's
// `g(result)` clauses read at x, when both the result and x have a type binding keeps a value
// unchanged (confId).
func (fc *pcx) stmEns(st AState, s *Stmt) []*Expr {
	if s.E == nil || s.E.K != ECall {
		return nil
	}
	var tx *Ty
	switch s.K {
	case SAssign:
		t, ok := st.tyOf(s.X)
		if !ok {
			return nil
		}
		tx = t
	case SDecl:
		tx = s.Ty
	default:
		return nil
	}
	fn := fc.prog.fn(s.E.X)
	if fn == nil || fn.Result == nil || !confId(fn.Result) || !confId(tx) {
		return nil
	}
	return resEnsCalls(fn, s.X)
}

// splitRest: Lean `splitRest`, the plain analysis of the rest of a block; when it fails and the
// statement added clauses cs, the analysis once per alternative of cs.
func (fc *pcx) splitRest(s fstate, cs []*Expr, plain func() (Flow, *Unproven),
	alts func([]fstate) (Flow, *Unproven)) (Flow, *Unproven) {
	r, err := plain()
	if err == nil {
		return r, nil
	}
	if len(cs) == 0 {
		return Flow{}, err
	}
	// the facts of the clauses hold where the alternatives are taken (Lean reqFacts)
	s.F = append(append(Facts{}, s.F...), reqFacts(fc.prog, s.S, cs)...)
	return alts(entryAlts(fc, maxEntryAltsHigh, s, cs))
}

// sameShape: Lean `sameShape`, every state has the names and types of y.
func sameShape(y fstate, ys []fstate) bool {
	for _, z := range ys {
		if len(z.S) != len(y.S) {
			return false
		}
		for i := range z.S {
			if z.S[i].X != y.S[i].X || !z.S[i].Ty.Eq(y.S[i].Ty) {
				return false
			}
		}
	}
	return true
}

// joinAll: Lean `joinAll`, the states joined in turn.
func joinAll(y fstate, ys []fstate) fstate {
	for _, z := range ys {
		y = fstate{S: y.S.join(z.S), F: joinFacts(y.F, z.F)}
	}
	return y
}

const altsDifferent = "the alternatives of a call's ensure end in different states"

// ablockL: Lean `ablockL`, a block from several states of one shape, one of which the run is in:
// each statement runs from every state, the states that fall through are joined where the next
// call's ensure is split again, and at the end of the block.
func (fc *pcx) ablockL(as []fstate, ss []*Stmt) (Flow, *Unproven) {
	if len(ss) == 0 {
		if len(as) == 0 {
			return flowStop, nil
		}
		if !sameShape(as[0], as[1:]) {
			return Flow{}, unproven("%s", altsDifferent)
		}
		j := joinAll(as[0], as[1:])
		return Flow{Fall: j.S, FallOK: true, F: j.F}, nil
	}
	s := ss[0]
	if s.K == SMove {
		return Flow{}, unproven("a move after the alternatives of a call's ensure")
	}
	var nxt, exs, falls []fstate
	for _, a := range as {
		f, err := fc.astmt(a.S, a.F, s)
		if err != nil {
			return Flow{}, err
		}
		nxt = append(nxt, f.Next...)
		exs = append(exs, f.Exits...)
		if f.FallOK {
			falls = append(falls, fstate{S: f.Fall, F: dropDestrFacts(s, ss[1:], f.F)})
		}
	}
	if len(falls) == 0 {
		return Flow{Next: nxt, Exits: exs}, nil
	}
	if !sameShape(falls[0], falls[1:]) {
		return Flow{}, unproven("%s", altsDifferent)
	}
	var cs []*Expr
	if len(as) > 0 {
		cs = fc.stmEns(as[0].S, s)
	}
	var rest Flow
	var err *Unproven
	if len(cs) == 0 {
		rest, err = fc.ablockL(falls, ss[1:])
	} else {
		j := joinAll(falls[0], falls[1:])
		rest, err = fc.splitRest(j, cs,
			func() (Flow, *Unproven) { return fc.ablockF(j.S, j.F, ss[1:]) },
			func(alts []fstate) (Flow, *Unproven) { return fc.ablockL(alts, ss[1:]) })
	}
	if err != nil {
		return Flow{}, err
	}
	rest.Next = append(append([]fstate{}, nxt...), rest.Next...)
	rest.Exits = append(append([]fstate{}, exs...), rest.Exits...)
	return rest, nil
}

// fallibleOwner: the payload type of a fallible owner, and its error type when it is a
// Result (Lean `fallibleOwner`): `@A` (no error), or the union of `Ok(value: A)` and
// `Err(error: E)`.
func fallibleOwner(t *Ty) (*Ty, *Ty, bool) {
	switch {
	case t.K == TOpt && t.Elem != nil:
		return t.Elem, nil, true
	case t.K == TUnion && len(t.Fields) == 2 && t.Fields[0].Name == "Ok" && t.Fields[1].Name == "Err":
		ok, er := t.Fields[0].Ty, t.Fields[1].Ty
		if ok != nil && er != nil && ok.K == TRecord && er.K == TRecord && len(ok.Fields) == 1 && len(er.Fields) == 1 &&
			ok.Fields[0].Name == "value" && er.Fields[0].Name == "error" {
			return ok.Fields[0].Ty, er.Fields[0].Ty, true
		}
	}
	return nil, nil, false
}
