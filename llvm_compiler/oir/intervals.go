package oir

// LR8, the interval domain (docs/implement/loop_rules_spec.md 4.5; finding
// #2331). A loop's region (its blocks) is interpreted over intervals; a check
// the intervals prove is dropped from a copy of the loop, entered only when a
// test made before the loop (S) holds, and the loop as built is the other
// branch. S is a conjunction of preconditions on values the loop does not
// change:
//
//	v <= count(xs) + c      symbolic: an index or a Position reaches the list
//	|v| <= 2^j              numeric: bisected, the largest j that proves what
//	                        the smallest j proves
//
// A check whose truth every execution of the region shows (no precondition
// needed) is dropped in place. Nothing is restored: S is decided before the
// loop runs, and the loop as built is the replay (R-00-VERIFY-11: every check
// either runs or is replaced by a test whose truth implies it passes, with
// the checked code as the other branch).
//
// The domain. An integer interval has big.Int ends (nil: unbounded) and an
// optional symbolic upper bound `x <= sym + c`, sym a scalar the region does
// not change or the count of a list it does not resize (difference bounds). A
// Real interval has binary64 ends, each moved one ulp outward after every
// operation (every operation rounds to nearest, so the computed result lies
// inside). Anything the transfer does not model yields its declared type's
// interval, or the unbounded one. A named variable always lies in its
// declared type once bound (every binding is checked or proven), so a join
// that grows without end is cut at the type: a loop-carried variable gets at
// most three rounds, then it is pinned at its declared type and three more;
// when that is not stable the loop is kept as built.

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

// ---- the domain ----------------------------------------------------------

// ival is the abstract value of a scalar.
type ival struct {
	real     bool
	lo, hi   *big.Int // integers; nil is unbounded
	flo, fhi float64  // reals; +-Inf is unbounded
	sym      int      // symbol of the bound x <= sym + c (0: none), integers only
	c        *big.Int
}

var (
	bigZero = big.NewInt(0)
	bigOne  = big.NewInt(1)
)

func intIv(lo, hi *big.Int) ival { return ival{lo: lo, hi: hi} }
func intConst(v int64) ival {
	return ival{lo: big.NewInt(v), hi: big.NewInt(v)}
}
func realIv(lo, hi float64) ival { return ival{real: true, flo: lo, fhi: hi} }
func intTop() ival               { return ival{} }
func realTop() ival              { return ival{real: true, flo: math.Inf(-1), fhi: math.Inf(1)} }

func bigMin(a, b *big.Int) *big.Int { // nil is +infinity for a minimum of upper ends
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	if a.Cmp(b) <= 0 {
		return a
	}
	return b
}

func bigMax(a, b *big.Int) *big.Int { // nil is -infinity for a maximum of lower ends
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}

// joinLo/joinHi: the ends of a union, nil absorbing.
func joinLo(a, b *big.Int) *big.Int {
	if a == nil || b == nil {
		return nil
	}
	if a.Cmp(b) <= 0 {
		return a
	}
	return b
}

func joinHi(a, b *big.Int) *big.Int {
	if a == nil || b == nil {
		return nil
	}
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}

func (a ival) isInt() bool { return !a.real }

// constant reports an integer interval holding one value.
func (a ival) constant() (*big.Int, bool) {
	if a.real || a.lo == nil || a.hi == nil || a.lo.Cmp(a.hi) != 0 {
		return nil, false
	}
	return a.lo, true
}

func (a ival) withSym(sym int, c *big.Int) ival {
	a.sym, a.c = sym, c
	return a
}

func joinIv(a, b ival) ival {
	if a.real != b.real {
		return intTop()
	}
	if a.real {
		return realIv(math.Min(a.flo, b.flo), math.Max(a.fhi, b.fhi))
	}
	r := ival{lo: joinLo(a.lo, b.lo), hi: joinHi(a.hi, b.hi)}
	if a.sym != 0 && a.sym == b.sym {
		r.sym, r.c = a.sym, bigMax(a.c, b.c)
	}
	return r
}

// meetIv intersects: the declared type's interval, a refinement.
func meetIv(a, b ival) ival {
	if a.real != b.real {
		return a
	}
	if a.real {
		return realIv(math.Max(a.flo, b.flo), math.Min(a.fhi, b.fhi))
	}
	r := ival{lo: bigMax(a.lo, b.lo), hi: bigMin(a.hi, b.hi)}
	switch {
	case a.sym != 0 && b.sym != 0 && a.sym == b.sym:
		r.sym, r.c = a.sym, bigMin(a.c, b.c)
	case a.sym != 0:
		r.sym, r.c = a.sym, a.c
	case b.sym != 0:
		r.sym, r.c = b.sym, b.c
	}
	return r
}

// leqIv: a lies inside b (a is no wider than b).
func leqIv(a, b ival) bool {
	if a.real != b.real {
		return false
	}
	if a.real {
		return a.flo >= b.flo && a.fhi <= b.fhi
	}
	if b.lo != nil && (a.lo == nil || a.lo.Cmp(b.lo) < 0) {
		return false
	}
	if b.hi != nil && (a.hi == nil || a.hi.Cmp(b.hi) > 0) {
		// the symbolic bound may still decide nothing about a constant one
		return false
	}
	if b.sym != 0 && (a.sym != b.sym || a.c.Cmp(b.c) > 0) {
		return false
	}
	return true
}

func eqIv(a, b ival) bool { return leqIv(a, b) && leqIv(b, a) }

func addInt(a, b ival) ival {
	r := ival{}
	if a.lo != nil && b.lo != nil {
		r.lo = new(big.Int).Add(a.lo, b.lo)
	}
	if a.hi != nil && b.hi != nil {
		r.hi = new(big.Int).Add(a.hi, b.hi)
	}
	if k, ok := b.constant(); ok && a.sym != 0 {
		r.sym, r.c = a.sym, new(big.Int).Add(a.c, k)
	} else if k, ok := a.constant(); ok && b.sym != 0 {
		r.sym, r.c = b.sym, new(big.Int).Add(b.c, k)
	}
	return r
}

func negInt(a ival) ival {
	r := ival{}
	if a.hi != nil {
		r.lo = new(big.Int).Neg(a.hi)
	}
	if a.lo != nil {
		r.hi = new(big.Int).Neg(a.lo)
	}
	return r
}

func subInt(a, b ival) ival {
	r := ival{}
	if a.lo != nil && b.hi != nil {
		r.lo = new(big.Int).Sub(a.lo, b.hi)
	}
	if a.hi != nil && b.lo != nil {
		r.hi = new(big.Int).Sub(a.hi, b.lo)
	}
	if k, ok := b.constant(); ok && a.sym != 0 {
		r.sym, r.c = a.sym, new(big.Int).Sub(a.c, k)
	}
	return r
}

func mulInt(a, b ival) ival {
	if z, ok := a.constant(); ok && z.Sign() == 0 {
		return intConst(0)
	}
	if z, ok := b.constant(); ok && z.Sign() == 0 {
		return intConst(0)
	}
	if a.lo == nil || a.hi == nil || b.lo == nil || b.hi == nil {
		return intTop()
	}
	c := []*big.Int{
		new(big.Int).Mul(a.lo, b.lo), new(big.Int).Mul(a.lo, b.hi),
		new(big.Int).Mul(a.hi, b.lo), new(big.Int).Mul(a.hi, b.hi),
	}
	lo, hi := c[0], c[0]
	for _, v := range c[1:] {
		if v.Cmp(lo) < 0 {
			lo = v
		}
		if v.Cmp(hi) > 0 {
			hi = v
		}
	}
	return intIv(lo, hi)
}

func down(v float64) float64 {
	if math.IsNaN(v) {
		return math.Inf(-1)
	}
	return math.Nextafter(v, math.Inf(-1))
}

func up(v float64) float64 {
	if math.IsNaN(v) {
		return math.Inf(1)
	}
	return math.Nextafter(v, math.Inf(1))
}

func addReal(a, b ival) ival { return realIv(down(a.flo+b.flo), up(a.fhi+b.fhi)) }
func subReal(a, b ival) ival { return realIv(down(a.flo-b.fhi), up(a.fhi-b.flo)) }
func negReal(a ival) ival    { return realIv(-a.fhi, -a.flo) }

func mulReal(a, b ival) ival {
	corner := func(x, y float64) float64 {
		if x == 0 || y == 0 {
			return 0 // an unbounded end times zero: the product's end is 0
		}
		return x * y
	}
	c := []float64{corner(a.flo, b.flo), corner(a.flo, b.fhi), corner(a.fhi, b.flo), corner(a.fhi, b.fhi)}
	lo, hi := c[0], c[0]
	for _, v := range c[1:] {
		if math.IsNaN(v) {
			return realTop()
		}
		lo, hi = math.Min(lo, v), math.Max(hi, v)
	}
	return realIv(down(lo), up(hi))
}

// finiteWithin: a real interval whose ends are finite and at most limit in
// magnitude.
func finiteWithin(a ival, limit float64) bool {
	return a.real && !math.IsNaN(a.flo) && !math.IsNaN(a.fhi) && a.flo >= -limit && a.fhi <= limit
}

// intWithin: an integer interval with both ends inside [-b, b].
func intWithin(a ival, b *big.Int) bool {
	if a.real || a.lo == nil || a.hi == nil {
		return false
	}
	nb := new(big.Int).Neg(b)
	return a.lo.Cmp(nb) >= 0 && a.hi.Cmp(b) <= 0
}

// ivalOfType is the interval of a declared type: a bounded integer or a
// bounded binary64 Real; anything else is the unbounded interval of its kind
// (ok = false when the type says nothing).
func ivalOfType(ti *check.TypeInfo) (ival, bool) {
	if ti == nil {
		return intTop(), false
	}
	switch ti.Kind {
	case check.TkReal:
		if check.IsSingle(ti) || ti.HardwareName != "" || check.IsExact(ti) {
			return realTop(), false
		}
		if ti.HasRealBounds && !math.IsInf(ti.RealLow, 0) && !math.IsInf(ti.RealHigh, 0) && !math.IsNaN(ti.RealLow) && !math.IsNaN(ti.RealHigh) {
			return realIv(ti.RealLow, ti.RealHigh), true
		}
		return realTop(), true
	case check.TkBoolean:
		return intIv(big.NewInt(0), big.NewInt(1)), true
	case check.TkRange, check.TkByte, check.TkIntegral, check.TkCountable:
		if lo, hi, ok := intBounds(ti); ok {
			return intIv(lo, hi), true
		}
		return intTop(), true
	}
	return intTop(), false
}

// ---- the region ----------------------------------------------------------

// symKey names a symbol: a scalar the region does not change, or the count of
// a list it does not resize.
type symKey struct {
	list bool
	v    int
}

type state map[int]ival

// seed is a precondition on a value the region does not change.
type seed struct {
	v    int
	list int      // symbolic: v <= count(list) + c (list > 0 as var+1); 0: numeric
	c    *big.Int // the offset of the symbolic bound
	j    int      // numeric: |v| <= 2^j
}

// site is a check the pass can drop, with what it needs.
type site struct {
	instrs []*Instr // the instructions to mark NoCheck (and Raise = false)
	block  int
	fold   int // the block a decided presence test goes to (-1: none)
	// a failed index or presence test, for the candidate preconditions
	idx  ival
	list int // the list var; -1 when the site is not an index test
	ok   bool
}

type region struct {
	a      *loopAnalysis
	fn     *Func
	cr     *check.CheckResult
	in     map[int]bool
	blocks []int // reverse postorder from the head
	head   int

	vty      map[int]*check.TypeInfo
	defined  map[int]bool // variables an instruction of the region defines
	stable   map[int]bool // lists the region does not resize
	syms     map[symKey]int
	symOf    []symKey
	seeds    []seed
	pinned   map[int]bool
	def      map[int]*Instr // the one instruction defining a variable in the function
	inRegion map[*Instr]bool
	iterOver map[int]bool // an iterator variable made over a `lo..hi` value
	interm   func(parse.Expr) bool
	entrySt  state
	inSt     map[int]state
	outEdges map[int][]edgeSt
	round    int
}

type edgeSt struct {
	to int
	st state
}

const maxRounds = 3

// intervals is the LR8 analysis of the loop: it fills the plan (the marks, the
// tests) or returns a reason the loop is kept.
func (a *loopAnalysis) intervals() string {
	fn, lp := a.fn, a.lp
	if a.bl.cr == nil {
		return "lr8-no-types"
	}
	r := &region{a: a, fn: fn, cr: a.bl.cr, in: a.plan.in, head: lp.Head, interm: a.intermediate}
	if code := r.setup(); code != "" {
		return code
	}
	base, ok := r.evaluate(nil)
	if !ok {
		return "lr8-unstable"
	}
	best := base
	var seeds []seed
	// symbolic preconditions: an index or a Position that reaches `sym + c`
	for pass := 0; pass < 4; pass++ {
		added := false
		for _, s := range best.fails {
			if sd, ok := r.symbolicSeed(s); ok && !hasSeed(seeds, sd) {
				seeds = append(seeds, sd)
				added = true
			}
		}
		if !added {
			break
		}
		res, ok := r.evaluate(seeds)
		if !ok {
			return "lr8-unstable"
		}
		best = res
	}
	// numeric tightening, when something is still undecided
	if len(best.fails) > 0 {
		if num, res, ok := r.numericSeeds(seeds, best); ok {
			seeds, best = append(append([]seed(nil), seeds...), num...), res
		}
	}
	if len(best.removed) == 0 {
		return "lr8-nothing"
	}
	// keep only the seeds that decide something
	seeds, best = r.minimise(seeds, best)
	if len(best.removed) == 0 {
		return "lr8-nothing"
	}
	if !r.tested(seeds) {
		return "lr8-untestable"
	}
	r.plan(seeds, best)
	return ""
}

func hasSeed(ss []seed, s seed) bool {
	for _, o := range ss {
		if o.v == s.v && o.list == s.list && o.j == s.j && (o.c == nil) == (s.c == nil) && (o.c == nil || o.c.Cmp(s.c) == 0) {
			return true
		}
	}
	return false
}

// setup collects the region's variables and types and refuses what the
// analysis does not follow.
func (r *region) setup() string {
	r.vty = map[int]*check.TypeInfo{}
	r.defined = map[int]bool{}
	r.stable = map[int]bool{}
	r.syms = map[symKey]int{}
	r.pinned = map[int]bool{}
	r.def = map[int]*Instr{}
	r.inRegion = map[*Instr]bool{}
	r.iterOver = map[int]bool{}
	r.indexDefs()
	r.findIterOver()
	r.typeVars()
	if code := r.orderBlocks(); code != "" {
		return code
	}
	if code := r.scanBlocks(); code != "" {
		return code
	}
	r.findStable()
	return ""
}

// indexDefs records the single definition of each variable and the
// instructions of the region.
func (r *region) indexDefs() {
	fn := r.fn
	multi := map[int]bool{}
	for bi, b := range fn.Blocks {
		for _, x := range b.Instrs {
			for _, t := range x.T {
				if _, dup := r.def[t]; dup {
					multi[t] = true
				}
				r.def[t] = x
			}
			if r.in[bi] {
				r.inRegion[x] = true
			}
		}
	}
	for t := range multi {
		delete(r.def, t)
	}
}

// findIterOver records the iterators over a range.
func (r *region) findIterOver() {
	for _, x := range r.def {
		if x.Op == IOp && x.Class == CIter && x.What == "iterator" && len(x.T) == 1 && len(x.Args) >= 1 {
			if d := r.def[x.Args[0].V]; d != nil && d.Op == IOp && d.Class == CPrim && d.What == "range" {
				r.iterOver[x.T[0]] = true
			}
		}
	}
}

// typeVars gives each parameter and each named binding its declared type.
func (r *region) typeVars() {
	fn := r.fn
	if fn.Decl != nil {
		if sym := r.cr.Symbols[fn.Decl]; sym != nil && sym.Type != nil && len(sym.Type.Params) == len(fn.Params) {
			for i, p := range fn.Params {
				r.vty[p.V] = sym.Type.Params[i]
			}
		}
	}
	for _, b := range fn.Blocks {
		for _, x := range b.Instrs {
			if (x.Op == ICopy || x.Op == IMove) && len(x.T) == 1 && fn.Vars[x.T[0]].Name != "" {
				var lhs parse.Expr
				switch st := x.Src.(type) {
				case *parse.NameBindStmt:
					lhs = st.LHS
				case *parse.CompoundAssignStmt:
					lhs = st.LHS
				}
				if lhs != nil {
					if ti := r.cr.TypeOf[lhs]; ti != nil && r.vty[x.T[0]] == nil {
						r.vty[x.T[0]] = ti
					}
				}
			}
		}
	}
}

// orderBlocks puts the region's blocks in reverse postorder from the head.
func (r *region) orderBlocks() string {
	fn := r.fn
	// the region: reverse postorder from the head
	seen := map[int]bool{}
	var post []int
	var dfs func(b int)
	dfs = func(b int) {
		seen[b] = true
		for _, s := range fn.Blocks[b].Succs() {
			if r.in[s] && !seen[s] {
				dfs(s)
			}
		}
		post = append(post, b)
	}
	dfs(r.head)
	for i := len(post) - 1; i >= 0; i-- {
		r.blocks = append(r.blocks, post[i])
	}
	if len(r.blocks) != len(r.in) {
		return "lr8-unreachable-block"
	}
	return ""
}

// scanBlocks records what the region defines and refuses the shapes the
// analysis does not handle.
func (r *region) scanBlocks() string {
	fn := r.fn
	for _, bi := range r.blocks {
		b := fn.Blocks[bi]
		for _, x := range b.Instrs {
			for _, t := range x.T {
				r.defined[t] = true
			}
			if x.Raise && r.in[x.PB] {
				return "lr8-handler-in-loop"
			}
			if x.Op == IOp && x.Class == CCheck && (x.What == "try-enter" || x.What == "with-enter") {
				return "lr8-try"
			}
			if x.Op == IOp && x.Class == CPrim && (x.What == "coro-yield" || strings.HasPrefix(x.What, "lr-")) {
				return "lr8-" + x.What
			}
			for _, ar := range x.Args {
				if ar.M == Loan && !fn.Vars[ar.V].Kind.Ref {
					r.defined[ar.V] = true // a scalar lent to a call comes back changed
				}
			}
		}
	}
	return ""
}

// findStable marks the lists the region does not resize.
func (r *region) findStable() {
	fn, a := r.fn, r.a
	// the lists the region does not resize: every definition is the rebinding
	// of an in-place store
	storeOut := map[int]int{} // store result -> list
	for _, bi := range r.blocks {
		for _, x := range fn.Blocks[bi].Instrs {
			if x.Op == IOp && x.Class == CUpdate && x.What == "store-element" && len(x.T) == 1 && len(x.Args) == 3 {
				storeOut[x.T[0]] = x.Args[0].V
			}
		}
	}
	for v := range fn.Vars {
		if !fn.Vars[v].Kind.Ref {
			continue
		}
		ok := true
		for _, d := range a.defsIn[v] {
			if d.Op != IMove || len(d.Args) != 1 {
				ok = false
				continue
			}
			if l, found := storeOut[d.Args[0].V]; !found || l != v || a.uses[d.Args[0].V] != 1 {
				ok = false
			}
		}
		// a list handed to anything that may resize it (a Loan or Consume use
		// other than the store itself) is not stable
		for _, u := range a.usesIn[v] {
			for _, ar := range u.Args {
				if ar.V != v || ar.M == Val {
					continue
				}
				if !(u.Class == CUpdate && u.What == "store-element" && ar.V == u.Args[0].V) {
					ok = false
				}
			}
		}
		r.stable[v] = ok
	}
}

// symbol numbers a symbol (1 up).
func (r *region) symbol(k symKey) int {
	if id, ok := r.syms[k]; ok {
		return id
	}
	r.symOf = append(r.symOf, k)
	r.syms[k] = len(r.symOf)
	return len(r.symOf)
}

// invariant: v is a scalar the region never defines.
func (r *region) invariant(v int) bool {
	return !r.fn.Vars[v].Kind.Ref && !r.defined[v]
}

// declared is v's declared interval (ok = false: none).
func (r *region) declared(v int) (ival, bool) {
	return ivalOfType(r.vty[v])
}

// dflt is what v is known to hold when nothing more is: its declared type, a
// literal defined once outside the region, the type of the expression that
// defines it, then the seeds (preconditions on values the region keeps).
func (r *region) dflt(v int) ival {
	if r.fn.Vars[v].Kind.Ref {
		return intTop()
	}
	iv, ok := r.declared(v)
	if !ok {
		iv = intTop()
		if d := r.def[v]; d != nil && !r.inRegion[d] {
			if l, isLit := lit(d, r.cr); d.Op == IConst && isLit {
				iv = l
			} else if ti := r.resultType(d); ti != nil {
				if t, ok2 := ivalOfType(ti); ok2 {
					iv = t
				}
			}
		}
	}
	if r.invariant(v) {
		for _, s := range r.seeds {
			if s.v == v {
				iv = r.applySeed(iv, s)
			}
		}
	}
	return iv
}

func (r *region) resultType(x *Instr) *check.TypeInfo {
	if e, ok := x.Src.(parse.Expr); ok {
		return r.cr.TypeOf[e]
	}
	return nil
}

func (r *region) applySeed(iv ival, s seed) ival {
	if s.list > 0 {
		cs := r.symbol(symKey{list: true, v: s.list - 1})
		if iv.real {
			return iv
		}
		return meetIv(iv, ival{sym: cs, c: s.c})
	}
	if iv.real {
		b := math.Ldexp(1, s.j)
		return meetIv(iv, realIv(-b, b))
	}
	b := int64(0)
	if s.j >= 0 {
		if s.j > 62 {
			b = 1 << 62
		} else {
			b = 1 << uint(s.j)
		}
	}
	return meetIv(iv, intIv(big.NewInt(-b), big.NewInt(b)))
}

func (r *region) get(st state, v int) ival {
	if iv, ok := st[v]; ok {
		return iv
	}
	return r.dflt(v)
}

func (st state) clone() state {
	c := make(state, len(st))
	for k, v := range st {
		c[k] = v
	}
	return c
}

func (r *region) joinState(a, b state) state {
	if a == nil {
		return b
	}
	if b == nil {
		return a
	}
	out := make(state, len(a)+len(b))
	for v := range a {
		out[v] = joinIv(a[v], r.get(b, v))
	}
	for v := range b {
		if _, ok := a[v]; !ok {
			out[v] = joinIv(r.get(a, v), b[v])
		}
	}
	return out
}

func (r *region) leqState(a, b state) bool {
	for v, x := range a {
		if !leqIv(x, r.get(b, v)) {
			return false
		}
	}
	for v, y := range b {
		if _, ok := a[v]; !ok && !leqIv(r.dflt(v), y) {
			return false
		}
	}
	return true
}

// ---- transfer ------------------------------------------------------------

func (r *region) isReal(x *Instr) bool {
	ti := r.resultType(x)
	return ti != nil && ti.Kind == check.TkReal
}

func lit(x *Instr, cr *check.CheckResult) (ival, bool) {
	if x.HasWord {
		return intConst(x.Word), true
	}
	switch s := x.Src.(type) {
	case *parse.IntLiteral:
		if s.UnitOne {
			return intTop(), false
		}
		v, ok := new(big.Int).SetString(strings.ReplaceAll(s.Text, "_", ""), 0)
		if ok {
			return ival{lo: v, hi: new(big.Int).Set(v)}, true
		}
	case *parse.RealLiteral:
		if ti := cr.TypeOf[s]; ti != nil && (check.IsSingle(ti) || ti.HardwareName != "") {
			return realTop(), false
		}
		f, err := strconv.ParseFloat(strings.ReplaceAll(s.Text, "_", ""), 64)
		if err == nil && !math.IsInf(f, 0) {
			return realIv(f, f), true
		}
	case *parse.IdentExpr:
		switch s.Name.Name {
		case "TRUE":
			return intConst(1), true
		case "FALSE":
			return intConst(0), true
		}
	}
	return intTop(), false
}

// stepInstr is the transfer of one instruction on st (updated in place).
func (r *region) stepInstr(st state, x *Instr) {
	fn := r.fn
	for _, ar := range x.Args {
		if ar.M == Loan && !fn.Vars[ar.V].Kind.Ref && x.Class != CIter {
			st[ar.V] = r.dflt(ar.V)
		}
	}
	setAll := func() {
		for _, t := range x.T {
			if fn.Vars[t].Kind.Ref && x.Class != CPrim {
				continue
			}
			iv := r.dflt(t)
			if fn.Vars[t].Name == "" {
				iv = intTop()
				if ti := r.resultType(x); ti != nil && len(x.T) == 1 {
					if tv, ok := ivalOfType(ti); ok {
						iv = tv
					}
				}
			}
			st[t] = iv
		}
	}
	switch x.Op {
	case IConst:
		if len(x.T) == 1 && !fn.Vars[x.T[0]].Kind.Ref {
			if iv, ok := lit(x, r.cr); ok {
				st[x.T[0]] = iv
				return
			}
		}
		setAll()
	case ICopy, IMove:
		if len(x.T) != 1 || len(x.Args) != 1 || fn.Vars[x.T[0]].Kind.Ref {
			setAll()
			return
		}
		t := x.T[0]
		iv := r.get(st, x.Args[0].V)
		if decl, ok := r.declared(t); ok && fn.Vars[t].Name != "" && decl.real == iv.real {
			// the binding checks (or the proof): the variable lies in its type
			iv = meetIv(iv, decl)
		}
		st[t] = r.pin(t, iv)
	case IDrop:
	case IOp:
		r.stepOp(st, x, setAll)
	default:
		setAll()
	}
}

// pin cuts a pinned variable at its declared type.
func (r *region) pin(v int, iv ival) ival {
	if r.pinned[v] {
		if d, ok := r.declared(v); ok && d.real == iv.real {
			return d
		}
	}
	return iv
}

func (r *region) stepOp(st state, x *Instr, setAll func()) {
	var known bool
	switch x.Class {
	case CPrim:
		known = r.stepPrim(st, x)
	case CCall:
		known = r.stepCall(st, x)
	case CIter:
		known = r.stepIter(st, x)
	case CGet:
		known = r.stepGet(st, x)
	}
	if !known {
		setAll()
	}
}

// stepConvertReal: `T(c)` of a Real literal c to a plain binary64 Real type
// T is c, within one ulp (the conversion may round it) and inside T's bounds;
// without it the converted constant is as wide as its type (`scale * Wide(3.0)`
// would bound the product by `scale`'s range times the type's, lr-abs's j
// settling at -1, #3010). False for any other conversion.
func (r *region) stepConvertReal(st state, x *Instr) bool {
	if len(x.T) != 1 || len(x.Args) != 1 || r.fn.Vars[x.T[0]].Kind.Ref {
		return false
	}
	ti := r.resultType(x)
	a := r.get(st, x.Args[0].V)
	decl, ok := ivalOfType(ti)
	if !ok || !decl.real || ti.Kind != check.TkReal || check.IsSingle(ti) || ti.HardwareName != "" || check.IsExact(ti) ||
		!a.real || a.flo != a.fhi || math.IsInf(a.flo, 0) || math.IsNaN(a.flo) {
		return false
	}
	st[x.T[0]] = meetIv(realIv(down(a.flo), up(a.fhi)), decl)
	return true
}

// stepPrim is stepOp of a primitive; false when the region does not model it.
func (r *region) stepPrim(st state, x *Instr) bool {
	fn := r.fn
	switch x.What {
	case "binary":
		if len(x.T) == 1 && len(x.Args) == 2 && !fn.Vars[x.Args[0].V].Kind.Ref || len(x.T) == 1 && len(x.Args) == 2 && r.boxedInt(x.Args[0].V) {
			// (a boxed Integral intermediate holds its integer)
			st[x.T[0]] = r.binary(st, x)
			return true
		}
	case "unary":
		if len(x.T) == 1 && len(x.Args) == 1 {
			if ux, ok := x.Src.(*parse.UnaryExpr); ok {
				a := r.get(st, x.Args[0].V)
				switch {
				case ux.Op == scan.MINUS && !a.real:
					st[x.T[0]] = negInt(a)
					return true
				case ux.Op == scan.MINUS && a.real:
					st[x.T[0]] = negReal(a)
					return true
				case ux.Op == scan.KW_NOT:
					st[x.T[0]] = intIv(big.NewInt(0), big.NewInt(1))
					return true
				}
			}
		}
	case "rebox":
		if len(x.T) == 1 && len(x.Args) == 1 {
			// (a boxed intermediate: the integer it holds)
			st[x.T[0]] = r.get(st, x.Args[0].V)
			return true
		}
	case "exists":
		if len(x.T) == 1 {
			st[x.T[0]] = intIv(big.NewInt(0), big.NewInt(1))
			return true
		}
	case "convert":
		return r.stepConvertReal(st, x)
	case "range":
		// lo..hi as a value: its hull is what an iterator over it yields
		if len(x.T) == 1 && len(x.Args) == 2 {
			lo, hi := r.get(st, x.Args[0].V), r.get(st, x.Args[1].V)
			if !lo.real && !hi.real {
				h := ival{lo: lo.lo, hi: hi.hi}
				if s := r.symOfVar(x.Args[1].V); s != 0 {
					h.sym, h.c = s, big.NewInt(0)
				} else if hi.sym != 0 {
					h.sym, h.c = hi.sym, hi.c
				}
				st[x.T[0]] = h
				return true
			}
		}
	case "preempt":
		return true
	}
	if x.What == "attr:count" && len(x.T) == 1 && len(x.Args) == 1 && r.stable[x.Args[0].V] {
		st[x.T[0]] = ival{lo: big.NewInt(0), sym: r.symbol(symKey{list: true, v: x.Args[0].V}), c: big.NewInt(0)}
		return true
	}
	return false
}

// stepCall is stepOp of a call.
func (r *region) stepCall(st state, x *Instr) bool {
	fn := r.fn
	if c, ok := x.Src.(*parse.CallExpr); ok && len(x.T) == 1 && len(x.Args) == 1 && !fn.Vars[x.T[0]].Kind.Ref {
		if id, ok := c.Func.(*parse.IdentExpr); ok && id.Name.Name == "count" && len(c.Args) == 1 && fn.Vars[x.Args[0].V].Kind.Ref && r.stable[x.Args[0].V] {
			st[x.T[0]] = ival{lo: big.NewInt(0), sym: r.symbol(symKey{list: true, v: x.Args[0].V}), c: big.NewInt(0)}
			return true
		}
	}
	if call, ok := x.Src.(*parse.CallExpr); ok && len(x.T) == 1 && len(x.Args) == 2 {
		if at := check.TryAttrCall(call); at != nil && check.PositionTypeCall(at.X) != nil {
			// the payload of a present position is the index tried
			st[x.T[0]] = r.get(st, x.Args[1].V)
			return true
		}
	}
	return false
}

// stepIter is stepOp of an iterator operation.
func (r *region) stepIter(st state, x *Instr) bool {
	fn := r.fn
	switch x.What {
	case "iterator":
		if len(x.T) == 1 && len(x.Args) >= 1 && r.iterOver[x.T[0]] {
			st[x.T[0]] = r.get(st, x.Args[0].V) // the hull of its range
		}
		return true
	case "next":
		if len(x.T) == 2 && len(x.Args) == 1 {
			st[x.T[0]] = intIv(big.NewInt(0), big.NewInt(1))
			if r.iterOver[x.Args[0].V] {
				st[x.T[1]] = r.get(st, x.Args[0].V)
			} else if !fn.Vars[x.T[1]].Kind.Ref {
				st[x.T[1]] = r.elemOfNext(x)
			}
			return true
		}
	}
	return false
}

// stepGet is stepOp of a get.
func (r *region) stepGet(st state, x *Instr) bool {
	fn := r.fn
	if x.What == "index" && len(x.T) == 1 && !fn.Vars[x.T[0]].Kind.Ref {
		if e, ok := x.Src.(*parse.IndexExpr); ok {
			if ti := r.cr.TypeOf[e]; ti != nil {
				if iv, ok := ivalOfType(ti); ok {
					st[x.T[0]] = iv
					return true
				}
			}
		}
	}
	return false
}

// elemOfNext is the element of a list walk the region does not model.
func (r *region) elemOfNext(x *Instr) ival {
	if x == r.a.lp.Next && r.a.plan.list {
		if iv, ok := ivalOfType(r.a.plan.elem); ok {
			return iv
		}
	}
	return r.dflt(x.T[1])
}

// boxedInt: a Ref variable that holds an integer (a boxed Integral
// intermediate): the operand of an arithmetic operation.
func (r *region) boxedInt(v int) bool {
	d := r.def[v]
	return d != nil && d.Op == IOp && d.Class == CPrim && (d.What == "binary" || d.What == "rebox" || d.What == "unary")
}

// symOfVar is v's own symbol when the region does not change it.
func (r *region) symOfVar(v int) int {
	if r.invariant(v) {
		return r.symbol(symKey{v: v})
	}
	return 0
}

// binary evaluates a prim:binary.
func (r *region) binary(st state, x *Instr) ival {
	iv, _ := r.binaryExact(st, x)
	return iv
}

// binaryExact is binary, and whether the interval is the operation's own
// arithmetic (not its type's interval): only that decides an overflow check.
func (r *region) binaryExact(st state, x *Instr) (ival, bool) {
	bx, ok := x.Src.(*parse.BinaryExpr)
	t := x.T[0]
	a, b := r.get(st, x.Args[0].V), r.get(st, x.Args[1].V)
	if !ok {
		return r.dflt(t), false
	}
	switch bx.Op {
	case scan.EQEQ, scan.SLASHEQ, scan.LT, scan.GT, scan.LTEQ, scan.GTEQ, scan.KW_AND, scan.KW_OR, scan.KW_XOR:
		return intIv(big.NewInt(0), big.NewInt(1)), false
	case scan.PLUS, scan.MINUS, scan.STAR:
	default:
		return r.fallback(x), false
	}
	ti := r.cr.TypeOf[bx]
	if ti == nil {
		return r.fallback(x), false
	}
	if ti.Kind == check.TkBad && !a.real && !b.real && r.intOperand(x.Args[0].V) && r.intOperand(x.Args[1].V) {
		// the checker leaves the variable of a `for lo..hi` untyped, and with it
		// the arithmetic on it: plain integers, as the loop's own range is
		switch bx.Op {
		case scan.PLUS:
			return addInt(a, b), true
		case scan.MINUS:
			return subInt(a, b), true
		default:
			return mulInt(a, b), true
		}
	}
	switch {
	case ti.Kind == check.TkReal && !check.IsSingle(ti) && ti.HardwareName == "" && !check.IsExact(ti) && a.real && b.real:
		switch bx.Op {
		case scan.PLUS:
			return addReal(a, b), true
		case scan.MINUS:
			return subReal(a, b), true
		default:
			return mulReal(a, b), true
		}
	case (ti.Kind == check.TkIntegral || ti.Kind == check.TkRange || ti.Kind == check.TkCountable) && ti.HwBits == 0 && !a.real && !b.real:
		switch bx.Op {
		case scan.PLUS:
			return addInt(a, b), true
		case scan.MINUS:
			return subInt(a, b), true
		default:
			return mulInt(a, b), true
		}
	}
	return r.fallback(x), false
}

// intOperand: v is a plain integer: the variable of a `for` over a range, a
// variable of a declared integer type, or an integer literal.
func (r *region) intOperand(v int) bool {
	if d, ok := r.declared(v); ok && !d.real {
		return true
	}
	d := r.def[v]
	if d == nil {
		return false
	}
	if d.Op == ICopy && len(d.Args) == 1 {
		if _, isFor := d.Src.(*parse.ForStmt); isFor {
			n := r.def[d.Args[0].V]
			return n != nil && n.Op == IOp && n.Class == CIter && n.What == "next" && len(n.Args) == 1 && r.iterOver[n.Args[0].V]
		}
	}
	if d.Op == IConst {
		l, ok := lit(d, r.cr)
		return ok && !l.real
	}
	return false
}

func (r *region) fallback(x *Instr) ival {
	if ti := r.resultType(x); ti != nil {
		if iv, ok := ivalOfType(ti); ok {
			return iv
		}
	}
	if r.isReal(x) {
		return realTop()
	}
	return intTop()
}

// ---- refinement at a branch ----------------------------------------------

// cmpOf is the comparison a branch tests, when the block holds it.
type cmpInfo struct {
	op   scan.TokenKind
	a, b int
}

func (r *region) branchCmp(b *Block) (cmpInfo, bool) {
	if b.Term.Tag != TCbr {
		return cmpInfo{}, false
	}
	for k := len(b.Instrs) - 1; k >= 0; k-- {
		x := b.Instrs[k]
		if len(x.T) == 1 && x.T[0] == b.Term.X {
			bx, ok := x.Src.(*parse.BinaryExpr)
			if x.Op != IOp || x.Class != CPrim || x.What != "binary" || !ok || len(x.Args) != 2 {
				return cmpInfo{}, false
			}
			switch bx.Op {
			case scan.LT, scan.GT, scan.LTEQ, scan.GTEQ, scan.EQEQ:
			default:
				return cmpInfo{}, false
			}
			// the operands are what they were at the comparison
			for _, y := range b.Instrs[k+1:] {
				for _, t := range y.T {
					if t == x.Args[0].V || t == x.Args[1].V {
						return cmpInfo{}, false
					}
				}
			}
			if r.fn.Vars[x.Args[0].V].Kind.Ref || r.fn.Vars[x.Args[1].V].Kind.Ref {
				return cmpInfo{}, false
			}
			return cmpInfo{op: bx.Op, a: x.Args[0].V, b: x.Args[1].V}, true
		}
	}
	return cmpInfo{}, false
}

// refine narrows a and b on the edge where `a op b` holds (taken) or not.
func (r *region) refine(st state, cm cmpInfo, taken bool) {
	op := cm.op
	if !taken {
		switch op {
		case scan.LT:
			op = scan.GTEQ
		case scan.LTEQ:
			op = scan.GT
		case scan.GT:
			op = scan.LTEQ
		case scan.GTEQ:
			op = scan.LT
		default:
			return // not equal: nothing
		}
	}
	a, b := cm.a, cm.b
	switch op {
	case scan.GT:
		op, a, b = scan.LT, b, a
	case scan.GTEQ:
		op, a, b = scan.LTEQ, b, a
	}
	// now a < b, a <= b or a == b
	ia, ib := r.get(st, a), r.get(st, b)
	if ia.real != ib.real {
		return
	}
	if ia.real {
		switch op {
		case scan.LT, scan.LTEQ:
			st[a] = r.pin(a, realIv(ia.flo, math.Min(ia.fhi, ib.fhi)))
			st[b] = r.pin(b, realIv(math.Max(ib.flo, ia.flo), ib.fhi))
		case scan.EQEQ:
			m := meetIv(ia, ib)
			st[a], st[b] = r.pin(a, m), r.pin(b, m)
		}
		return
	}
	one := big.NewInt(1)
	strict := op == scan.LT
	switch op {
	case scan.LT, scan.LTEQ:
		na := ia
		if ib.hi != nil {
			h := ib.hi
			if strict {
				h = new(big.Int).Sub(h, one)
			}
			na.hi = bigMin(na.hi, h)
		}
		// a <= b (-1): a symbolic bound of b, or b itself when b is unchanged
		off := big.NewInt(0)
		if strict {
			off = big.NewInt(-1)
		}
		if s := r.symOfVar(b); s != 0 {
			na.sym, na.c = s, off
		} else if ib.sym != 0 {
			na.sym, na.c = ib.sym, new(big.Int).Add(ib.c, off)
		}
		nb := ib
		if ia.lo != nil {
			l := ia.lo
			if strict {
				l = new(big.Int).Add(l, one)
			}
			nb.lo = bigMax(nb.lo, l)
		}
		st[a], st[b] = r.pin(a, na), r.pin(b, nb)
	case scan.EQEQ:
		m := meetIv(ia, ib)
		st[a], st[b] = r.pin(a, m), r.pin(b, m)
	}
}

// ---- the fixed point -----------------------------------------------------

type outcome struct {
	removed map[*Instr]bool
	fold    map[int]int // block -> the block its decided branch goes to
	fails   []site
	ok      bool
}

func (r *region) transferBlock(bi int, st state) []edgeSt {
	b := r.fn.Blocks[bi]
	for _, x := range b.Instrs {
		r.stepInstr(st, x)
	}
	var outs []edgeSt
	switch b.Term.Tag {
	case TGoto:
		outs = append(outs, edgeSt{b.Term.To[0], st})
	case TCbr:
		cm, haveCmp := r.branchCmp(b)
		for k, to := range b.Term.To {
			s := st.clone()
			if haveCmp {
				r.refine(s, cm, k == 0)
			}
			outs = append(outs, edgeSt{to, s})
		}
	case TSwitch:
		for _, to := range b.Term.To {
			outs = append(outs, edgeSt{to, st.clone()})
		}
	}
	return outs
}

// fixpoint iterates the region to a stable state: at most maxRounds rounds,
// then the variables still changing are pinned at their declared type and
// maxRounds more. It reports false when that is not stable.
func (r *region) fixpoint(entry state) bool {
	for attempt := 0; attempt < 2; attempt++ {
		r.inSt = map[int]state{}
		r.outEdges = map[int][]edgeSt{}
		var last map[int]bool // the variables that changed in the last round
		for round := 1; round <= maxRounds; round++ {
			changed := map[int]bool{}
			for _, bi := range r.blocks {
				var cur state
				if bi == r.head {
					cur = entry
				}
				for p, edges := range r.outEdges {
					for _, e := range edges {
						if e.to == bi {
							cur = r.joinState(cur, e.st)
						}
					}
					_ = p
				}
				if cur == nil {
					continue
				}
				if old, ok := r.inSt[bi]; ok {
					merged := r.joinState(old, cur)
					if r.leqState(merged, old) {
						cur = old
					} else {
						for v := range merged {
							if !leqIv(merged[v], r.get(old, v)) {
								changed[v] = true
							}
						}
						cur = merged
					}
				} else {
					changed[-1] = true // a block reached for the first time
					for v := range cur {
						changed[v] = true
					}
				}
				cur = cur.clone()
				for v := range r.pinned {
					if iv, ok := cur[v]; ok {
						cur[v] = r.pin(v, iv)
					}
				}
				r.inSt[bi] = cur
				r.outEdges[bi] = r.transferBlock(bi, cur.clone())
			}
			last = changed
			if len(changed) == 0 {
				return true
			}
		}
		// not stable: pin what kept changing at its declared type
		pinnedAny := false
		for v := range last {
			if v < 0 {
				continue
			}
			if _, ok := r.declared(v); ok && r.fn.Vars[v].Name != "" && !r.pinned[v] {
				r.pinned[v] = true
				pinnedAny = true
			}
		}
		if !pinnedAny {
			return false
		}
	}
	return false
}

// entryState is the state when the loop is entered: what the variables hold
// at the end of the block that enters it.
func (r *region) entryState() state {
	st := state{}
	pre := r.fn.Blocks[r.a.pre]
	for _, x := range pre.Instrs {
		r.stepInstr(st, x)
	}
	return st
}

// ---- the checks ----------------------------------------------------------

var limit62 = new(big.Int).Lsh(big.NewInt(1), 62)

// evaluate runs the region under the seeds and decides every check it can.
func (r *region) evaluate(seeds []seed) (outcome, bool) {
	r.seeds = seeds
	r.pinned = map[int]bool{}
	entry := r.entryState()
	if !r.fixpoint(entry) {
		return outcome{}, false
	}
	out := outcome{removed: map[*Instr]bool{}, fold: map[int]int{}, ok: true}
	for _, bi := range r.blocks {
		st := r.inSt[bi]
		if st == nil {
			continue
		}
		st = st.clone()
		b := r.fn.Blocks[bi]
		for k, x := range b.Instrs {
			r.decide(&out, bi, b, k, x, st)
			r.stepInstr(st, x)
		}
	}
	return out, true
}

// decide records whether instruction k of block bi (with st its state before
// it) makes a check the intervals decide.
func (r *region) decide(out *outcome, bi int, b *Block, k int, x *Instr, st state) {
	fn := r.fn
	if x.Op != IOp || !x.Raise {
		return
	}
	switch {
	case x.Class == CPrim && x.What == "binary":
		sx, ok := x.Src.(*parse.BinaryExpr)
		if !ok || len(x.T) != 1 || len(x.Args) != 2 || (sx.Op != scan.PLUS && sx.Op != scan.MINUS && sx.Op != scan.STAR) {
			return
		}
		res, exact := r.binaryExact(st, x)
		ti := r.cr.TypeOf[sx]
		if ti == nil {
			return
		}
		if !exact {
			r.fail(out, site{instrs: []*Instr{x}, block: bi, list: -1})
			return
		}
		if ti.Kind == check.TkReal {
			if !finiteWithin(res, 1e300) {
				r.fail(out, site{instrs: []*Instr{x}, block: bi, list: -1})
				return
			}
			if ti.HasRealBounds && !r.interm(sx) && (res.flo < ti.RealLow || res.fhi > ti.RealHigh) {
				r.fail(out, site{instrs: []*Instr{x}, block: bi, list: -1})
				return
			}
			out.removed[x] = true
			return
		}
		if intWithin(res, limit62) {
			out.removed[x] = true
		} else {
			r.fail(out, site{instrs: []*Instr{x}, block: bi, list: -1})
		}
	case x.Class == CCheck && x.What == "range":
		if len(x.Args) != 1 || k+1 >= len(b.Instrs) {
			return
		}
		c := b.Instrs[k+1]
		if c.Op != ICopy || len(c.Args) != 1 || c.Args[0].V != x.Args[0].V || len(c.T) != 1 {
			return
		}
		if r.isTryChk(b, k) {
			return // a position's presence test decides it
		}
		decl, ok := r.declared(c.T[0])
		v := r.get(st, x.Args[0].V)
		if !ok || fn.Vars[c.T[0]].Name == "" || decl.real != v.real || !r.insideDeclared(v, decl) {
			r.fail(out, site{instrs: []*Instr{x, c}, block: bi, list: -1})
			return
		}
		out.removed[x], out.removed[c] = true, true
	case x.Class == CCall:
		r.decideTry(out, bi, b, k, x, st)
	case x.Class == CGet && x.What == "index":
		if len(x.Args) == 2 && r.listOK(x.Args[0].V) && r.scalarList(x) {
			r.decideIndex(out, bi, x, x.Args[0].V, r.chase(st, r.get(st, x.Args[1].V)))
		}
	case x.Class == CUpdate && x.What == "store-element":
		if len(x.Args) == 3 && r.listOK(x.Args[0].V) && r.scalarList(x) {
			// the store's NoCheck also drops its narrowing of the value to the
			// element: that must be proven too
			if !r.valueFitsElement(st, x.Args[2].V, r.listElem(x)) {
				r.fail(out, site{instrs: []*Instr{x}, block: bi, list: -1})
				return
			}
			r.decideIndex(out, bi, x, x.Args[0].V, r.chase(st, r.get(st, x.Args[1].V)))
		}
	}
}

// isTryChk: the `check:range` at k tests a `'try` result (the shape of
// decideTry's tail), whose copy has no numeric declared type.
func (r *region) isTryChk(b *Block, k int) bool {
	if k == 0 {
		return false
	}
	p := b.Instrs[k-1]
	call, ok := p.Src.(*parse.CallExpr)
	return ok && p.Op == IOp && p.Class == CCall && check.TryAttrCall(call) != nil && len(p.T) == 1 && len(b.Instrs[k].Args) == 1 && b.Instrs[k].Args[0].V == p.T[0]
}

func (r *region) insideDeclared(v, decl ival) bool {
	if v.real {
		return !math.IsInf(decl.flo, 0) && !math.IsInf(decl.fhi, 0) && v.flo >= decl.flo && v.fhi <= decl.fhi
	}
	if decl.lo != nil && (v.lo == nil || v.lo.Cmp(decl.lo) < 0) {
		return false
	}
	if decl.hi != nil && (v.hi == nil || v.hi.Cmp(decl.hi) > 0) {
		return false
	}
	return true
}

// listOK: an element access of a scalar list the region does not resize, whose
// count the symbols can name.
func (r *region) listOK(l int) bool {
	return r.fn.Vars[l].Kind.Ref && r.stable[l]
}

// chase rewrites a bound `x <= v + c` of a scalar v the region keeps through
// v's own bound (a precondition): x <= sym(v) + c + c(v).
func (r *region) chase(st state, iv ival) ival {
	for k := 0; k < 4 && iv.sym != 0; k++ {
		key := r.symOf[iv.sym-1]
		if key.list {
			break
		}
		w := r.get(st, key.v)
		if w.sym == 0 || w.real {
			break
		}
		iv.sym, iv.c = w.sym, new(big.Int).Add(iv.c, w.c)
	}
	return iv
}

// positionInList: every index in iv is an element of list l: 1 <= iv and
// iv <= count(l).
func (r *region) positionInList(iv ival, l int) bool {
	if iv.real || iv.lo == nil || iv.lo.Cmp(bigOne) < 0 || iv.sym == 0 {
		return false
	}
	k := r.symOf[iv.sym-1]
	return k.list && k.v == l && iv.c.Sign() <= 0
}

// scalarList: the element access x reads or writes a list of scalars (the
// kinds the old pass versions): the emitter's unchecked access is the one it
// knows.
func (r *region) scalarList(x *Instr) bool {
	return r.listElem(x) != nil
}

// listElem: the element type of the list x indexes, when it is a list of
// scalars (nil otherwise).
func (r *region) listElem(x *Instr) *check.TypeInfo {
	var arr parse.Expr
	switch s := x.Src.(type) {
	case *parse.IndexExpr:
		arr = s.Array
	case *parse.NameBindStmt:
		if ix, ok := s.LHS.(*parse.IndexExpr); ok {
			arr = ix.Array
		}
	case *parse.CompoundAssignStmt:
		if ix, ok := s.LHS.(*parse.IndexExpr); ok {
			arr = ix.Array
		}
	}
	if arr == nil {
		return nil
	}
	ti := r.cr.TypeOf[arr]
	if ti != nil && ti.Kind == check.TkSequence && !check.IsBounded(ti) && scalarSlotElem(elemOf(ti)) {
		return elemOf(ti)
	}
	return nil
}

// valueFitsElement: the interval of v lies inside the element type's.
func (r *region) valueFitsElement(st state, v int, el *check.TypeInfo) bool {
	if el == nil {
		return false
	}
	if el.Kind == check.TkBoolean {
		return true
	}
	decl, ok := ivalOfType(el)
	if !ok {
		return false
	}
	iv := r.get(st, v)
	return iv.real == decl.real && r.insideDeclared(iv, decl)
}

func (r *region) decideIndex(out *outcome, bi int, x *Instr, l int, idx ival) {
	if r.positionInList(idx, l) {
		out.removed[x] = true
		return
	}
	r.fail(out, site{instrs: []*Instr{x}, block: bi, idx: idx, list: l})
}

// decideTry decides `p = Position(xs)'try(i)` and its presence test: a call,
// the range check of its result, a copy and `exists` ending the block, the
// branch on it.
func (r *region) decideTry(out *outcome, bi int, b *Block, k int, x *Instr, st state) {
	call, ok := x.Src.(*parse.CallExpr)
	if !ok || len(x.T) != 1 || len(x.Args) != 2 {
		return
	}
	at := check.TryAttrCall(call)
	if at == nil || check.PositionTypeCall(at.X) == nil {
		return
	}
	l, idx := x.Args[0].V, x.Args[1].V
	if !r.fn.Vars[l].Kind.Ref || x.Args[0].M != Val || x.Args[1].M != Val || r.fn.Vars[idx].Kind.Ref {
		return
	}
	t := x.T[0]
	if k+4 != len(b.Instrs) || r.a.uses[t] != 2 {
		return
	}
	chk, cp, ex := b.Instrs[k+1], b.Instrs[k+2], b.Instrs[k+3]
	if chk.Op != IOp || chk.Class != CCheck || chk.What != "range" || len(chk.Args) != 1 || chk.Args[0].V != t ||
		cp.Op != ICopy || len(cp.Args) != 1 || cp.Args[0].V != t || len(cp.T) != 1 ||
		ex.Op != IOp || ex.Class != CPrim || ex.What != "exists" || len(ex.Args) != 1 || ex.Args[0].V != cp.T[0] || len(ex.T) != 1 ||
		b.Term.Tag != TCbr || b.Term.X != ex.T[0] || len(b.Term.To) != 2 || !r.in[b.Term.To[0]] || !r.in[b.Term.To[1]] ||
		r.a.uses[ex.T[0]] != 1 {
		return
	}
	lti := r.cr.TypeOf[check.PositionTypeCall(at.X).Args[0].Value]
	if lti == nil || lti.Kind != check.TkSequence || check.IsBounded(lti) || !scalarSlotElem(elemOf(lti)) || !r.stable[l] {
		return
	}
	iv := r.chase(st, r.get(st, idx))
	if r.positionInList(iv, l) {
		out.removed[x], out.removed[chk] = true, true
		out.fold[bi] = b.Term.To[0]
		return
	}
	r.fail(out, site{instrs: []*Instr{x, chk}, block: bi, idx: iv, list: l})
}

func (r *region) fail(out *outcome, s site) { out.fails = append(out.fails, s) }

// ---- candidate preconditions ---------------------------------------------

// symbolicSeed is the precondition that would decide an index or a position
// whose bound is `v + c` for a value v the region does not change: v + c <=
// count(list).
func (r *region) symbolicSeed(s site) (seed, bool) {
	if s.list < 0 || s.idx.real || s.idx.lo == nil || s.idx.lo.Cmp(bigOne) < 0 || s.idx.sym == 0 {
		return seed{}, false
	}
	k := r.symOf[s.idx.sym-1]
	if k.list || !r.invariant(k.v) || !r.stable[s.list] {
		return seed{}, false
	}
	if r.declaredIsReal(k.v) {
		return seed{}, false
	}
	// idx <= v + c, and v + c <= count(list)  <=>  v <= count(list) - c
	return seed{v: k.v, list: s.list + 1, c: new(big.Int).Neg(s.idx.c)}, true
}

func (r *region) declaredIsReal(v int) bool {
	d, ok := r.declared(v)
	return ok && d.real
}

// numericSeeds bisects j in |x| <= 2^j for the invariant numbers the region
// reads: the largest j that decides everything the smallest j decides.
func (r *region) numericSeeds(base []seed, cur outcome) ([]seed, outcome, bool) {
	var xs []int
	seen := map[int]bool{}
	for _, bi := range r.blocks {
		for _, x := range r.fn.Blocks[bi].Instrs {
			for _, ar := range x.Args {
				if !seen[ar.V] && r.invariant(ar.V) && ar.M == Val {
					seen[ar.V] = true
					if _, ok := r.declared(ar.V); ok {
						xs = append(xs, ar.V)
					}
				}
			}
		}
	}
	sort.Ints(xs)
	if len(xs) == 0 || len(xs) > 8 {
		return nil, cur, false
	}
	mk := func(j int) []seed {
		ss := append([]seed(nil), base...)
		for _, v := range xs {
			ss = append(ss, seed{v: v, j: j})
		}
		return ss
	}
	lo, hi := -1074, 1023
	tight, ok := r.evaluate(mk(lo))
	if !ok || len(tight.removed) <= len(cur.removed) {
		return nil, cur, false
	}
	covers := func(o outcome) bool {
		for x := range tight.removed {
			if !o.removed[x] {
				return false
			}
		}
		return true
	}
	// lo works (it is `tight`); find the largest j that still covers it
	best := lo
	for lo < hi {
		mid := lo + (hi-lo+1)/2
		o, ok := r.evaluate(mk(mid))
		if ok && covers(o) {
			lo, best = mid, mid
		} else {
			hi = mid - 1
		}
	}
	res, ok := r.evaluate(mk(best))
	if !ok {
		return nil, cur, false
	}
	var num []seed
	for _, v := range xs {
		num = append(num, seed{v: v, j: best})
	}
	return num, res, true
}

// minimise drops each seed that decides nothing the others do not.
func (r *region) minimise(seeds []seed, best outcome) ([]seed, outcome) {
	for i := len(seeds) - 1; i >= 0; i-- {
		try := append(append([]seed(nil), seeds[:i]...), seeds[i+1:]...)
		o, ok := r.evaluate(try)
		if ok && len(o.removed) == len(best.removed) {
			seeds, best = try, o
		}
	}
	res, ok := r.evaluate(seeds)
	if !ok {
		return nil, outcome{}
	}
	return seeds, res
}

// tested: every seed can be tested before the loop (its variables are values
// the block that enters the loop can read).
func (r *region) tested(seeds []seed) bool {
	for _, s := range seeds {
		if !r.invariant(s.v) || (s.list > 0 && !s.c.IsInt64()) {
			return false
		}
		if s.list > 0 && !r.stable[s.list-1] {
			return false
		}
	}
	return true
}

// plan fills the loop plan: the marks, the folded branches and the tests.
func (r *region) plan(seeds []seed, o outcome) {
	p := r.a.plan
	for x := range o.removed {
		p.noCheck[x] = true
	}
	for bi, to := range o.fold {
		p.foldCbr[bi] = to
	}
	for _, s := range seeds {
		x := &Instr{Op: IOp, Class: CPrim, T: []int{r.fn.NewVar("", Raw)}, Src: r.a.lp.Src}
		if s.list > 0 {
			x.What = "lr-sym"
			x.Args = []Arg{{s.v, Val}, {s.list - 1, Val}}
			x.Limit = s.c.Int64()
		} else {
			x.What = "lr-abs"
			x.Args = []Arg{{s.v, Val}}
			x.Aux = int64(s.j)
		}
		p.extra = append(p.extra, x)
	}
	p.interval = true
}

// String renders an interval for diagnostics and tests.
func (a ival) String() string {
	b := func(x *big.Int) string {
		if x == nil {
			return "inf"
		}
		return x.String()
	}
	if a.real {
		return "[" + strconv.FormatFloat(a.flo, 'g', -1, 64) + ", " + strconv.FormatFloat(a.fhi, 'g', -1, 64) + "]"
	}
	s := "[" + b(a.lo) + ", " + b(a.hi) + "]"
	if a.sym != 0 {
		s += " <= sym" + strconv.Itoa(a.sym) + "+" + b(a.c)
	}
	return s
}
