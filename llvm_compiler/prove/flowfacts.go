package prove

// Facts through flows (finding #1332, Proof.lean `RelDom.elimVar`, `factsJoin`,
// `shiftFactsI`, `lentKill`): what a scope's pop, a join of two branches, a loan
// and a bounded increment do to the relational facts. Every definition mirrors its
// Lean namesake; acceptance is the Lean core's.

import "math/big"

// The stages of finding #1332 not yet in the Lean reference (R-00-VERIFY-7: Lean
// first). Stage A (facts through exits, `if`, `case`, loans and loop leaving, with
// elimination at a scope's pop and the entailment join) is on; each flag below
// turns on the code of a later stage once its Lean counterpart is proven.
const (
	stageIncrement = true  // stage B: `x = x +- e` shifts the facts by the interval of e (Lean `shiftFactsI`)
	stageLoopCands = true  // stage C: `loopCands`, and `carryKept` comparing by terms and a constant at least
	stageNonneg    = true  // stage D: `-count(q) <= 0` of the list parameters at the entry (Lean `nonnegCounts`)
)

// popCap bounds the facts a scope's pop adds by elimination (Lean `RelDom.elimCap`).
const popCap = 64

// bareCoefOnly: the sum of the coefficients of the bare atom x in f, and whether
// every term of f that mentions x is that atom (Lean `bareCoef`, `onlyBare`).
func bareCoefOnly(f Lin, x string) (*big.Int, bool) {
	a := bi(0)
	for _, t := range f.Ts {
		if !t.A.mentionsA(x) {
			continue
		}
		if t.A.X != x || t.A.Path != "" {
			return nil, false
		}
		a = add(a, t.K)
	}
	return a, true
}

// elimOn: d and f, with bare x of opposite signs (coefficients p and q), combined
// to eliminate x (Fourier-Motzkin): |q|·d + |p|·f, normalised and tightened (Lean
// `RelDom.elimOn`).
func elimOn(p, q *big.Int, d, f Lin) Lin {
	g := d.scale(new(big.Int).Abs(q)).add(f.scale(new(big.Int).Abs(p))).norm()
	if tg, ok := tighten(g); ok {
		return tg
	}
	return g
}

// elimVar: the facts after the variable x leaves scope, by Fourier-Motzkin
// elimination of its bare atom: the facts that do not mention x, and each pair
// of a fact with x positive and one with x negative combined to cancel it, at
// most popCap (Lean `RelDom.elimVar`). A fact that reads x otherwise is dropped.
func elimVar(x string, fs Facts) Facts {
	var zero, pos, neg Facts
	var pc, nc []*big.Int
	for _, f := range fs {
		if !f.mentions(x) {
			zero = append(zero, f)
			continue
		}
		a, ok := bareCoefOnly(f, x)
		if !ok {
			continue
		}
		switch a.Sign() {
		case 1:
			pos, pc = append(pos, f), append(pc, a)
		case -1:
			neg, nc = append(neg, f), append(nc, a)
		}
	}
	out := append(Facts{}, zero...)
	n := 0
	for i, p := range pos {
		for j, q := range neg {
			if n >= popCap {
				return out
			}
			out = append(out, elimOn(pc[i], nc[j], p, q))
			n++
		}
	}
	return out
}

// popFacts: the facts fs of the state sb once its bindings beyond those of st
// are popped: each eliminated (`elimVar`), then the facts over st's variables
// kept (Lean `AFState.outerIn`).
func popFacts(fs Facts, sb AState, st AState) Facts {
	for i := len(sb) - 1; i >= len(st); i-- {
		fs = elimVar(sb[i].X, fs)
	}
	return fs.keepIn(st)
}

func sameTs(a, b []term) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].A != b[i].A || a[i].K.Cmp(b[i].K) != 0 {
			return false
		}
	}
	return true
}

const entailMult = 8   // the largest multiplier of a fact in `entails`
const entailPairs = 48 // the most facts searched for a pair

// entails: the facts fs give g <= 0 on their own, from one fact, or the sum of
// two with multipliers (Lean `RelDom.entails`): g's terms are the multiples'
// and its constant at most the multiples' sum. No interval is consulted, so the
// conclusion holds wherever the facts do.
func entails(fs Facts, g Lin) bool {
	gt := g.norm()
	gn := make([]Lin, len(fs))
	for i, f := range fs {
		gn[i] = f.norm()
	}
	for _, f := range gn {
		if sameTs(f.Ts, gt.Ts) && f.C.Cmp(gt.C) >= 0 {
			return true
		}
	}
	if len(gt.Ts) == 0 || len(gn) > entailPairs {
		return false
	}
	a0, g0 := gt.Ts[0].A, gt.Ts[0].K
	coef := func(l Lin) *big.Int {
		for _, t := range l.Ts {
			if t.A == a0 {
				return t.K
			}
		}
		return bi(0)
	}
	hit := func(f1, f2 Lin, m1, m2 int64) bool {
		s := f1.scale(bi(m1)).add(f2.scale(bi(m2))).norm()
		return sameTs(s.Ts, gt.Ts) && s.C.Cmp(gt.C) >= 0
	}
	for _, f1 := range gn {
		c1 := coef(f1)
		for _, f2 := range gn {
			c2 := coef(f2)
			for m1 := int64(1); m1 <= entailMult; m1++ {
				// g's first coefficient is m1·c1 + m2·c2
				num := new(big.Int).Sub(g0, new(big.Int).Mul(bi(m1), c1))
				if c2.Sign() == 0 {
					if num.Sign() != 0 {
						continue
					}
					for m2 := int64(1); m2 <= entailMult; m2++ {
						if hit(f1, f2, m1, m2) {
							return true
						}
					}
					continue
				}
				q, r := new(big.Int).QuoRem(num, c2, new(big.Int))
				if r.Sign() != 0 || q.Sign() <= 0 || q.Cmp(bi(entailMult)) > 0 {
					continue
				}
				if hit(f1, f2, m1, q.Int64()) {
					return true
				}
			}
		}
	}
	return false
}

// joinFacts: the facts of the join of two branches (Lean `RelDom.factsJoin`):
// those of one the other entails, each holds on whichever branch ran.
func joinFacts(a, b Facts) Facts {
	var out Facts
	for _, g := range a {
		if entails(b, g) {
			out = append(out, g)
		}
	}
	n := len(out)
	for _, g := range b {
		dup := false
		for _, h := range out[:n] {
			if sameLin(g, h) {
				dup = true
				break
			}
		}
		if !dup && entails(a, g) {
			out = append(out, g)
		}
	}
	return out
}

// lentKill: the facts after a call lent the variables of args (Lean `lentKill`):
// those that do not mention a lent variable.
func lentKill(args []Arg, fs Facts) Facts {
	for _, a := range args {
		if a.Loan {
			fs = fs.kill(a.X)
		}
	}
	return fs
}

// shiftI: the facts after x grew by an amount in lo..hi (nil: unbounded): the old
// x is the new x minus the step, so a fact over the bare x alone among x's paths,
// with coefficient a, holds with its constant lowered by a·hi (a >= 0) or a·lo
// (a < 0); a fact the bound does not exist for, or that reads x otherwise, is
// dropped (Lean `shiftFactsI`).
func (fs Facts) shiftI(x string, lo, hi *big.Int) Facts {
	var out Facts
	for _, f := range fs {
		a, ok := bareCoefOnly(f, x)
		if !ok {
			continue
		}
		if a.Sign() == 0 {
			out = append(out, f)
			continue
		}
		d := hi
		if a.Sign() < 0 {
			d = lo
		}
		if d == nil {
			continue
		}
		out = append(out, Lin{C: new(big.Int).Sub(f.C, new(big.Int).Mul(a, d)), Ts: f.Ts})
	}
	return out
}

// incOf: `x = x + e'` or `x = x - e'` (negated true) (Lean `RelDom.incOf`); an
// integer literal e' is also `shiftOf`, which is tried first.
func incOf(x string, e *Expr) (*Expr, bool, bool) {
	if e.K != EPrim || len(e.Args) != 2 || e.Args[0].K != EVar || e.Args[0].X != x {
		return nil, false, false
	}
	switch {
	case isPrim(e, "add", 2):
		return e.Args[1], false, true
	case isPrim(e, "sub", 2):
		return e.Args[1], true, true
	}
	return nil, false, false
}

// coefOf: the sum of the coefficients of the atom a in f (after `norm`: its coefficient).
func coefOf(f Lin, a atom) *big.Int {
	k := bi(0)
	for _, t := range f.Ts {
		if t.A == a {
			k = add(k, t.K)
		}
	}
	return k
}

func mentionsAtom(f Lin, a atom) bool {
	for _, t := range f.Ts {
		if t.A == a {
			return true
		}
	}
	return false
}

// loopCands: the facts a counted `for x in c` or `for i in lo..count(c)` (the translation's `while TRUE` with
// the hidden counter i from 1, its test `count(c) - 1 < i` and its step `i = i + 1`)
// adds to its heads, each derived from the entry facts fs (Lean `loopCands`,
// finding #1332). The counter stays within the count, `i - count(c) <= 0`, and each
// accumulator a that adds at most `s` per pass stays within its entry bound plus `s`
// per completed pass: `a - s·i + C <= 0`, the sum of an entry fact `a - A <= 0` and
// `s` times one on the counter `L - i <= 0` (`s` negative: `i - U <= 0` and `-s`
// times it). A candidate the iterations do not keep is no use: `run` drops them all.
func loopCands(fn *Fn, st0, head0 AState, fs Facts, body []*Stmt) Facts {
	c, ok := countedLoop(body)
	if !ok || c.down || c.k.Cmp(bi(1)) != 0 {
		return nil
	}
	h := c.h
	if !(isPrim(h, "sub", 2) && isPrim(h.Args[0], "count", 1) && h.Args[0].Args[0].K == EVar && isIntVal(h.Args[1]) && h.Args[1].V.N.Cmp(bi(1)) == 0) {
		return nil
	}
	i := atom{X: c.i}
	cnt := atom{h.Args[0].Args[0].X, "." + countF}
	g := linAtom(i).sub(linAtom(cnt))
	if !entails(fs, g) {
		return nil
	}
	out := Facts{g}
	var accs []acc
	accs = append(accs, accumulators(c.pre)...)
	nu := len(accs)
	accs = append(accs, condAccs(c.pre)...)
	for idx, q := range accs {
		hi := accStep(head0, q).Hi
		if hi == nil {
			continue
		}
		s := hi
		if idx >= nu && s.Sign() < 0 {
			s = bi(0)
		}
		a := atom{X: q.a}
		var fa, fb *Lin
		for k := range fs {
			f := fs[k].norm()
			if fa == nil && coefOf(f, a).Cmp(bi(1)) == 0 && !mentionsAtom(f, i) && onlyBareOf(f, q.a) {
				fa = &f
			}
			want := bi(-1)
			if s.Sign() < 0 {
				want = bi(1)
			}
			if fb == nil && s.Sign() != 0 && coefOf(f, i).Cmp(want) == 0 && !mentionsAtom(f, a) && onlyBareOf(f, c.i) {
				fb = &f
			}
		}
		switch {
		case fa == nil:
			continue
		case s.Sign() == 0:
			out = append(out, *fa)
		case fb != nil:
			out = append(out, fa.add(fb.scale(new(big.Int).Abs(s))).norm())
		}
	}
	// only what the entry facts entail is a candidate (Lean `loopCands` filters by `entails`)
	var kept Facts
	for _, g := range out {
		if entails(fs, g) {
			kept = append(kept, g)
		}
	}
	return kept
}

// onlyBareOf: every term of f that mentions x is the bare atom x.
func onlyBareOf(f Lin, x string) bool {
	_, ok := bareCoefOnly(f, x)
	return ok
}

// nonnegCounts: the facts `-count(q) <= 0` of the list and string parameters of fn
// (Lean `nonnegCounts`): at its entry a parameter holds a value, whose length is a
// natural number.
func nonnegCounts(fn *Fn) Facts {
	var out Facts
	for _, q := range fn.Params {
		if lenRen(q.Ty) {
			out = append(out, linAtom(atom{q.Name, "." + countF}).scale(bi(-1)))
		}
	}
	return out
}

// negOpt: the negation of a bound (nil, unbounded, stays so).
func negOpt(a *big.Int) *big.Int {
	if a == nil {
		return nil
	}
	return new(big.Int).Neg(a)
}
