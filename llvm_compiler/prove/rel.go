package prove

// Relational facts (finding #701, Proof.lean namespace `RelDom`): linear forms
// over atoms (a variable or a field path of one), facts `f <= 0` produced by
// a function's `require` and by `if` conditions, consulted where an integer
// expression's interval is bound (a declaration, an assignment, a return).
// Every definition mirrors its Lean namesake; acceptance is the Lean core's.

import (
	"math/big"
	"strings"
)

// atom is a variable and a field path in it, encoded "x" or "x.f.g"
// (Lean `Atom := String × List String`; names never contain a dot).
type atom struct {
	X    string
	Path string // "" or ".f.g"
}

type term struct {
	A atom
	K *big.Int
}

// Lin is c + Σ k·x.
type Lin struct {
	C  *big.Int
	Ts []term
}

// Facts: each f says f <= 0.
type Facts []Lin

// sameLin: one constant and one list of terms (Lean `factsMeet`'s comparison).
func sameLin(a, b Lin) bool {
	if a.C.Cmp(b.C) != 0 || len(a.Ts) != len(b.Ts) {
		return false
	}
	for i := range a.Ts {
		if a.Ts[i].A != b.Ts[i].A || a.Ts[i].K.Cmp(b.Ts[i].K) != 0 {
			return false
		}
	}
	return true
}

// meet: the facts of fs that gs also holds (Lean `RelDom.factsMeet`): at the
// join of two branches each holds on its own path, so these hold on both.
func (fs Facts) meet(gs Facts) Facts {
	var out Facts
	for _, f := range fs {
		for _, g := range gs {
			if sameLin(f, g) {
				out = append(out, f)
				break
			}
		}
	}
	return out
}

func linConst(n *big.Int) Lin { return Lin{C: n} }
func linAtom(a atom) Lin      { return Lin{C: bi(0), Ts: []term{{a, bi(1)}}} }

func (a Lin) add(b Lin) Lin {
	ts := make([]term, 0, len(a.Ts)+len(b.Ts))
	ts = append(append(ts, a.Ts...), b.Ts...)
	return Lin{C: add(a.C, b.C), Ts: ts}
}

func (a Lin) addNormalized(b Lin) Lin {
	return Lin{C: add(a.C, b.C), Ts: normalizeTerms(a.Ts, b.Ts)}
}

func (a Lin) scale(k *big.Int) Lin {
	ts := make([]term, len(a.Ts))
	for i, t := range a.Ts {
		ts[i] = term{t.A, mul(k, t.K)}
	}
	return Lin{C: mul(k, a.C), Ts: ts}
}

func (a Lin) sub(b Lin) Lin { return a.add(b.scale(bi(-1))) }

func atomOf(e *Expr) (atom, bool) {
	switch e.K {
	case EVar:
		return atom{X: e.X}, true
	case EField:
		if e.X == callF || e.X == mulF || e.X == powF || e.X == powFm {
			return atom{}, false
		}
		a, ok := atomOf(e.E)
		if !ok {
			return atom{}, false
		}
		return atom{a.X, a.Path + "." + e.X}, true
	case EPrim:
		// count(p) of a variable or field path p (Lean `atomOf`, finding #814 (c))
		if isPrim(e, "count", 1) || isPrim(e, "checkedAtCount", 2) {
			if a, ok := atomOf(e.Args[len(e.Args)-1]); ok {
				return atom{a.X, a.Path + "." + countF}, true
			}
		}
		// 2 ** (p - 1) of a variable or field path p (Lean `atomOf`, finding #996)
		if isPow2(e) {
			if x := e.Args[1]; isPrim(x, "sub", 2) && x.Args[1].K == EVal && x.Args[1].V.K == VInt && x.Args[1].V.N.Cmp(bi(1)) == 0 {
				if a, ok := atomOf(x.Args[0]); ok && !isKey(a.X) {
					return atom{a.X, a.Path + "." + powFm}, true
				}
				return atom{}, false
			}
		}
		// 2 ** p of a variable or field path p (Lean `atomOf`, finding #996)
		if isPow2(e) {
			if a, ok := atomOf(e.Args[1]); ok && !isKey(a.X) {
				return atom{a.X, a.Path + "." + powF}, true
			}
		}
	}
	return atom{}, false
}

// isPow2: the integer power 2 ** p with a run-time exponent p.
func isPow2(e *Expr) bool {
	return isPrim(e, "ipow", 2) && e.Args[0].K == EVal && e.Args[0].V.K == VInt && e.Args[0].V.N.Cmp(bi(2)) == 0
}

// powF is the path step of a power atom (Lean `RelDom.powF`, finding #996):
// 2 ** p of an atom "x.p" is the atom "x.p.#pow2", its value 2 raised to the
// atom's value when that is a natural number. A field named powF is no atom.
const powF = "#pow2"

// powFm is the path step of a halved power atom (Lean `RelDom.powFm`, finding
// #996): 2 ** (p - 1) of an atom "x.p" is "x.p.#pow2m1", 2 raised to one less
// than the atom's value when that is at least 1. Where an evaluated condition
// reads it, 2 ** p is twice it (powRels).
const powFm = "#pow2m1"

// powAVm: what is known of 2 ** (p - 1) from what is known of p (Lean `powAVm`).
func powAVm(v *AVal) *AVal {
	return powAV(anum(relItvOf(v).add(rng(bi(-1), bi(-1)))))
}

// powAV: what is known of 2 ** p from what is known of p (Lean `powAV`): the
// exact power of an exponent known exactly, else `Itv.ipow` from at least 0,
// and at least 1 in any case.
func powAV(v *AVal) *AVal {
	i := relItvOf(v)
	if i.Lo != nil && i.Hi != nil && i.Lo.Cmp(i.Hi) == 0 && i.Lo.Sign() >= 0 {
		p := new(big.Int).Exp(bi(2), i.Lo, nil)
		return anum(rng(p, p))
	}
	m := bi(0)
	if i.Lo != nil && i.Lo.Sign() > 0 {
		m = i.Lo
	}
	r := ipowItv(rng(bi(2), bi(2)), m, i.Hi)
	lo := bi(1)
	if r.Lo != nil && r.Lo.Cmp(bi(1)) > 0 {
		lo = r.Lo
	}
	return anum(Itv{lo, r.Hi})
}

// countF is the path step of a length: count(xs) of a variable xs is the atom
// "xs.#count" (Lean `RelDom.countF`, finding #756); a record never holds both a
// field and a length.
const countF = "#count"

// callF is the path step of a call atom (Lean `RelDom.callF`, findings #814,
// #819): f(y1, …, yn) of variables is the atom "f.#call.y1….yn"; a field named
// callF is no atom, so no path of a variable is a call atom.
const callF = "#call"

// mulF is the path step of a product atom (Lean `RelDom.mulF`, finding #875):
// the product of the atoms "x.p" and "y.q" is the atom "x.p.#mul.y.q"
// (mulA); its value is the product of the factors' values. A field named mulF
// is no atom, so no path of a variable is a product atom.
const mulF = "#mul"

// mulA: the product atom of two atoms (Lean `mulA`).
func mulA(a, b atom) atom { return atom{a.X, a.Path + "." + mulF + "." + b.X + b.Path} }

// mulDec: the two factors of a product atom, split at the first mulF step;
// neither is a call atom or a product atom, and neither is read from a key
// (Lean `mulDec`).
func mulDec(a atom) (atom, atom, bool) {
	st := a.steps()
	i := -1
	for k, f := range st {
		if f == mulF {
			i = k
			break
		}
	}
	if i < 0 || i+1 >= len(st) {
		return atom{}, atom{}, false
	}
	join := func(fs []string) string {
		if len(fs) == 0 {
			return ""
		}
		return "." + strings.Join(fs, ".")
	}
	a1 := atom{a.X, join(st[:i])}
	a2 := atom{st[i+1], join(st[i+2:])}
	if a.isCallA() || a2.isCallA() || contains(st[i+2:], mulF) || isKey(a.X) || isKey(a2.X) {
		return atom{}, atom{}, false
	}
	return a1, a2, true
}

// mulOK: two atoms form a product atom that splits back into them (Lean
// `mulOK`): neither is a call atom or a product atom, neither is read from a
// key.
func mulOK(a, b atom) bool {
	x, y, ok := mulDec(mulA(a, b))
	return ok && x == a && y == b
}

// isMulA: the atom is a product atom (Lean `isMulA`).
func (a atom) isMulA() bool {
	_, _, ok := mulDec(a)
	return ok
}

// isCallA: the atom is a call atom (Lean `isCallA`).
func (a atom) isCallA() bool {
	return a.Path == "."+callF || strings.HasPrefix(a.Path, "."+callF+".")
}

// steps: the path's names (Lean `a.2`).
func (a atom) steps() []string {
	if a.Path == "" {
		return nil
	}
	return strings.Split(a.Path[1:], ".")
}

// mentionsA: the atom depends on x: it is x or a path of x, a call atom with
// x among its arguments, or a product atom with x in its path (Lean
// `mentionsA`).
func (a atom) mentionsA(x string) bool {
	if a.X == x {
		return true
	}
	if a.isCallA() || a.isMulA() {
		for _, y := range a.steps() {
			if argBase(y) == x {
				return true
			}
		}
	}
	return false
}

// linOf is the linear form of an integer expression, if it is one. Proof mode
// only: a constant reads as its initialiser and a scale-0 non-float conversion
// as its operand, as `peval` reads them (the core translation has neither).
func linOf(p *Program, e *Expr) (Lin, bool) {
	switch e.K {
	case EVal:
		if e.V.K == VInt {
			return linConst(e.V.N), true
		}
	case EVar, EField:
		if a, ok := atomOf(e); ok {
			return linAtom(a), true
		}
	case ECall:
		if p != nil {
			if a, ok := callAtom(p, e); ok {
				return linAtom(a), true
			}
		}
	case EOpaque:
		if (e.Inline || e.Conv && e.Scale == 0 && e.Ty != nil && e.Ty.K != TFloat) && len(e.Args) == 1 {
			return linOf(p, e.Args[0])
		}
	case EPrim:
		switch {
		case isPrim(e, "add", 2), isPrim(e, "sub", 2):
			a, ok1 := linOf(p, e.Args[0])
			b, ok2 := linOf(p, e.Args[1])
			if !ok1 || !ok2 {
				return Lin{}, false
			}
			if e.Op.Op == "add" {
				return a.add(b), true
			}
			return a.sub(b), true
		case isPrim(e, "neg", 1):
			a, ok := linOf(p, e.Args[0])
			if !ok {
				return Lin{}, false
			}
			return a.scale(bi(-1)), true
		case isPrim(e, "mul", 2) && e.Args[0].K == EVal && e.Args[0].V.K == VInt:
			a, ok := linOf(p, e.Args[1])
			if !ok {
				return Lin{}, false
			}
			return a.scale(e.Args[0].V.N), true
		case isPrim(e, "mul", 2) && e.Args[1].K == EVal && e.Args[1].V.K == VInt:
			a, ok := linOf(p, e.Args[0])
			if !ok {
				return Lin{}, false
			}
			return a.scale(e.Args[1].V.N), true
		case isPrim(e, "count", 1), isPrim(e, "checkedAtCount", 2), isPow2(e):
			if a, ok := atomOf(e); ok {
				return linAtom(a), true
			}
		case isPrim(e, "mul", 2):
			// a product of two atoms read from no key (Lean `linOf`, finding #875)
			x, ok1 := atomOf(e.Args[0])
			y, ok2 := atomOf(e.Args[1])
			if ok1 && ok2 && !isKey(x.X) && !isKey(y.X) {
				return linAtom(mulA(x, y)), true
			}
		}
	}
	return Lin{}, false
}

// norm: one term per atom (Lean `normT`'s order: the last occurrence's
// position, folded from the right), zero terms dropped.
func (l Lin) norm() Lin {
	if len(l.Ts) == 0 || len(l.Ts) == 1 && l.Ts[0].K.Sign() != 0 {
		return l
	}
	return Lin{C: l.C, Ts: normalizeTerms(l.Ts, nil)}
}

// normalizeTerms folds left ++ right from the right without building the concatenation.
func normalizeTerms(left, right []term) []term {
	ts := make([]term, 0, len(left)+len(right))
	for _, side := range [2][]term{right, left} {
		for i := len(side) - 1; i >= 0; i-- {
			t := side[i]
			found := false
			for j := range ts {
				if ts[j].A == t.A {
					ts[j] = term{t.A, add(ts[j].K, t.K)}
					found = true
					break
				}
			}
			if !found {
				ts = append(ts, t)
			}
		}
	}
	out := ts[:0]
	for _, t := range ts {
		if t.K.Sign() != 0 {
			out = append(out, t)
		}
	}
	return out
}

type box func(atom) Itv

func upperI(bx box, l Lin) *big.Int {
	var sum, product big.Int
	sum.Set(l.C)
	for _, t := range l.norm().Ts {
		i := bx(t.A)
		bound := i.Hi
		if t.K.Sign() < 0 {
			bound = i.Lo
		}
		if bound == nil {
			return nil
		}
		sum.Add(&sum, product.Mul(t.K, bound))
	}
	return &sum
}

func combos(fs Facts) []Lin {
	out := append([]Lin{}, fs...)
	for _, f := range fs {
		for _, g := range fs {
			out = append(out, f.add(g))
		}
	}
	// each, divided by its first coefficient where that divides them all
	// (finding #909; Lean `tighten`)
	n := len(out)
	for _, f := range out[:n] {
		if t, ok := tighten(f); ok {
			out = append(out, t)
		}
	}
	return out
}

// tighten: a fact k·T + c <= 0 whose normalised terms all divide by
// d = |k|, the first coefficient, with d > 1, as T + ceil(c / d) <= 0: on
// integers k·T <= -c gives T <= floor(-c / d) (Lean `tighten`, finding #909).
func tighten(f Lin) (Lin, bool) {
	return tightenNormalized(f.norm())
}

func tightenNormalized(l Lin) (Lin, bool) {
	if len(l.Ts) == 0 {
		return Lin{}, false
	}
	d := new(big.Int).Abs(l.Ts[0].K)
	if d.Cmp(bi(1)) <= 0 {
		return Lin{}, false
	}
	ts := make([]term, len(l.Ts))
	for i, t := range l.Ts {
		if new(big.Int).Rem(t.K, d).Sign() != 0 {
			return Lin{}, false
		}
		ts[i] = term{t.A, ediv(t.K, d)}
	}
	return Lin{C: neg(ediv(neg(l.C), d)), Ts: ts}, true
}

func minOpt(a, b *big.Int) *big.Int {
	switch {
	case a == nil:
		return b
	case b == nil:
		return a
	}
	return minI(a, b)
}

func upper(fs Facts, bx box, t Lin) *big.Int {
	bx = memoBox(bx)
	acc := upperI(bx, t)
	if len(fs) == 0 {
		return acc
	}
	// Only the combinations (the facts, the sums of two, and the tightened forms: `combos`)
	// that read an atom of t can lower the bound: for a combination h over atoms disjoint from
	// t, upperI(t - h) = upperI(t) + upperI(-h), and where the facts hold of some valuation in
	// the box upperI(-h) >= 0 (finding #1430). So the candidates are the facts f that share an
	// atom with t, summed with the facts g that share an atom with t or with a fact of the
	// first kind: the cost per call is |F1| * |G|, not the square of all the facts (424 facts
	// of one Math kernel took minutes). Where the facts are contradictory in the box (an
	// unreachable point) the bound is no tighter than the combinations above give; the
	// reachability tests (`infeasible`) take the whole of combos.
	nf := make([]Lin, len(fs))
	byAtom := map[atom][]int32{}
	for i, f := range fs {
		nf[i] = f.norm()
		for _, tm := range nf[i].Ts {
			byAtom[tm.A] = append(byAtom[tm.A], int32(i))
		}
	}
	reach := map[atom]bool{}
	for _, tm := range t.norm().Ts {
		reach[tm.A] = true
	}
	first := make([]bool, len(fs))
	var f1 []int32
	for a := range reach {
		for _, i := range byAtom[a] {
			if !first[i] {
				first[i] = true
				f1 = append(f1, i)
			}
		}
	}
	for _, i := range f1 {
		for _, tm := range nf[i].Ts {
			reach[tm.A] = true
		}
	}
	second := make([]bool, len(fs))
	for a := range reach {
		for _, i := range byAtom[a] {
			second[i] = true
		}
	}
	try := func(h Lin) {
		acc = minOpt(acc, upperI(bx, t.sub(h)))
		if th, ok := tighten(h); ok {
			acc = minOpt(acc, upperI(bx, t.sub(th)))
		}
	}
	for _, i := range f1 {
		try(fs[i])
		// both orders of a sum: `tighten` divides by the first coefficient, which is the first
		// term's, and `combos` sums every ordered pair
		for j := range nf {
			for _, h := range [2]Lin{fs[i].add(fs[j]), fs[j].add(fs[i])} {
				if second[j] {
					try(h)
				} else if th, ok := tighten(h); ok {
					// the rounding of a tightened sum can lower the bound even where g shares
					// no atom (the sum's coefficients all divide by the first)
					acc = minOpt(acc, upperI(bx, t.sub(th)))
				}
			}
		}
	}
	return acc
}

func lower(fs Facts, bx box, t Lin) *big.Int {
	u := upper(fs, bx, t.scale(bi(-1)))
	if u == nil {
		return nil
	}
	return neg(u)
}

func relItv(p *Program, fs Facts, bx box, e *Expr) Itv {
	l, ok := linOf(p, e)
	if !ok {
		return itvTop
	}
	return Itv{lower(fs, bx, l), upper(fs, bx, l)}
}

// diffFact: l - r <= k as the fact l - r - k <= 0, when both sides are linear.
func diffFact(p *Program, l, r *Expr, k int64) Facts {
	a, ok1 := linOf(p, l)
	b, ok2 := linOf(p, r)
	if !ok1 || !ok2 {
		return nil
	}
	return Facts{a.sub(b).add(linConst(bi(-k)))}
}

// condF: the facts of condition c evaluated to b. A Boolean call atom
// (callAtomB) is 1 when the call returns TRUE, 0 when it returns FALSE
// (Lean `condF`, `atomNum`; finding #819).
func condF(p *Program, c *Expr, b bool) Facts {
	if isPrim(c, "not", 1) {
		return condF(p, c.Args[0], !b)
	}
	if c.K == ECall {
		a, ok := callAtomB(p, c)
		if !ok {
			return nil
		}
		k := int64(0)
		if b {
			k = 1
		}
		d := linAtom(a).add(linConst(bi(-k)))
		return Facts{d, d.scale(bi(-1))}
	}
	if c.K != EPrim || len(c.Args) != 2 {
		return nil
	}
	l, r := c.Args[0], c.Args[1]
	switch c.Op.Op {
	case "le":
		if b {
			return diffFact(p, l, r, 0)
		}
		return diffFact(p, r, l, -1)
	case "lt":
		if b {
			return diffFact(p, l, r, -1)
		}
		return diffFact(p, r, l, 0)
	case "eq":
		// l == r taken true: equal values have equal numbers; decimals of two
		// scales are never compared (the comparison is stuck), so the units
		// agree (Lean `condF` `.prim .eq [l, r], true`).
		if b {
			return append(diffFact(p, l, r, 0), diffFact(p, r, l, 0)...)
		}
	case "and":
		if b {
			return append(condF(p, l, true), condF(p, r, true)...)
		}
	case "or":
		if !b {
			return append(condF(p, l, false), condF(p, r, false)...)
		}
	}
	return nil
}

func fieldAV(v *AVal, f string) *AVal {
	if (v.K == AColl || v.K == ADict) && f == countF {
		return anum(v.I)
	}
	if f == powF && (v.K == ANum || v.K == ALit || v.K == AOfTy && v.Ty != nil && (v.Ty.K == TRange || v.Ty.K == TIntegral)) {
		return powAV(v)
	}
	if f == powFm && (v.K == ANum || v.K == ALit || v.K == AOfTy && v.Ty != nil && (v.Ty.K == TRange || v.Ty.K == TIntegral)) {
		return powAVm(v)
	}
	if v.K == ARecord {
		for _, fl := range v.Fields {
			if fl.Name == f {
				return fl.V
			}
		}
	}
	return aTop
}

func pathAV(st AState, a atom) *AVal {
	v := st.get(a.X)
	if a.Path != "" {
		for _, f := range strings.Split(a.Path[1:], ".") {
			v = fieldAV(v, f)
		}
	}
	return v
}

// numAV: an interval with a bound, a value of a range type, or an enumeration
// value (its ordinal, Lean `numAV`, finding #995).
func numAV(v *AVal) bool {
	switch v.K {
	case ANum:
		return v.I.Lo != nil || v.I.Hi != nil
	case AOfTy:
		return v.Ty != nil && (v.Ty.K == TRange || v.Ty.K == TEnum || v.Ty.K == TIntegral)
	case ALit:
		return true
	}
	return false
}

// relItvOf is Lean's `AVal.itv` (a range type's value lies between its bounds).
func relItvOf(v *AVal) Itv {
	if v.K == AOfTy && v.Ty != nil && v.Ty.K == TRange {
		return rng(v.Ty.Lo, v.Ty.Hi)
	}
	return v.itv()
}

func boxOf(st AState) box {
	return func(a atom) Itv {
		i := relItvOf(pathAV(st, a))
		if a.isCallA() || a.isMulA() || i.isEmpty() {
			return itvTop
		}
		return i
	}
}

// numA: the atom is known to hold a number: its path, or for a product atom
// both factors' paths (Lean `numA`, finding #875).
func numA(st AState, a atom) bool {
	if a1, a2, ok := mulDec(a); ok {
		return numAV(pathAV(st, a1)) && numAV(pathAV(st, a2))
	}
	return numAV(pathAV(st, a))
}

func guarded(st AState, f Lin) bool {
	for _, t := range f.Ts {
		if !t.A.isCallA() && !numA(st, t.A) {
			return false
		}
	}
	return true
}

// condFacts: the guarded facts of c evaluated to b in st, and the ensure
// facts of their call atoms (Lean `condFactsC`, `callEns`).
func condFacts(p *Program, st AState, c *Expr, b bool) Facts {
	var out Facts
	for _, f := range condF(p, c, b) {
		if guarded(st, f) {
			out = append(out, f)
		}
	}
	res := append(append(append(out, callEns(p, out)...), callVals(p, nil, out)...), powRels(c, b)...)
	for _, f := range predCondF(p, c, b) {
		if guarded(st, f) {
			res = append(res, f)
		}
	}
	return res
}

// predCondF: the facts of a condition that is, or combines with and / or /
// not, calls of predicates (Lean `predCondF`, finding #1338): each call is read
// as its predicate's condition over the arguments (expandC1) and that
// condition gives its facts, nested fields (c.cfg.keep) included.
func predCondF(p *Program, c *Expr, b bool) Facts {
	switch {
	case isPrim(c, "and", 2) && b:
		return append(predCondF(p, c.Args[0], true), predCondF(p, c.Args[1], true)...)
	case isPrim(c, "or", 2) && !b:
		return append(predCondF(p, c.Args[0], false), predCondF(p, c.Args[1], false)...)
	case isPrim(c, "not", 1):
		return predCondF(p, c.Args[0], !b)
	case c.K == ECall:
		e := expandC1(p, c)
		if e.K == ECall {
			return nil
		}
		return condF(p, e, b)
	}
	return nil
}

// powHalfL: the exponents e of the powers 2 ** (e - 1) an evaluation of the
// integer expression evaluates, through +, -, * and negation (Lean `powHalfL`).
func powHalfL(e *Expr) []*Expr {
	if isPow2(e) {
		if x := e.Args[1]; isPrim(x, "sub", 2) && x.Args[1].K == EVal && x.Args[1].V.K == VInt && x.Args[1].V.N.Cmp(bi(1)) == 0 {
			return []*Expr{x.Args[0]}
		}
		return nil
	}
	if isPrim(e, "add", 2) || isPrim(e, "sub", 2) || isPrim(e, "mul", 2) {
		return append(powHalfL(e.Args[0]), powHalfL(e.Args[1])...)
	}
	if isPrim(e, "neg", 1) {
		return powHalfL(e.Args[0])
	}
	return nil
}

// powHalfC: the exponents of the powers 2 ** (e - 1) condition c evaluated to b
// evaluated (Lean `powHalfC`).
func powHalfC(c *Expr, b bool) []*Expr {
	switch {
	case isPrim(c, "le", 2) || isPrim(c, "lt", 2) || isPrim(c, "eq", 2):
		return append(powHalfL(c.Args[0]), powHalfL(c.Args[1])...)
	case isPrim(c, "and", 2) && b, isPrim(c, "or", 2) && !b:
		return append(powHalfC(c.Args[0], b), powHalfC(c.Args[1], b)...)
	case isPrim(c, "not", 1):
		return powHalfC(c.Args[0], !b)
	}
	return nil
}

// powRels: 2 ** e = 2 * 2 ** (e - 1) over the power atoms of each exponent
// atom e of c evaluated to b, as two facts (Lean `powRels`, finding #996).
func powRels(c *Expr, b bool) Facts {
	var out Facts
	for _, e := range powHalfC(c, b) {
		a, ok := atomOf(e)
		if !ok || isKey(a.X) {
			continue
		}
		d := linAtom(atom{a.X, a.Path + "." + powF}).sub(linAtom(atom{a.X, a.Path + "." + powFm}).scale(bi(2)))
		out = append(out, d, d.scale(bi(-1)))
	}
	return out
}

// guardedF: the guarded facts of c evaluated to b in st (Lean `RelDom.condFacts`).
func guardedF(p *Program, st AState, c *Expr, b bool) Facts {
	var out Facts
	for _, f := range condF(p, c, b) {
		if guarded(st, f) {
			out = append(out, f)
		}
	}
	return out
}

// callEns: the ensure facts of the call atoms of fs (Lean `callEns`).
func callEns(p *Program, fs Facts) Facts {
	var out Facts
	for _, f := range fs {
		for _, t := range f.Ts {
			out = append(out, atomEns(p, t.A)...)
		}
	}
	return out
}

// selfEns: the ensure and body facts of the call atoms of e's linear form
// (Lean `selfEns`, finding #856 (iii)).
func selfEns(p *Program, e *Expr) Facts {
	l, ok := linOf(p, e)
	if !ok {
		return nil
	}
	var out Facts
	for _, t := range l.Ts {
		out = append(out, atomEns(p, t.A)...)
	}
	return out
}

// callFs: the facts a call's value is met with (Lean `callFs`): those in
// scope, or, when the call atom has facts of its own, the sums of two of
// them all (combos), so a chain through the atom's facts is one fact.
func callFs(p *Program, fs Facts, e *Expr) Facts {
	se := selfEns(p, e)
	if len(se) == 0 {
		return fs
	}
	return combos(append(append(Facts{}, fs...), se...))
}

// resKey is the name result reads as inside atomEns (Lean `resKey`): a key,
// so no variable is it and no argument renames to it.
const resKey = "#r"

// atomEns: for the atom of a call of a function with a numeric result, the
// facts of its ensure renamed as at a binding of the call (Lean `atomEns`,
// `ensRen`, finding #814 item 3 and (c)(2)): result to the atom, and each
// parameter the body neither assigns nor lends whose argument is a variable
// to that variable. Where the atom occurs in a condition that evaluated, the
// call returned after its ensure held, with each such parameter holding its
// argument (R-11-PARAM).
func atomEns(p *Program, a atom) Facts {
	if !a.isCallA() {
		return nil
	}
	fn := p.fn(a.X)
	if fn == nil || !numRen(fn.Result) {
		return nil
	}
	args := a.steps()[1:]
	names := make([]string, len(args))
	for i, y := range args {
		if !isKey(y) {
			names[i] = y
		}
	}
	asg := assignedIn(fn.Body)
	σ := map[string]renEntry{"result": {resKey, fn.Result}}
	for k, r := range argRen(fn, names) {
		if k != "result" && !contains(asg, k) {
			σ[k] = r
		}
	}
	res := atom{X: resKey}
	var out Facts
	for _, l := range renFacts(σ, append(ensFacts(p, fn), bodyFacts(p, fn)...)) {
		ts := make([]term, len(l.Ts))
		for i, t := range l.Ts {
			if t.A == res {
				t.A = a
			}
			ts[i] = t
		}
		out = append(out, Lin{C: l.C, Ts: ts})
	}
	return out
}

func reqFacts(p *Program, st AState, cs []*Expr) Facts {
	var out Facts
	for _, c := range cs {
		out = append(out, condFacts(p, st, c, true)...)
	}
	return out
}

// kill drops every fact that mentions x.
func (fs Facts) kill(x string) Facts {
	var out Facts
	for _, f := range fs {
		m := false
		for _, t := range f.Ts {
			if t.A.mentionsA(x) {
				m = true
				break
			}
		}
		if !m {
			out = append(out, f)
		}
	}
	return out
}

// keepA checks that every read from x is through a retained field of U.
// A call atom may read multiple projected arguments from the same record.
func keepA(x string, U []string, a atom) bool {
	if a.isCallA() {
		if a.X == x {
			return false
		}
		for _, y := range a.steps()[1:] {
			if argBase(y) == x {
				path, ok := projectedArg(y)
				if !ok || !contains(U, path[1]) {
					return false
				}
			}
		}
		return true
	}
	if a.X != x {
		return false
	}
	st := a.steps()
	return len(st) > 0 && contains(U, st[0]) && st[0] != callF && !contains(st, mulF)
}

// partKeep: the facts that mention x and read it only through the kept fields U (Lean `partKeep`):
// `x = T(from x, ...)` copies those fields unchanged.
func partKeep(x string, U []string, fs Facts) Facts {
	var out Facts
	for _, f := range fs {
		if !f.mentions(x) {
			continue
		}
		ok := true
		for _, t := range f.Ts {
			if t.A.mentionsA(x) && !keepA(x, U, t.A) {
				ok = false
				break
			}
		}
		if ok {
			out = append(out, f)
		}
	}
	return out
}

// copiedFields: the fields `x = T(f = x.f, ...)` copies from x itself, for a record type that
// binds identically (Lean `copiedFields`, finding #1343): the names whose expression (the first
// of that name) is the field of x.
func copiedFields(x string, t *Ty, e *Expr) []string {
	if t == nil || t.K != TRecord || e.K != ERecord || !confId(t) {
		return nil
	}
	var out []string
	for _, f := range e.Fields {
		first := e.Fields[0].E
		for _, g := range e.Fields {
			if g.Name == f.Name {
				first = g.E
				break
			}
		}
		if f.Name != callF && f.Name != mulF && f.Name != powF && f.Name != powFm && first.K == EField && first.X == f.Name && first.E != nil && first.E.K == EVar && first.E.X == x {
			out = append(out, f.Name)
		}
	}
	return out
}

// mentions: some term of l mentions x (Lean `Lin.mentions`).
func (l Lin) mentions(x string) bool {
	for _, t := range l.Ts {
		if t.A.mentionsA(x) {
			return true
		}
	}
	return false
}

// eqFacts: the facts x = e once x is bound to the value of e (x - e <= 0 and
// e - x <= 0), when e is linear, does not mention x and its abstract value v
// is a number.
func eqFacts(p *Program, x string, e *Expr, v *AVal) Facts {
	q := quotFacts(p, x, e)
	l, ok := linOf(p, e)
	if !ok || l.mentions(x) || !numAV(v) {
		return q
	}
	d := linAtom(atom{X: x}).sub(l)
	return append(q, d, d.scale(bi(-1)))
}

// quotFacts: x = quotient(y, c) of a linear y not mentioning x by a
// positive literal c: c·x <= y <= c·x + c - 1 (Euclidean division; Lean
// `quotFacts`, finding #909).
func quotFacts(p *Program, x string, e *Expr) Facts {
	if e.K != EPrim || e.Op.Op != "quot" || len(e.Args) != 2 {
		return nil
	}
	cv := e.Args[1]
	if cv.K != EVal || cv.V.K != VInt || cv.V.N.Sign() <= 0 {
		return nil
	}
	l, ok := linOf(p, e.Args[0])
	if !ok || l.mentions(x) {
		return nil
	}
	c := cv.V.N
	cx := linAtom(atom{X: x}).scale(c)
	return Facts{cx.sub(l), l.sub(cx).add(linConst(sub(bi(1), c)))}
}

// atomIn: the atom is read from variables of st alone: a path of one, or a
// call atom whose arguments all are (Lean `atomIn`).
func atomIn(st AState, a atom) bool {
	if a.isCallA() {
		for _, y := range a.steps()[1:] {
			if _, ok := st.lookup(argBase(y)); !ok {
				return false
			}
		}
		return true
	}
	if _, a2, ok := mulDec(a); ok {
		if _, ok := st.lookup(a2.X); !ok {
			return false
		}
	}
	_, ok := st.lookup(a.X)
	return ok
}

// keepIn: the facts whose atoms are all read from variables of st.
func (fs Facts) keepIn(st AState) Facts {
	var out Facts
	for _, f := range fs {
		all := true
		for _, t := range f.Ts {
			if !atomIn(st, t.A) {
				all = false
				break
			}
		}
		if all {
			out = append(out, f)
		}
	}
	return out
}

// atomReadsNames checks the roots of an atom, including projected call arguments.
func atomReadsNames(a atom, in map[string]bool) bool {
	if a.isCallA() {
		for _, arg := range a.steps()[1:] {
			if !in[argBase(arg)] {
				return false
			}
		}
		return true
	}
	if !in[a.X] {
		return false
	}
	_, right, product := mulDec(a)
	return !product || in[right.X]
}

// keepNames: the facts whose atoms are all read from the variables names
// (Lean `keepIn names`).
func (fs Facts) keepNames(names []string) Facts {
	in := make(map[string]bool, len(names))
	for _, n := range names {
		in[n] = true
	}
	var out Facts
	for _, f := range fs {
		all := true
		for _, t := range f.Ts {
			if !atomReadsNames(t.A, in) {
				all = false
				break
			}
		}
		if all {
			out = append(out, f)
		}
	}
	return out
}

// relMeet: an integer value with a bound met with its relational interval,
// when there are facts.
func relMeet(p *Program, fs Facts, st AState, e *Expr, v *AVal) *AVal {
	if len(fs) == 0 || v.K != ANum || (v.I.Lo == nil && v.I.Hi == nil) {
		return v
	}
	return anum(v.I.meet(relItv(p, fs, boxOf(st), e)))
}

// infeasible: the facts cannot all hold of any valuation in the box: some
// fact or sum of two is positive throughout it (Lean `RelDom.infeasible`).
func infeasible(fs Facts, bx box) bool {
	if len(fs) == 0 {
		return false
	}
	bx = memoBox(bx)
	set := combosSetOf(fs)
	vk := verdictKey{facts: set.key, bounds: boxKey(bx, set.atoms)}
	if v, ok := verdictGet(vk); ok {
		return v
	}
	res := false
	for _, g := range set.cs {
		if u := negUpper(bx, g); u != nil && u.Sign() < 0 {
			res = true
			break
		}
	}
	verdictPut(vk, res)
	return res
}

// cancels: f cancels a term of g, an atom with coefficients of opposite
// signs (Lean `RelDom.cancels`).
func cancels(g, f Lin) bool {
	for _, p := range g.Ts {
		for _, q := range f.Ts {
			if p.A == q.A && p.K.Sign()*q.K.Sign() < 0 {
				return true
			}
		}
	}
	return false
}

// elimPair: d and f combined to eliminate the first atom of d that f has
// with the opposite sign (Fourier-Motzkin): |q|·d + |p|·f, normalised (Lean
// `RelDom.elimPair`).
func elimPair(d, f Lin) (Lin, bool) {
	for _, p := range d.Ts {
		for _, q := range f.Ts {
			if q.A == p.A && p.K.Sign()*q.K.Sign() < 0 {
				g := d.scale(new(big.Int).Abs(q.K)).add(f.scale(new(big.Int).Abs(p.K))).norm()
				if tg, ok := tighten(g); ok {
					return tg, true
				}
				return g, true
			}
		}
	}
	return Lin{}, false
}

// elimStep1: each fact of ds combined with each fact of fs (Lean `elimStep1`).
func elimStep1(ds, fs Facts) Facts {
	var out Facts
	for _, d := range ds {
		for _, f := range fs {
			if g, ok := elimPair(d, f); ok {
				out = append(out, g)
			}
		}
	}
	return out
}

// elimSteps: the defining facts of a binding combined with the kept facts,
// twice, at most 64 (Lean `RelDom.elimSteps`, finding #996).
func elimSteps(ds, fs Facts) Facts {
	s1 := elimStep1(ds, fs)
	out := append(append(Facts{}, s1...), elimStep1(s1, fs)...)
	if len(out) > 64 {
		out = out[:64]
	}
	return out
}

// goalSteps: gs and each of its facts with an atom eliminated by a fact of
// fs (Lean `RelDom.goalSteps`).
func goalSteps(fs, gs Facts) Facts {
	out := append(Facts{}, gs...)
	for _, g := range gs {
		for _, f := range fs {
			if h, ok := elimPair(g, f); ok {
				out = append(out, h)
			}
		}
	}
	return out
}

// infeasibleWith: fs and gs cannot all hold in the box: infeasible, or a
// fact of goalSteps(fs, gs) plus one of combos(fs) is positive throughout
// it (Lean `RelDom.infeasibleWith`, finding #996): gs is a negated goal.
func infeasibleWith(fs, gs Facts, bx box) bool {
	if len(gs) == 0 {
		return infeasible(fs, bx)
	}
	bx = memoBox(bx)
	// infeasible(fs ++ gs) is the check over combos(fs ++ gs), which is combos(fs) and the
	// combinations that involve a fact of gs: those first, since a goal is mostly proven by
	// one of them, and combos(fs) (quadratic in fs) only when they fail; the verdict is the
	// same disjunction (finding #1354)
	set := combosSetOf(fs)
	atoms := append([]atom{}, set.atoms...)
	seen := map[atom]bool{}
	for _, a := range atoms {
		seen[a] = true
	}
	for _, g := range gs {
		for _, t := range g.Ts {
			if !seen[t.A] {
				seen[t.A] = true
				atoms = append(atoms, t.A)
			}
		}
	}
	vk := verdictKey{facts: set.key, goal: factsKey(gs), bounds: boxKey(bx, atoms)}
	if v, ok := verdictGet(vk); ok {
		return v
	}
	res := infeasibleWithSlow(fs, gs, bx, set)
	verdictPut(vk, res)
	return res
}

func infeasibleWithSlow(fs, gs Facts, bx box, set *comboSet) bool {
	if infeasibleRest(fs, gs, bx) || infeasible(fs, bx) {
		return true
	}
	cs := set.cs
	var mark []bool
	for _, g := range goalSteps(fs, gs) {
		gn := g.norm()
		// every combo has a non-negative (or no) bound here, since infeasible(fs) failed, so a
		// combo that cancels no term of gn adds its bound to gn's: the sum is negative only when
		// gn's own bound is, and otherwise only cancelling combos need the check
		ug := negUpper(bx, gn)
		if ug == nil || ug.Sign() >= 0 {
			if mark == nil {
				mark = make([]bool, len(cs))
			}
			var hit []int32
			for _, t := range gn.Ts {
				lst := set.neg[t.A]
				if t.K.Sign() < 0 {
					lst = set.pos[t.A]
				}
				for _, i := range lst {
					if !mark[i] {
						mark[i] = true
						hit = append(hit, i)
					}
				}
			}
			found := false
			for _, i := range hit {
				mark[i] = false
				if !found {
					if u := negUpperSum(bx, gn, cs[i]); u != nil && u.Sign() < 0 {
						found = true
					}
				}
			}
			if found {
				return true
			}
			continue
		}
		for _, f := range cs {
			if u := negUpperSum(bx, gn, f); u != nil && u.Sign() < 0 {
				return true
			}
		}
	}
	return false
}

// infeasibleRest: the facts of combos(fs ++ gs) that combos(fs) lacks (those with a fact of gs:
// gs itself, the sums with a fact of fs or of gs, and the tightened forms of those) include one
// that is positive throughout the box.
func infeasibleRest(fs, gs Facts, bx box) bool {
	neg := func(g Lin) bool {
		u := upperI(bx, g.scale(bi(-1)))
		return u != nil && u.Sign() < 0
	}
	var rest []Lin
	rest = append(rest, gs...)
	for _, f := range fs {
		for _, g := range gs {
			rest = append(rest, f.add(g))
		}
	}
	all := append(append(Facts{}, fs...), gs...)
	for _, g := range gs {
		for _, f := range all {
			rest = append(rest, g.add(f))
		}
	}
	n := len(rest)
	for _, f := range rest[:n] {
		if t, ok := tighten(f); ok {
			rest = append(rest, t)
		}
	}
	for _, g := range rest {
		if neg(g) {
			return true
		}
	}
	return false
}

// provenF: c is proven where the facts fs are in scope (Lean `provenF`,
// finding #774): proven, or assuming c false contradicts fs and the facts of
// c taken false in the box of st.
func provenF1(p *Program, fs Facts, st AState, c *Expr) bool {
	if proven(st, c) {
		return true
	}
	return provenFWithFacts(p, fs, st, c)
}

func provenFWithFacts(p *Program, fs Facts, st AState, c *Expr) bool {
	return infeasibleWith(fs, condFacts(p, st, c, false), boxOf(st)) || eqSplit(p, fs, st, c)
}

// Delay projections until the local abstract values leave an obligation.
func provenFProjected(p *Program, mk func(*Expr) Facts, st AState, c *Expr) bool {
	return proven(st, c) || provenFWithFacts(p, mk(c), st, c)
}

// provenF: provenF1, or a conjunction whose operands are each proven, or a
// disjunction one of whose operands is (Lean `provenF`, finding #995).
func provenF(p *Program, fs Facts, st AState, c *Expr) bool {
	// a conjunction is read operand by operand before as a whole (Lean `provenF`, finding
	// #1354): the whole gives no fact of its own when taken false, only the contradiction of
	// the facts in the box, which each operand's check repeats where it needs it
	if isPrim(c, "and", 2) {
		return provenF(p, fs, st, c.Args[0]) && provenF(p, fs, st, c.Args[1]) || provenF1(p, fs, st, c)
	}
	if provenF1(p, fs, st, c) {
		return true
	}
	if isPrim(c, "or", 2) {
		return provenF(p, fs, st, c.Args[0]) || provenF(p, fs, st, c.Args[1])
	}
	return false
}

// provenFP: Lean `provenFP` (finding #1341), provenF where a call of a predicate is also read
// as its condition (expandC1) and the condition's and/or operands are each proven by the facts.
func provenFP(p *Program, fs Facts, st AState, c *Expr) bool {
	if isPrim(c, "and", 2) {
		return provenFP(p, fs, st, c.Args[0]) && provenFP(p, fs, st, c.Args[1]) || provenF1(p, fs, st, c)
	}
	if provenF1(p, fs, st, c) {
		return true
	}
	switch {
	case isPrim(c, "or", 2):
		return provenFP(p, fs, st, c.Args[0]) || provenFP(p, fs, st, c.Args[1])
	case c.K == ECall:
		return provenF(p, fs, st, expandC1(p, c))
	}
	return false
}

// coneOf: Lean `coneOf` (finding #1357), the facts of fs connected to the atoms of the facts goal
// through shared atoms (a fact with no atom included): the part of fs a derivation of goal's
// contradiction can use. Dropping facts keeps what is proven sound.
func coneOf(goal, fs Facts) Facts {
	in := map[atom]bool{}
	for _, g := range goal {
		for _, t := range g.Ts {
			in[t.A] = true
		}
	}
	taken := make([]bool, len(fs))
	for changed := true; changed; {
		changed = false
		for i, f := range fs {
			if taken[i] {
				continue
			}
			hit := len(f.Ts) == 0
			for _, t := range f.Ts {
				if in[t.A] {
					hit = true
					break
				}
			}
			if hit {
				taken[i] = true
				changed = true
				for _, t := range f.Ts {
					in[t.A] = true
				}
			}
		}
	}
	var out Facts
	for i, f := range fs {
		if taken[i] {
			out = append(out, f)
		}
	}
	return out
}

// provenFm: Lean `provenFm`, provenF where the facts each test uses depend on the expression
// tested (mk), so an `ensure` over many atoms is tested with the facts of each operand's cone.
func provenFm(p *Program, mk func(*Expr) Facts, st AState, c *Expr) bool {
	if isPrim(c, "and", 2) {
		return provenFm(p, mk, st, c.Args[0]) && provenFm(p, mk, st, c.Args[1]) || provenFProjected(p, mk, st, c)
	}
	if provenFProjected(p, mk, st, c) {
		return true
	}
	if isPrim(c, "or", 2) {
		return provenFm(p, mk, st, c.Args[0]) || provenFm(p, mk, st, c.Args[1])
	}
	return false
}

// provenFPm: Lean `provenFPm`, provenFP with the facts of each test chosen by mk.
func provenFPm(p *Program, mk func(*Expr) Facts, st AState, c *Expr) bool {
	if isPrim(c, "and", 2) {
		return provenFPm(p, mk, st, c.Args[0]) && provenFPm(p, mk, st, c.Args[1]) || provenFProjected(p, mk, st, c)
	}
	if provenFProjected(p, mk, st, c) {
		return true
	}
	switch {
	case isPrim(c, "or", 2):
		return provenFPm(p, mk, st, c.Args[0]) || provenFPm(p, mk, st, c.Args[1])
	case c.K == ECall:
		return provenFm(p, mk, st, expandC1(p, c))
	}
	return false
}

// eqSplit: l == r proven by splitting its negation (Lean `eqSplit`): l < r
// and r < l each contradict the facts.
func eqSplit(p *Program, fs Facts, st AState, c *Expr) bool {
	if !isPrim(c, "eq", 2) {
		return false
	}
	l, r := c.Args[0], c.Args[1]
	side := func(a, b *Expr) bool {
		f := append(Facts{}, fs...)
		for _, d := range diffFact(p, a, b, -1) {
			if guarded(st, d) {
				f = append(f, d)
			}
		}
		return infeasible(f, boxOf(st))
	}
	return side(l, r) && side(r, l)
}

// refineF: refine for an if branch, with the branch's facts (fs and the
// condition's); no state when those facts are infeasible in the refined
// state's box (Lean `refineF`).
func refineF(p *Program, fs Facts, st AState, c *Expr, b bool) (AState, Facts, bool) {
	s, ok := refine(st, expandC(p, c), b)
	if !ok {
		return nil, nil, false
	}
	f := append(append(Facts{}, fs...), condFacts(p, st, c, b)...)
	if infeasible(f, boxOf(s)) {
		return nil, nil, false
	}
	return s, f, true
}

// appendGrow: `xs = append(xs, v)` of a list variable xs adds one element to
// it (Lean `appendGrow`, finding #756): the growth of count(xs).
func appendGrow(t *Ty, x string, e *Expr) (*big.Int, bool) {
	if t == nil || t.K != TList || !isPrim(e, "append", 2) || e.Args[0].K != EVar || e.Args[0].X != x {
		return nil, false
	}
	return bi(1), true
}

// grow: the facts after count(x) grew by d and nothing else of x changed: a
// fact over count(x) alone among x's paths, with k*count(x) rewritten to
// k*(count(x) - d); every other fact mentioning x is dropped (Lean `growFacts`).
func (fs Facts) grow(x string, d *big.Int) Facts {
	var out Facts
	for _, f := range fs {
		c := new(big.Int).Set(f.C)
		ok := true
		for _, tm := range f.Ts {
			if !tm.A.mentionsA(x) {
				continue
			}
			if tm.A.X != x || tm.A.Path != "."+countF {
				ok = false
				break
			}
			c.Sub(c, new(big.Int).Mul(tm.K, d))
		}
		if ok {
			out = append(out, Lin{C: c, Ts: f.Ts})
		}
	}
	return out
}

// onlyCount: the facts that read x only through its length count(x) (Lean
// `fs.filter (onlyCount x)`).
func (fs Facts) onlyCount(x string) Facts {
	var out Facts
	for _, f := range fs {
		ok := true
		for _, tm := range f.Ts {
			if tm.A.mentionsA(x) && (tm.A.X != x || tm.A.Path != "."+countF) {
				ok = false
				break
			}
		}
		if ok {
			out = append(out, f)
		}
	}
	return out
}

// lenEqFacts: count(x) = count(y) after binding x of a List or String type
// to the variable y (Lean `RelDom.lenEqFacts`, finding #996): the binding
// keeps the length.
func lenEqFacts(x string, t *Ty, e *Expr) Facts {
	if !lenRen(t) || e.K != EVar || e.X == x {
		return nil
	}
	d := linAtom(atom{x, "." + countF}).sub(linAtom(atom{e.X, "." + countF}))
	return Facts{d, d.scale(bi(-1))}
}

// shiftOf: `x = x + c` or `x = x - c` with an integer literal c adds the step
// c (or -c) to x (Lean `shiftOf`, finding #777).
func shiftOf(x string, e *Expr) (*big.Int, bool) {
	if e.K != EPrim || len(e.Args) != 2 || e.Args[0].K != EVar || e.Args[0].X != x ||
		e.Args[1].K != EVal || e.Args[1].V.K != VInt {
		return nil, false
	}
	switch {
	case isPrim(e, "add", 2):
		return new(big.Int).Set(e.Args[1].V.N), true
	case isPrim(e, "sub", 2):
		return new(big.Int).Neg(e.Args[1].V.N), true
	}
	return nil, false
}

// shift: the facts after x grew by c: the old x is the new x - c, so a fact
// over the bare x alone among x's paths has k*x rewritten to k*(x - c); every
// other fact mentioning x is dropped (Lean `shiftFacts`).
func (fs Facts) shift(x string, c *big.Int) Facts {
	var out Facts
	for _, f := range fs {
		k := new(big.Int).Set(f.C)
		ok := true
		for _, tm := range f.Ts {
			if !tm.A.mentionsA(x) {
				continue
			}
			if tm.A.X != x || tm.A.Path != "" {
				ok = false
				break
			}
			k.Sub(k, new(big.Int).Mul(tm.K, c))
		}
		if ok {
			out = append(out, Lin{C: k, Ts: f.Ts})
		}
	}
	return out
}

// A callee's require from the caller's facts (finding #779, Lean `argRen`,
// `RelDom.renAtom`/`renLin`/`renFacts`, `reqAt`): a parameter whose argument
// is a caller variable y holds y's value bound to the parameter's type, so a
// fact over the parameter (numeric type) or its count (list, string) is a
// fact over y; facts over any other callee atom are dropped.
type renEntry struct {
	Y  string
	Ty *Ty
}

func numRen(t *Ty) bool {
	return t != nil && (t.K == TRange || t.K == TIntegral || t.K == TDecimal || t.K == TPosition)
}

func lenRen(t *Ty) bool { return t != nil && t.K == TList }

// argRen: parameter name to the caller variable passed for it (first wins,
// as Lean's lookup); names[i] is "" when argument i is not a variable.
func argRen(f *Fn, names []string) map[string]renEntry {
	m := map[string]renEntry{}
	for i, p := range f.Params {
		if i >= len(names) || names[i] == "" {
			continue
		}
		if _, ok := m[p.Name]; !ok {
			m[p.Name] = renEntry{names[i], p.Ty}
		}
	}
	return m
}

// renAtom: the caller's atom for a callee atom (Lean `RelDom.renAtom`). A
// call atom keeps a key that is no variable (isKey) and renames each variable
// argument through σ when the entry's type binds a
// value unchanged (confId): the caller's variable then holds the value the
// callee's parameter holds, so the call returns the same number (findings
// #814, #819).
func renAtom(σ map[string]renEntry, a atom) (atom, bool) {
	if a.isCallA() {
		path := "." + callF
		for _, y := range a.steps()[1:] {
			base := argBase(y)
			if isKey(base) {
				path += "." + y
				continue
			}
			r, ok := σ[base]
			if !ok || !confId(r.Ty) || isKey(r.Y) {
				return atom{}, false
			}
			if base != y && (strings.ContainsAny(r.Y, ".:") || r.Y == "") {
				return atom{}, false
			}
			path += "." + renamedArg(y, r.Y)
		}
		return atom{X: a.X, Path: path}, true
	}
	if a1, a2, ok := mulDec(a); ok {
		// a product atom renames factor by factor (Lean `renAtom`, findings
		// #875, #991): each caller atom holds its callee factor's number
		b1, ok1 := renAtom(σ, a1)
		b2, ok2 := renAtom(σ, a2)
		if !ok1 || !ok2 || !mulOK(b1, b2) {
			return atom{}, false
		}
		return mulA(b1, b2), true
	}
	r, ok := σ[a.X]
	if !ok {
		return atom{}, false
	}
	if (a.Path == "" || a.Path == "."+powF && !isKey(r.Y)) && numRen(r.Ty) {
		return atom{r.Y, a.Path}, true
	}
	// a length at a field path where the parameter's type holds a list or
	// string (Lean renAtom, Ty.atPath; ExprT7.conf_path: binding keeps it)
	if st := a.steps(); len(st) > 0 && st[len(st)-1] == countF && !contains(st, powF) && !contains(st, powFm) && lenRen(atPath(r.Ty, st[:len(st)-1])) {
		return atom{r.Y, a.Path}, true
	}
	// a numeric field path of a parameter whose type binds identically: the
	// caller's variable holds the same value (Lean renAtom, finding #856)
	if st := a.steps(); confId(r.Ty) && !contains(st, countF) && !contains(st, powF) && !contains(st, powFm) && numRen(atPath(r.Ty, st)) {
		return atom{r.Y, a.Path}, true
	}
	return atom{}, false
}

// atPath: the type at a field path of t, nil when t has none there (Lean
// Ty.atPath; a record's first field of the name, as lookup).
func atPath(t *Ty, fs []string) *Ty {
	for _, f := range fs {
		if t == nil || t.K != TRecord {
			return nil
		}
		var nt *Ty
		for _, ft := range t.Fields {
			if ft.Name == f {
				nt = ft.Ty
				break
			}
		}
		if nt == nil {
			return nil
		}
		t = nt
	}
	return t
}

func renFacts(σ map[string]renEntry, fs Facts) Facts {
	var out Facts
next:
	for _, f := range fs {
		ts := make([]term, len(f.Ts))
		for i, t := range f.Ts {
			b, ok := renAtom(σ, t.A)
			if !ok {
				continue next
			}
			ts[i] = term{b, t.K}
		}
		out = append(out, Lin{C: f.C, Ts: ts})
	}
	return out
}

// proveRequiresAt is obligation 4 at a call (Lean `proveRequiresAt`): each
// require is proven in the callee's frame, or taken false it contradicts the
// caller's facts in scope with its facts renamed, in the caller's box.
func proveRequiresAt(p *Program, fs Facts, st AState, σ map[string]renEntry, f *Fn, frame AState) *Unproven {
	for _, r := range f.Require {
		if !reqAt(p, fs, st, σ, frame, r) {
			return unproven("AssertError: require %s of %s at this call", ShowExpr(r), f.Name)
		}
	}
	return nil
}

// reqAt1: proven in the callee's frame, or c false contradicts the caller's
// facts with c's false facts renamed, in the caller's box (Lean `reqAt1`).
func reqAt1(p *Program, fs Facts, st AState, σ map[string]renEntry, frame AState, c *Expr) bool {
	if proven(frame, expandC(p, c)) {
		return true
	}
	chk := func(g Facts) bool {
		gs := renFacts(σ, g)
		bx := boxOf(st)
		return infeasibleWith(append(append(Facts{}, fs...), mulScale(fs, gs, bx)...), gs, bx)
	}
	if chk(condFacts(p, frame, c, false)) {
		return true
	}
	// reqEq (finding #1360): a callee require l == r, split as eqSplit splits an obligation.
	if !isPrim(c, "eq", 2) {
		return false
	}
	side := func(a, b *Expr) bool {
		var g Facts
		for _, d := range diffFact(p, a, b, -1) {
			if guarded(frame, d) {
				g = append(g, d)
			}
		}
		return chk(g)
	}
	return side(c.Args[0], c.Args[1]) && side(c.Args[1], c.Args[0])
}

// mulScale: for each product atom u·v of the negated goal gs, every fact of
// fs over plain atoms that mentions u multiplied by v, and every one that
// mentions v multiplied by u, where the multiplier is at least 0 in the box
// (Lean `mulScale`, finding #991): f <= 0 and w >= 0 give w·f <= 0, its
// atoms the products of w (a product atom's value is its factors').
func mulScale(fs, gs Facts, bx box) Facts {
	var out Facts
	var seen []atom
	for _, g := range gs {
		for _, t := range g.Ts {
			u, v, ok := mulDec(t.A)
			if !ok || containsAtom(seen, t.A) {
				continue
			}
			seen = append(seen, t.A)
			for _, f := range fs {
				if h, ok := scaleBy(f, u, v, false, bx); ok {
					out = append(out, h)
				}
				if h, ok := scaleBy(f, v, u, true, bx); ok {
					out = append(out, h)
				}
			}
		}
	}
	return out
}

// nonNeg: the atom is at least 0 throughout the box (Lean `nonNeg`).
func nonNeg(w atom, bx box) bool {
	lo := bx(w).Lo
	return lo != nil && lo.Sign() >= 0
}

func containsAtom(as []atom, a atom) bool {
	for _, b := range as {
		if a == b {
			return true
		}
	}
	return false
}

// scaleBy: f multiplied by the atom w, when f mentions a, every atom of f
// forms a product with w, and w is at least 0 in the box: each term k·b is
// k·(b·w) (w·b when left), the constant c is c·w (Lean `scaleBy`).
func scaleBy(f Lin, a, w atom, left bool, bx box) (Lin, bool) {
	if !nonNeg(w, bx) {
		return Lin{}, false
	}
	has := false
	ts := make([]term, 0, len(f.Ts)+1)
	for _, t := range f.Ts {
		if t.A == a {
			has = true
		}
		x, y := t.A, w
		if left {
			x, y = w, t.A
		}
		if !mulOK(x, y) {
			return Lin{}, false
		}
		ts = append(ts, term{mulA(x, y), t.K})
	}
	if !has {
		return Lin{}, false
	}
	return Lin{C: bi(0), Ts: append(ts, term{w, f.C})}, true
}

// reqAt: reqAt1, or a conjunction whose operands each hold (Lean `reqAt`).
func reqAt(p *Program, fs Facts, st AState, σ map[string]renEntry, frame AState, c *Expr) bool {
	if reqAt1(p, fs, st, σ, frame, c) {
		return true
	}
	if c.K == EPrim && c.Op.Op == "and" && len(c.Args) == 2 {
		return reqAt(p, fs, st, σ, frame, c.Args[0]) && reqAt(p, fs, st, σ, frame, c.Args[1])
	}
	return false
}

// linFrag: c is in the call-free linear fragment over the parameters ps
// (Lean `predOk`).
func linFrag(ps map[string]bool, c *Expr) bool {
	switch c.K {
	case EVal:
		return c.V.K == VInt || c.V.K == VBool || c.V.K == VLit
	case EVar:
		return ps[c.X]
	case EField:
		return linFrag(ps, c.E)
	case EPrim:
		switch len(c.Args) {
		case 1:
			return (c.Op.Op == "neg" || c.Op.Op == "not") && linFrag(ps, c.Args[0])
		case 2:
			switch c.Op.Op {
			case "add", "sub", "mul", "lt", "le", "eq", "ne", "and", "or":
				return linFrag(ps, c.Args[0]) && linFrag(ps, c.Args[1])
			}
		}
	}
	return false
}

// bodyFacts: the facts of a function whose body is `return c`, c linear and
// call-free over the parameters (Lean `bodyFacts`, finding #856 option (b)):
// result - c <= 0 and c - result <= 0, read at a call atom like its ensure.
func bodyFacts(p *Program, fn *Fn) Facts {
	if len(fn.Body) != 1 || fn.Body[0].K != SRet || fn.Body[0].E == nil {
		return nil
	}
	ps := map[string]bool{}
	for _, q := range fn.Params {
		ps[q.Name] = true
	}
	c := fn.Body[0].E
	if !linFrag(ps, c) {
		return nil
	}
	l, ok := linOf(p, c)
	if !ok || l.mentions("result") {
		return nil
	}
	d := linAtom(atom{X: "result"}).sub(l)
	return Facts{d, d.scale(bi(-1))}
}

// ensFacts: the facts of a function's ensure, each taken true (Lean `ensFacts`).
func ensFacts(p *Program, fn *Fn) Facts {
	var fs Facts
	for _, c := range fn.Ensure {
		fs = append(fs, condF(p, c, true)...)
		if fn.Result != nil && fn.Result.K == TRecord && strings.HasPrefix(fn.Result.Name, "Ret'") {
			fs = append(fs, predCondF(p, c, true)...)
		}
	}
	return fs
}

// callFacts: the facts a call's ensure gives at x = e (Lean `callFacts`,
// findings #804, #756). For a numeric result, rename each ensure fact from
// result to x, and from unchanged parameters to surviving argument variables.
// The call returned, so each ensure held in its frame at the return.
func callFacts(p *Program, x string, e *Expr) Facts {
	if e.K != ECall {
		return nil
	}
	fn := p.fn(e.X)
	if fn == nil || !numRen(fn.Result) {
		return nil
	}
	return ensCallFacts(p, fn, x, e)
}

// lenCallFacts: at x = f(...) of a callee returning a list or string, or a
// non-numeric result that binds identically (a group, finding #1353), x of
// a type that binds identically: the callee's ensure facts renamed as
// callFacts renames them (Lean `lenCallFacts`, finding #996). A predicate
// call over result (the invariant of a group, R-04-INV-7) is one such fact.
func lenCallFacts(p *Program, x string, tx *Ty, e *Expr) Facts {
	if e.K != ECall {
		return nil
	}
	fn := p.fn(e.X)
	if fn == nil || !(lenRen(fn.Result) || (confId(fn.Result) && !numRen(fn.Result))) || !confId(tx) {
		return nil
	}
	return ensCallFacts(p, fn, x, e)
}

func ensCallFacts(p *Program, fn *Fn, x string, e *Expr) Facts {
	names := make([]string, len(e.Args))
	for i, a := range e.Args {
		if a.K == EVar && a.X != x {
			names[i] = a.X
		}
	}
	asg := assignedIn(fn.Body)
	σ := map[string]renEntry{"result": {x, fn.Result}}
	for k, r := range argRen(fn, names) {
		if k != "result" && !contains(asg, k) {
			σ[k] = r
		}
	}
	return renFacts(σ, ensFacts(p, fn))
}
