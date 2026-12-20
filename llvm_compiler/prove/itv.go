package prove

import (
	"math/big"
)

// Itv is an interval over the integers with infinite ends (Proof.lean
// `Itv`): a nil Lo is -∞, a nil Hi is +∞. Values are never mutated.
type Itv struct {
	Lo, Hi *big.Int
}

func bi(n int64) *big.Int { return big.NewInt(n) }

func add(a, b *big.Int) *big.Int { return new(big.Int).Add(a, b) }
func sub(a, b *big.Int) *big.Int { return new(big.Int).Sub(a, b) }
func mul(a, b *big.Int) *big.Int { return new(big.Int).Mul(a, b) }
func neg(a *big.Int) *big.Int    { return new(big.Int).Neg(a) }

// ediv is Lean's `Int.ediv`, Euclidean division (big.Int.Div is Euclidean).
func ediv(a, b *big.Int) *big.Int { return new(big.Int).Div(a, b) }

func minI(a, b *big.Int) *big.Int {
	if a.Cmp(b) <= 0 {
		return a
	}
	return b
}

func maxI(a, b *big.Int) *big.Int {
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}

var (
	itvTop = Itv{}
	// maxLength is MAX_LENGTH (R-07-COLL-6): 2 ** 32 on every target.
	maxLength = new(big.Int).Lsh(bi(1), 32)
	itvLen    = Itv{bi(0), maxLength}
)

func pt(n *big.Int) Itv       { return Itv{n, n} }
func rng(lo, hi *big.Int) Itv { return Itv{lo, hi} }
func ptI(n int64) Itv         { return pt(bi(n)) }
func rngI(lo, hi int64) Itv   { return Itv{bi(lo), bi(hi)} }

func (i Itv) isEmpty() bool {
	return i.Lo != nil && i.Hi != nil && i.Hi.Cmp(i.Lo) < 0
}

func (i Itv) eq(j Itv) bool {
	eqEnd := func(a, b *big.Int) bool {
		if a == nil || b == nil {
			return a == nil && b == nil
		}
		return a.Cmp(b) == 0
	}
	return eqEnd(i.Lo, j.Lo) && eqEnd(i.Hi, j.Hi)
}

func (a Itv) join(b Itv) Itv {
	var r Itv
	if a.Lo != nil && b.Lo != nil {
		r.Lo = minI(a.Lo, b.Lo)
	}
	if a.Hi != nil && b.Hi != nil {
		r.Hi = maxI(a.Hi, b.Hi)
	}
	return r
}

func (a Itv) meet(b Itv) Itv {
	r := Itv{a.Lo, a.Hi}
	switch {
	case a.Lo != nil && b.Lo != nil:
		r.Lo = maxI(a.Lo, b.Lo)
	case a.Lo == nil:
		r.Lo = b.Lo
	}
	switch {
	case a.Hi != nil && b.Hi != nil:
		r.Hi = minI(a.Hi, b.Hi)
	case a.Hi == nil:
		r.Hi = b.Hi
	}
	return r
}

func (a Itv) add(b Itv) Itv {
	var r Itv
	if a.Lo != nil && b.Lo != nil {
		r.Lo = add(a.Lo, b.Lo)
	}
	if a.Hi != nil && b.Hi != nil {
		r.Hi = add(a.Hi, b.Hi)
	}
	return r
}

func (a Itv) neg() Itv {
	var r Itv
	if a.Hi != nil {
		r.Lo = neg(a.Hi)
	}
	if a.Lo != nil {
		r.Hi = neg(a.Lo)
	}
	return r
}

func (a Itv) sub(b Itv) Itv { return a.add(b.neg()) }

func (a Itv) mul(b Itv) Itv {
	if a.Lo == nil || a.Hi == nil || b.Lo == nil || b.Hi == nil {
		return itvTop
	}
	ps := []*big.Int{mul(a.Lo, b.Lo), mul(a.Lo, b.Hi), mul(a.Hi, b.Lo), mul(a.Hi, b.Hi)}
	lo, hi := ps[0], ps[0]
	for _, p := range ps[1:] {
		lo, hi = minI(lo, p), maxI(hi, p)
	}
	return Itv{lo, hi}
}

// subset is `a ⊆ b`.
func (a Itv) subset(b Itv) bool {
	if a.isEmpty() {
		return true
	}
	loOK := b.Lo == nil || (a.Lo != nil && b.Lo.Cmp(a.Lo) <= 0)
	hiOK := b.Hi == nil || (a.Hi != nil && a.Hi.Cmp(b.Hi) <= 0)
	return loOK && hiOK
}

func (a Itv) has(n *big.Int) bool { return !a.meet(pt(n)).isEmpty() }

// mag is the largest magnitude, if finite.
func (a Itv) mag() *big.Int {
	if a.Lo == nil || a.Hi == nil {
		return nil
	}
	return maxI(new(big.Int).Abs(a.Lo), new(big.Int).Abs(a.Hi))
}

func corners(w, x, y, z *big.Int) []*big.Int {
	return []*big.Int{ediv(w, y), ediv(w, z), ediv(x, y), ediv(x, z)}
}

func cornerMin(w, x, y, z *big.Int) *big.Int {
	cs := corners(w, x, y, z)
	m := cs[0]
	for _, c := range cs[1:] {
		m = minI(m, c)
	}
	return m
}

func cornerMax(w, x, y, z *big.Int) *big.Int {
	cs := corners(w, x, y, z)
	m := cs[0]
	for _, c := range cs[1:] {
		m = maxI(m, c)
	}
	return m
}

// roundDivItv is Proof.lean `Itv.roundDiv`.
func roundDivItv(w, x, y, z *big.Int) Itv {
	if y.Sign() > 0 {
		return Itv{cornerMin(w, x, y, z), neg(cornerMin(neg(x), neg(w), y, z))}
	}
	return Itv{neg(cornerMax(neg(x), neg(w), y, z)), cornerMax(w, x, y, z)}
}

func (i Itv) String() string {
	l, h := "-∞", "+∞"
	if i.Lo != nil {
		l = i.Lo.String()
	}
	if i.Hi != nil {
		h = i.Hi.String()
	}
	return l + ".." + h
}

// scale is the sum of j values of an interval: j*lo .. j*hi.
func (i Itv) scale(j *big.Int) Itv {
	var r Itv
	if i.Lo != nil {
		r.Lo = mul(j, i.Lo)
	}
	if i.Hi != nil {
		r.Hi = mul(j, i.Hi)
	}
	return r
}

// scaleRange is the sum of u values of an interval over m <= u <= n.
func (i Itv) scaleRange(m, n *big.Int) Itv {
	var r Itv
	if i.Lo != nil {
		if i.Lo.Sign() >= 0 {
			r.Lo = mul(m, i.Lo)
		} else {
			r.Lo = mul(n, i.Lo)
		}
	}
	if i.Hi != nil {
		if i.Hi.Sign() >= 0 {
			r.Hi = mul(n, i.Hi)
		} else {
			r.Hi = mul(m, i.Hi)
		}
	}
	return r
}

// ipowItv: the powers a^k of an integer a in b and an exponent k in m..M
// (0 <= m; Proof.lean `Itv.ipow`, finding #996): lo^m..hi^M for a base at
// least 1, 0..max(1, hi^M) for a non-negative one, within +-max(1, B^M), B the
// base's magnitude, otherwise. Unbounded for an exponent with no upper bound
// or above 4096.
func ipowItv(b Itv, m, M *big.Int) Itv {
	if b.Lo == nil || b.Hi == nil || M == nil || M.Cmp(bi(4096)) > 0 {
		return itvTop
	}
	ex := func(x, k *big.Int) *big.Int { return new(big.Int).Exp(x, k, nil) }
	switch {
	case b.Lo.Cmp(bi(1)) >= 0:
		return rng(ex(b.Lo, m), ex(b.Hi, M))
	case b.Lo.Sign() >= 0:
		return rng(bi(0), maxI(bi(1), ex(b.Hi, M)))
	}
	mag := maxI(new(big.Int).Abs(b.Lo), new(big.Int).Abs(b.Hi))
	c := maxI(bi(1), ex(mag, M))
	return rng(neg(c), c)
}
