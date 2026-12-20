package prove

import (
	"math/big"
	"strconv"
	"strings"
	"sync"
)

// Cost of the infeasibility checks (finding #1354, round 4): `combos` (the facts, the sums of
// two, and the tightened forms) is quadratic in the facts and was rebuilt, normalised and
// scanned on every `infeasible`, `infeasibleWith` and `upper` call, though a return point's
// ensure checks call them dozens of times on the same facts. The verdicts are those of the
// Lean `RelDom.infeasible`/`infeasibleWith`/`upper` (unchanged there): only the work is shared.
//
//   - combosN: the normalised `combos` of a fact list, memoised on the list's content (a few
//     recent lists), so a repeated list costs a key, not n² big-integer sums;
//   - negUpper: the upper bound of the negation of a normalised form, without the copies that
//     `upperI(bx, g.scale(-1))` makes;
//   - negUpperSum: the same for the negated sum of two normalised forms, without building it
//     (the sum's terms are merged on the fly, a term whose coefficients cancel dropped, as
//     `norm` does);
//   - memoBox: a box that asks the state once per atom.

type comboEntry struct {
	key string
	set *comboSet
}

// comboSet: the normalised combos of a fact list with the atoms they mention and, per atom, the
// combos where it has a positive / negative coefficient (the combos that can cancel a term).
type comboSet struct {
	key      string
	cs       []Lin
	atoms    []atom
	pos, neg map[atom][]int32
}

const comboRecent = 24

var (
	comboMu    sync.Mutex
	comboCache []comboEntry
)

// factsKey: the content of a fact list, each string length-prefixed.
func factsKey(fs Facts) string {
	var sb strings.Builder
	var scratch, scratchLength [32]byte
	w := func(s string) {
		sb.WriteString(strconv.Itoa(len(s)))
		sb.WriteByte(':')
		sb.WriteString(s)
	}
	writeInt := func(n *big.Int) {
		data := appendKeyInt(scratch[:0], n)
		sb.Write(strconv.AppendInt(scratchLength[:0], int64(len(data)), 10))
		sb.WriteByte(':')
		sb.Write(data)
	}
	for _, f := range fs {
		writeInt(f.C)
		for _, t := range f.Ts {
			w(t.A.X)
			w(t.A.Path)
			writeInt(t.K)
		}
		sb.WriteByte(';')
	}
	return sb.String()
}

// combosN: `combos(fs)`, each normalised. The result is shared: callers must not modify it.
func combosN(fs Facts) []Lin {
	if len(fs) == 0 {
		return nil
	}
	return combosSetOf(fs).cs
}

func combosSetOf(fs Facts) *comboSet {
	key := factsKey(fs)
	comboMu.Lock()
	for i, e := range comboCache {
		if e.key == key {
			// most recent last
			copy(comboCache[i:], comboCache[i+1:])
			comboCache[len(comboCache)-1] = e
			comboMu.Unlock()
			return e.set
		}
	}
	comboMu.Unlock()
	cs := normalizedCombos(fs)
	comboMu.Lock()
	if len(comboCache) >= comboRecent {
		copy(comboCache, comboCache[1:])
		comboCache = comboCache[:len(comboCache)-1]
	}
	set := &comboSet{key: key, cs: cs, pos: map[atom][]int32{}, neg: map[atom][]int32{}}
	for i, l := range cs {
		for _, t := range l.Ts {
			_, inP := set.pos[t.A]
			_, inN := set.neg[t.A]
			if !inP && !inN {
				set.atoms = append(set.atoms, t.A)
			}
			if t.K.Sign() < 0 {
				set.neg[t.A] = append(set.neg[t.A], int32(i))
			} else {
				set.pos[t.A] = append(set.pos[t.A], int32(i))
			}
		}
	}
	comboCache = append(comboCache, comboEntry{key, set})
	comboMu.Unlock()
	return set
}

// normalizedCombos has the order of combos(fs) followed by norm on each
// result. Tightening already uses the normalized terms, so share that fold.
func normalizedCombos(fs Facts) []Lin {
	cs := make([]Lin, 0, len(fs)+len(fs)*len(fs))
	for _, f := range fs {
		cs = append(cs, f.norm())
	}
	for _, f := range fs {
		for _, g := range fs {
			cs = append(cs, f.addNormalized(g))
		}
	}
	for _, c := range cs {
		if t, ok := tightenNormalized(c); ok {
			cs = append(cs, t.norm())
		}
	}
	return cs
}

type verdictKey struct {
	facts, goal, bounds string
}

var (
	verdictMu    sync.Mutex
	verdictCache = map[verdictKey]bool{}
)

func verdictGet(k verdictKey) (bool, bool) {
	verdictMu.Lock()
	v, ok := verdictCache[k]
	verdictMu.Unlock()
	return v, ok
}

func verdictPut(k verdictKey, v bool) {
	verdictMu.Lock()
	if len(verdictCache) > 200000 {
		verdictCache = map[verdictKey]bool{}
	}
	verdictCache[k] = v
	verdictMu.Unlock()
}

func appendKeyInt(buf []byte, n *big.Int) []byte {
	if n.IsInt64() {
		return strconv.AppendInt(buf, n.Int64(), 10)
	}
	return n.Append(buf, 10)
}

// boxKey: the box's intervals at the given atoms, as a string.
func boxKey(bx box, atoms []atom) string {
	var sb strings.Builder
	var scratch [32]byte
	for _, a := range atoms {
		i := bx(a)
		if i.Lo == nil {
			sb.WriteByte('-')
		} else {
			sb.Write(appendKeyInt(scratch[:0], i.Lo))
		}
		sb.WriteByte(',')
		if i.Hi == nil {
			sb.WriteByte('-')
		} else {
			sb.Write(appendKeyInt(scratch[:0], i.Hi))
		}
		sb.WriteByte(';')
	}
	return sb.String()
}

// memoBox: bx, asked once per atom.
func memoBox(bx box) box {
	m := map[atom]Itv{}
	return func(a atom) Itv {
		if i, ok := m[a]; ok {
			return i
		}
		i := bx(a)
		m[a] = i
		return i
	}
}

// negUpper: `upperI(bx, l.scale(-1))` for a normalised l.
func negUpper(bx box, l Lin) *big.Int {
	s := new(big.Int).Neg(l.C)
	var tmp big.Int
	for _, t := range l.Ts {
		i := bx(t.A)
		b := i.Lo
		if t.K.Sign() <= 0 {
			b = i.Hi
		}
		if b == nil {
			return nil
		}
		tmp.Mul(t.K, b)
		s.Sub(s, &tmp)
	}
	return s
}

// negUpperSum: `upperI(bx, g.add(f).scale(-1))` for normalised g and f.
func negUpperSum(bx box, g, f Lin) *big.Int {
	s := new(big.Int).Add(g.C, f.C)
	s.Neg(s)
	var tmp, k big.Int
	term := func(a atom, k *big.Int) bool {
		if k.Sign() == 0 {
			return true
		}
		i := bx(a)
		b := i.Lo
		if k.Sign() <= 0 {
			b = i.Hi
		}
		if b == nil {
			return false
		}
		tmp.Mul(k, b)
		s.Sub(s, &tmp)
		return true
	}
	for _, t := range g.Ts {
		k.Set(t.K)
		for _, u := range f.Ts {
			if u.A == t.A {
				k.Add(&k, u.K)
				break
			}
		}
		if !term(t.A, &k) {
			return nil
		}
	}
	for _, u := range f.Ts {
		in := false
		for _, t := range g.Ts {
			if t.A == u.A {
				in = true
				break
			}
		}
		if !in && !term(u.A, u.K) {
			return nil
		}
	}
	return s
}
