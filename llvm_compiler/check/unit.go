package check

import (
	"math"
	"math/big"
	"sort"
	"strings"
)

// The unit algebra (§2.14; si_units_plan item 3). A unit's meaning is a
// pair (R-02-UNIT-3): a magnitude, which is a product of rational powers
// of primes and of π, and a rational exponent for each base unit. Two
// units are the same unit when their meanings are equal and commensurable
// when their exponents are; the ratio of two commensurable units is the
// quotient of their magnitudes. A unit also carries the spelling it was
// written with, from which its symbol text is formed (R-17-FORMAT-6).
//
// docs/spec/design/si_units_model.py is the reference model: its `Mag`
// and `Unit` classes are this file in Python, and TestUnitCatalogue ports
// its catalogue checks.
//
// Nothing here has a run-time existence (R-02-UNIT-11): the algebra is
// the checker's, and the representation of numeric types is untouched.

// ---------------------------------------------------------------------
// Magnitudes
// ---------------------------------------------------------------------

// magFactor is one factor base**exp of a magnitude; a nil base is π.
type magFactor struct {
	base *big.Int
	exp  *big.Rat
}

// Mag is an exact positive real: a product of rational powers of integers
// and of π. The zero value is one.
//
// Normal form. The integer bases are pairwise coprime, greater than one
// and none a perfect power; they are sorted, and π, when present, comes
// last. A number is split into primes by trial division up to 1000, which
// covers every factor of the catalogue; what remains is kept as cofactors
// and refined against the other bases by gcd (a coprime base), so a
// literal of any size is represented without factoring it. In this form
//
//   - a magnitude is one exactly when it has no factor (coprime bases
//     with non-zero exponents never cancel, and π is transcendental);
//   - it is rational exactly when π is absent and every exponent is an
//     integer (a base that is no perfect power has an integer power only
//     at integer exponents).
//
// Two magnitudes written with different bases (6 against 2·3) are equal
// when their quotient is one, which Equal decides: equality goes through
// the quotient, never through the factor lists.
type Mag struct {
	fs []magFactor
}

// MagOne is the magnitude one.
func MagOne() Mag { return Mag{} }

// MagPi is π.
func MagPi() Mag { return Mag{fs: []magFactor{{exp: big.NewRat(1, 1)}}} }

// MagOfRat is the positive rational q as a magnitude; q must be > 0.
func MagOfRat(q *big.Rat) Mag {
	if q.Sign() <= 0 {
		panic("check: MagOfRat of a number that is not positive")
	}
	var fs []magFactor
	add := func(n *big.Int, sign int64) {
		n = new(big.Int).Set(n)
		for _, p := range smallPrimes {
			if n.Cmp(bigOne) == 0 {
				break
			}
			bp := big.NewInt(p)
			e := int64(0)
			for {
				qq, r := new(big.Int).QuoRem(n, bp, new(big.Int))
				if r.Sign() != 0 {
					break
				}
				n = qq
				e++
			}
			if e != 0 {
				fs = append(fs, magFactor{base: bp, exp: big.NewRat(sign*e, 1)})
			}
		}
		if n.Cmp(bigOne) > 0 {
			fs = append(fs, magFactor{base: n, exp: big.NewRat(sign, 1)})
		}
	}
	add(q.Num(), 1)
	add(q.Denom(), -1)
	return normMag(fs)
}

var bigOne = big.NewInt(1)

// smallPrimes are the primes below 1000, MagOfRat's trial divisors.
var smallPrimes = func() []int64 {
	var ps []int64
	for n := int64(2); n < 1000; n++ {
		prime := true
		for _, p := range ps {
			if p*p > n {
				break
			}
			if n%p == 0 {
				prime = false
				break
			}
		}
		if prime {
			ps = append(ps, n)
		}
	}
	return ps
}()

// normMag brings a factor list to normal form (see Mag).
func normMag(in []magFactor) Mag {
	pi := new(big.Rat)
	var xs []magFactor
	for _, f := range in {
		if f.exp.Sign() == 0 {
			continue
		}
		if f.base == nil {
			pi.Add(pi, f.exp)
			continue
		}
		if f.base.Cmp(bigOne) <= 0 {
			continue
		}
		xs = append(xs, magFactor{base: new(big.Int).Set(f.base), exp: new(big.Rat).Set(f.exp)})
	}
	// Refine to a coprime base: b_i^e_i · b_j^e_j with g = gcd(b_i, b_j) > 1
	// is g^(e_i+e_j) · (b_i/g)^e_i · (b_j/g)^e_j. The product of the bases
	// falls strictly at each step, so the loop ends.
	for {
		xs = combineMag(xs)
		split := false
	outer:
		for i := 0; i < len(xs); i++ {
			for j := i + 1; j < len(xs); j++ {
				g := new(big.Int).GCD(nil, nil, xs[i].base, xs[j].base)
				if g.Cmp(bigOne) == 0 {
					continue
				}
				a, b := xs[i], xs[j]
				rest := make([]magFactor, 0, len(xs)+1)
				for k := range xs {
					if k != i && k != j {
						rest = append(rest, xs[k])
					}
				}
				rest = append(rest,
					magFactor{base: g, exp: new(big.Rat).Add(a.exp, b.exp)},
					magFactor{base: new(big.Int).Quo(a.base, g), exp: a.exp},
					magFactor{base: new(big.Int).Quo(b.base, g), exp: b.exp})
				xs = rest
				split = true
				break outer
			}
		}
		if !split {
			break
		}
	}
	// No base a perfect power: c^k with exponent e is c with exponent k·e.
	for i := range xs {
		c, k := perfectPower(xs[i].base)
		if k > 1 {
			xs[i] = magFactor{base: c, exp: new(big.Rat).Mul(xs[i].exp, big.NewRat(k, 1))}
		}
	}
	xs = combineMag(xs)
	sort.Slice(xs, func(i, j int) bool { return xs[i].base.Cmp(xs[j].base) < 0 })
	if pi.Sign() != 0 {
		xs = append(xs, magFactor{exp: pi})
	}
	return Mag{fs: xs}
}

// combineMag merges equal bases and drops base one and zero exponents.
func combineMag(xs []magFactor) []magFactor {
	var out []magFactor
	for _, f := range xs {
		if f.base.Cmp(bigOne) <= 0 || f.exp.Sign() == 0 {
			continue
		}
		merged := false
		for k := range out {
			if out[k].base.Cmp(f.base) == 0 {
				out[k].exp = new(big.Rat).Add(out[k].exp, f.exp)
				merged = true
				break
			}
		}
		if !merged {
			out = append(out, f)
		}
	}
	kept := out[:0]
	for _, f := range out {
		if f.exp.Sign() != 0 {
			kept = append(kept, f)
		}
	}
	return kept
}

// perfectPower returns c and the largest k with n = c**k (k = 1 when n is
// no perfect power).
func perfectPower(n *big.Int) (*big.Int, int64) {
	c, total := new(big.Int).Set(n), int64(1)
	for k := int64(2); k <= int64(c.BitLen()); k++ {
		r := intRoot(c, k)
		if new(big.Int).Exp(r, big.NewInt(k), nil).Cmp(c) == 0 {
			c, total = r, total*k
			k = 1 // look again from the square
		}
	}
	return c, total
}

// intRoot is the integer floor of the k-th root of n > 0.
func intRoot(n *big.Int, k int64) *big.Int {
	lo, hi := big.NewInt(1), new(big.Int).Lsh(bigOne, uint(n.BitLen()/int(k)+1))
	bk := big.NewInt(k)
	for lo.Cmp(hi) < 0 {
		mid := new(big.Int).Add(lo, hi)
		mid.Add(mid, bigOne).Rsh(mid, 1)
		if new(big.Int).Exp(mid, bk, nil).Cmp(n) <= 0 {
			lo = mid
		} else {
			hi = mid.Sub(mid, bigOne)
		}
	}
	return lo
}

// Mul is m·o.
func (m Mag) Mul(o Mag) Mag {
	fs := make([]magFactor, 0, len(m.fs)+len(o.fs))
	fs = append(fs, m.fs...)
	fs = append(fs, o.fs...)
	return normMag(fs)
}

// Div is m/o.
func (m Mag) Div(o Mag) Mag { return m.Mul(o.Pow(big.NewRat(-1, 1))) }

// Pow is m to the rational power e.
func (m Mag) Pow(e *big.Rat) Mag {
	fs := make([]magFactor, len(m.fs))
	for i, f := range m.fs {
		fs[i] = magFactor{base: f.base, exp: new(big.Rat).Mul(f.exp, e)}
	}
	return normMag(fs)
}

// IsOne reports whether m is one.
func (m Mag) IsOne() bool { return len(m.fs) == 0 }

// Equal reports whether m and o are the same number.
func (m Mag) Equal(o Mag) bool { return m.Div(o).IsOne() }

// Rational reports whether m is a rational number: no π, and no root that
// does not come out (R-02-UNIT-10 calls any other ratio irrational).
func (m Mag) Rational() bool {
	for _, f := range m.fs {
		if f.base == nil || !f.exp.IsInt() {
			return false
		}
	}
	return true
}

// HasPi reports whether π is a factor of m.
func (m Mag) HasPi() bool {
	for _, f := range m.fs {
		if f.base == nil {
			return true
		}
	}
	return false
}

// Rat is m as a rational number; ok is false when m is irrational.
func (m Mag) Rat() (*big.Rat, bool) {
	if !m.Rational() {
		return nil, false
	}
	num, den := big.NewInt(1), big.NewInt(1)
	for _, f := range m.fs {
		e := f.exp.Num()
		p := new(big.Int).Exp(f.base, new(big.Int).Abs(e), nil)
		if e.Sign() > 0 {
			num.Mul(num, p)
		} else {
			den.Mul(den, p)
		}
	}
	return new(big.Rat).SetFrac(num, den), true
}

// Float64 is m to double precision, for diagnostics only: an exact use
// reads Rat.
func (m Mag) Float64() float64 {
	lg := 0.0
	for _, f := range m.fs {
		e, _ := f.exp.Float64()
		if f.base == nil {
			lg += e * math.Log(math.Pi)
			continue
		}
		mant := new(big.Float).SetInt(f.base)
		exp2 := mant.MantExp(mant)
		mf, _ := mant.Float64()
		lg += e * (math.Log(mf) + float64(exp2)*math.Ln2)
	}
	return math.Exp(lg)
}

// split separates m into a rational part and the rest, whose exponents
// lie strictly between zero and one (and π's power, whole).
func (m Mag) split() (*big.Rat, Mag) {
	ratFs, irrFs := []magFactor{}, []magFactor{}
	for _, f := range m.fs {
		if f.base == nil {
			irrFs = append(irrFs, f)
			continue
		}
		whole := new(big.Int).Div(f.exp.Num(), f.exp.Denom()) // floor: Denom > 0
		frac := new(big.Rat).Sub(f.exp, new(big.Rat).SetInt(whole))
		if whole.Sign() != 0 {
			ratFs = append(ratFs, magFactor{base: f.base, exp: new(big.Rat).SetInt(whole)})
		}
		if frac.Sign() != 0 {
			irrFs = append(irrFs, magFactor{base: f.base, exp: frac})
		}
	}
	r, _ := Mag{fs: ratFs}.Rat()
	return r, Mag{fs: irrFs}
}

// String renders m for diagnostics and tests: "1397/8400000",
// "4.4482216152605", or a product such as "π·2^(1/2)/180".
func (m Mag) String() string {
	if r, ok := m.Rat(); ok {
		return ExactNumberText(r)
	}
	q, irr := m.split()
	var parts []string
	for _, f := range irr.fs {
		name := "π"
		if f.base != nil {
			name = f.base.String()
		}
		if f.exp.Cmp(big.NewRat(1, 1)) == 0 {
			parts = append(parts, name)
		} else {
			parts = append(parts, name+"^("+f.exp.RatString()+")")
		}
	}
	s := strings.Join(parts, "·")
	if q.Cmp(big.NewRat(1, 1)) != 0 {
		if q.IsInt() {
			s = q.RatString() + "·" + s
		} else {
			if q.Num().Cmp(bigOne) != 0 {
				s = q.Num().String() + "·" + s
			}
			s += "/" + q.Denom().String()
		}
	}
	return s
}

// ExactNumberText writes an exact rational as the model's _number does:
// a decimal when the denominator has only the factors 2 and 5 (exponent
// form past 15 places), otherwise p/q.
func ExactNumberText(q *big.Rat) string {
	d := new(big.Int).Set(q.Denom())
	two, five := big.NewInt(2), big.NewInt(5)
	for new(big.Int).Rem(d, two).Sign() == 0 {
		d.Quo(d, two)
	}
	for new(big.Int).Rem(d, five).Sign() == 0 {
		d.Quo(d, five)
	}
	if d.Cmp(bigOne) != 0 {
		return q.RatString()
	}
	digits := 0
	t := new(big.Rat).Abs(q)
	ten := big.NewRat(10, 1)
	for !t.IsInt() {
		t.Mul(t, ten)
		digits++
	}
	whole := t.Num().String()
	sign := ""
	if q.Sign() < 0 {
		sign = "-"
	}
	if digits > 15 || (digits == 0 && len(whole) > 21) {
		tail := strings.TrimRight(whole[1:], "0")
		s := sign + whole[:1]
		if tail != "" {
			s += "." + tail
		}
		return s + "e" + itoaInt(len(whole)-1-digits)
	}
	if digits > 0 {
		for len(whole) < digits+1 {
			whole = "0" + whole
		}
		whole = whole[:len(whole)-digits] + "." + whole[len(whole)-digits:]
	}
	return sign + whole
}

func itoaInt(n int) string { return big.NewInt(int64(n)).String() }

// ---------------------------------------------------------------------
// Units
// ---------------------------------------------------------------------

// UnitTerm is one name of a unit's spelling: a declared unit, written
// with the exponent Exp.
type UnitTerm struct {
	// Key is the declared unit's identity (UnitKey); Name its declared
	// name and Symbol its symbol (the name where `as` is omitted).
	Key, Name, Symbol string
	Exp               *big.Rat
}

// Unit is a unit's meaning and spelling. Mag and Dims are the meaning
// (R-02-UNIT-3): Dims maps each base unit's identity to its exponent, no
// exponent zero. Terms are the spelling: the declared units it was
// written with, each once with its exponents added, in order of first
// appearance (R-17-FORMAT-6). A declared unit is spelled by itself; a
// unit expression by the names it writes. A nil *Unit is the unit one.
type Unit struct {
	Mag   Mag
	Dims  map[string]*big.Rat
	Terms []UnitTerm
}

// UnitKey is the identity of the unit or scale name declared in pkg: the
// package's dotted name and the declared name, so two packages' Metre are
// two units and one package's Metre is one unit wherever it is imported,
// from source or from its interface.
func UnitKey(pkg, name string) string {
	if pkg == "" {
		return name
	}
	return pkg + "." + name
}

// UnitOne is the unit one, written `1`.
func UnitOne() *Unit { return &Unit{} }

// baseUnit is the base unit key, named name with the given symbol
// (R-02-UNIT-1): magnitude one, exponent one for itself.
func baseUnit(key, name, symbol string) *Unit {
	return &Unit{
		Dims:  map[string]*big.Rat{key: big.NewRat(1, 1)},
		Terms: []UnitTerm{{Key: key, Name: name, Symbol: symbol, Exp: big.NewRat(1, 1)}},
	}
}

// declaredUnit is the defined unit key: the meaning of its definition,
// spelled by its own name (R-02-UNIT-2).
func declaredUnit(key, name, symbol string, def *Unit) *Unit {
	return &Unit{
		Mag:   def.orOne().Mag,
		Dims:  def.orOne().Dims,
		Terms: []UnitTerm{{Key: key, Name: name, Symbol: symbol, Exp: big.NewRat(1, 1)}},
	}
}

func (u *Unit) orOne() *Unit {
	if u == nil {
		return &Unit{}
	}
	return u
}

// Mul is the product of two units.
func (u *Unit) Mul(o *Unit) *Unit {
	u, o = u.orOne(), o.orOne()
	out := &Unit{Mag: u.Mag.Mul(o.Mag), Dims: map[string]*big.Rat{}}
	addDims(out.Dims, u.Dims, big.NewRat(1, 1))
	addDims(out.Dims, o.Dims, big.NewRat(1, 1))
	out.Terms = addTerms(u.Terms, o.Terms, big.NewRat(1, 1))
	return out
}

// Div is the quotient of two units.
func (u *Unit) Div(o *Unit) *Unit { return u.Mul(o.orOne().Pow(big.NewRat(-1, 1))) }

// Pow is u to the rational power e: a root that does not come out stays a
// rational exponent, so the root of every unit exists (R-02-UNIT-3).
func (u *Unit) Pow(e *big.Rat) *Unit {
	u = u.orOne()
	out := &Unit{Mag: u.Mag.Pow(e), Dims: map[string]*big.Rat{}}
	addDims(out.Dims, u.Dims, e)
	out.Terms = addTerms(nil, u.Terms, e)
	return out
}

// Scaled is u multiplied by the magnitude m (a definition's number).
func (u *Unit) Scaled(m Mag) *Unit {
	u = u.orOne()
	return &Unit{Mag: u.Mag.Mul(m), Dims: u.Dims, Terms: u.Terms}
}

func addDims(into, from map[string]*big.Rat, e *big.Rat) {
	for k, v := range from {
		s := new(big.Rat).Mul(v, e)
		if old, ok := into[k]; ok {
			s.Add(s, old)
		}
		if s.Sign() == 0 {
			delete(into, k)
		} else {
			into[k] = s
		}
	}
}

func addTerms(base, more []UnitTerm, e *big.Rat) []UnitTerm {
	out := make([]UnitTerm, 0, len(base)+len(more))
	for _, t := range base {
		t.Exp = new(big.Rat).Set(t.Exp)
		out = append(out, t)
	}
	for _, t := range more {
		x := new(big.Rat).Mul(t.Exp, e)
		found := false
		for i := range out {
			if out[i].Key == t.Key {
				out[i].Exp = new(big.Rat).Add(out[i].Exp, x)
				found = true
				break
			}
		}
		if !found {
			t.Exp = x
			out = append(out, t)
		}
	}
	kept := out[:0]
	for _, t := range out {
		if t.Exp.Sign() != 0 {
			kept = append(kept, t)
		}
	}
	return kept
}

// Commensurable reports whether u and o have the same base-unit
// exponents: one is then an exact multiple of the other (R-02-UNIT-3).
func (u *Unit) Commensurable(o *Unit) bool {
	a, b := u.orOne().Dims, o.orOne().Dims
	if len(a) != len(b) {
		return false
	}
	for k, v := range a {
		w, ok := b[k]
		if !ok || v.Cmp(w) != 0 {
			return false
		}
	}
	return true
}

// Same reports whether u and o are the same unit: equal meanings, however
// they are spelled (R-02-UNIT-3).
func (u *Unit) Same(o *Unit) bool {
	return u.Commensurable(o) && u.orOne().Mag.Equal(o.orOne().Mag)
}

// IsOne reports whether u is the unit one: magnitude one, no base unit.
func (u *Unit) IsOne() bool {
	u = u.orOne()
	return len(u.Dims) == 0 && u.Mag.IsOne()
}

// UnitRatio is the exact ratio of two commensurable units: one `from` is
// the returned magnitude of `to`. ok is false when they are not
// commensurable. The ratio is irrational when it contains π or a root
// that does not come out (Mag.Rational).
func UnitRatio(from, to *Unit) (Mag, bool) {
	if !from.Commensurable(to) {
		return Mag{}, false
	}
	return from.orOne().Mag.Div(to.orOne().Mag), true
}

// superscripts are the digits of an integer exponent in a symbol.
var superscripts = strings.NewReplacer(
	"0", "⁰", "1", "¹", "2", "²", "3", "³", "4", "⁴",
	"5", "⁵", "6", "⁶", "7", "⁷", "8", "⁸", "9", "⁹")

// Text is the symbol of u as R-17-FORMAT-6 forms it from the spelling:
// each name once with its exponents added; the names with a positive
// exponent joined by `·` in order of first appearance, or `1` where there
// is none; those with a negative exponent after a single `/`, in
// parentheses when there are several; an integer exponent other than one
// in superscript digits and a fractional one as `^(p/q)`. The unit one is
// "1" (a plain number prints no symbol: the formatter asks IsOne).
func (u *Unit) Text() string {
	u = u.orOne()
	power := func(t UnitTerm, e *big.Rat) string {
		s := t.Symbol
		if s == "" {
			s = t.Name
		}
		switch {
		case e.Cmp(big.NewRat(1, 1)) == 0:
			return s
		case e.IsInt():
			return s + superscripts.Replace(e.Num().String())
		default:
			return s + "^(" + e.RatString() + ")"
		}
	}
	var top, bot []string
	for _, t := range u.Terms {
		if t.Exp.Sign() > 0 {
			top = append(top, power(t, t.Exp))
		} else {
			bot = append(bot, power(t, new(big.Rat).Neg(t.Exp)))
		}
	}
	s := "1"
	if len(top) > 0 {
		s = strings.Join(top, "·")
	}
	switch {
	case len(bot) == 1:
		s += "/" + bot[0]
	case len(bot) > 1:
		s += "/(" + strings.Join(bot, "·") + ")"
	}
	return s
}

// Spell is u as a unit expression in source form (`Newton * Metre /
// Second ** 2`), for the fix a diagnostic shows; "1" for the unit one.
func (u *Unit) Spell() string {
	u = u.orOne()
	power := func(t UnitTerm, e *big.Rat) string {
		switch {
		case e.Cmp(big.NewRat(1, 1)) == 0:
			return t.Name
		case e.IsInt():
			return t.Name + " ** " + e.RatString()
		default:
			return t.Name + " ** (" + e.RatString() + ")"
		}
	}
	var top []string
	var bot []string
	for _, t := range u.Terms {
		if t.Exp.Sign() > 0 {
			top = append(top, power(t, t.Exp))
		} else {
			bot = append(bot, power(t, new(big.Rat).Neg(t.Exp)))
		}
	}
	s := "1"
	if len(top) > 0 {
		s = strings.Join(top, " * ")
	}
	for _, b := range bot {
		s += " / " + b
	}
	return s
}

// ---------------------------------------------------------------------
// Scales
// ---------------------------------------------------------------------

// OffsetTerm is Coef·Irr, Irr a magnitude whose rational part is one.
type OffsetTerm struct {
	Coef *big.Rat
	Irr  Mag
}

// Offset is an exact signed real: a sum of rational multiples of
// magnitudes, the terms whose magnitudes have a rational ratio combined.
// It is a scale's zero (an offset may be written in a unit with π or a
// root in its magnitude) and the offset of a mapping between scales.
type Offset []OffsetTerm

// offsetOf is sign·m as an offset.
func offsetOf(sign int, m Mag) Offset {
	if sign == 0 {
		return nil
	}
	q, irr := m.split()
	if sign < 0 {
		q.Neg(q)
	}
	return Offset{{Coef: q, Irr: irr}}
}

// Add is o + p.
func (o Offset) Add(p Offset) Offset {
	out := make(Offset, 0, len(o)+len(p))
	for _, t := range o {
		out = append(out, OffsetTerm{Coef: new(big.Rat).Set(t.Coef), Irr: t.Irr})
	}
	for _, t := range p {
		merged := false
		for i := range out {
			if r, ok := t.Irr.Div(out[i].Irr).Rat(); ok {
				out[i].Coef.Add(out[i].Coef, new(big.Rat).Mul(t.Coef, r))
				merged = true
				break
			}
		}
		if !merged {
			out = append(out, OffsetTerm{Coef: new(big.Rat).Set(t.Coef), Irr: t.Irr})
		}
	}
	kept := out[:0]
	for _, t := range out {
		if t.Coef.Sign() != 0 {
			kept = append(kept, t)
		}
	}
	return kept
}

// Neg is -o.
func (o Offset) Neg() Offset {
	out := make(Offset, len(o))
	for i, t := range o {
		out[i] = OffsetTerm{Coef: new(big.Rat).Neg(t.Coef), Irr: t.Irr}
	}
	return out
}

// Times is o·m.
func (o Offset) Times(m Mag) Offset {
	var out Offset
	for _, t := range o {
		q, irr := t.Irr.Mul(m).split()
		out = out.Add(Offset{{Coef: new(big.Rat).Mul(t.Coef, q), Irr: irr}})
	}
	return out
}

// Rat is o as a rational number; ok is false when it is irrational.
func (o Offset) Rat() (*big.Rat, bool) {
	sum := new(big.Rat)
	for _, t := range o {
		if !t.Irr.IsOne() {
			return nil, false
		}
		sum.Add(sum, t.Coef)
	}
	return sum, true
}

// Scale is a scale's meaning (R-02-SCALE-1): its unit, the root of the
// scales it is related to, and the place of its zero above the root's
// zero, as an amount in the coherent unit of its dimension (magnitude
// one). A scale declared without `from` is its own root, its zero at
// zero.
type Scale struct {
	Key, Name, Symbol string
	Unit              *Unit
	Root              string
	Zero              Offset
	// Period is the circumference of a modular scale as an amount in the
	// coherent unit, nil for a straight one (R-02-MOD-1); Centred puts
	// its residues in (-P/2, P/2] and the cut opposite the zero.
	Period  Offset
	Centred bool
}

// Modular reports whether s is a circle (R-02-MOD-1).
func (s *Scale) Modular() bool { return s != nil && s.Period != nil }

// offsetsEqual reports whether two exact offsets are the same number.
func offsetsEqual(a, b Offset) bool {
	for _, t := range a.Add(b.Neg()) {
		if t.Coef.Sign() != 0 {
			return false
		}
	}
	return true
}

// Related reports whether s and o are related: connected through `from`
// clauses, so `p to S` reads a point of one on the other (R-02-SCALE-4).
func (s *Scale) Related(o *Scale) bool { return s != nil && o != nil && s.Root == o.Root }

// Text is the scale's symbol (R-17-FORMAT-6).
func (s *Scale) Text() string {
	if s.Symbol != "" {
		return s.Symbol
	}
	return s.Name
}

// ScaleMapping is the affine map between the readings of two related
// scales (R-02-SCALE-4): a reading x on the source is the reading
// x·Factor + Offset on the target, Offset in the target's unit.
type ScaleMapping struct {
	Factor Mag
	Offset Offset
}

// ScaleMap is the map from readings on `from` to readings on `to`; ok is
// false when the scales are not related.
//
// A reading x on S is the amount x·mag(S) + zero(S) above the root's
// zero, so on T it reads (x·mag(S) + zero(S) − zero(T)) / mag(T).
func ScaleMap(from, to *Scale) (ScaleMapping, bool) {
	if !from.Related(to) {
		return ScaleMapping{}, false
	}
	tm := to.Unit.orOne().Mag
	inv := MagOne().Div(tm)
	return ScaleMapping{
		Factor: from.Unit.orOne().Mag.Div(tm),
		Offset: from.Zero.Add(to.Zero.Neg()).Times(inv),
	}, true
}
