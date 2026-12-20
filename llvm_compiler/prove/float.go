package prove

import (
	"math"
	"math/big"
	"strconv"
)

// IEEE reasoning on the bits (lean/featherweight/Featherweight/Ieee.lean),
// as far as the proof layer needs it (finding #480): keys, exact values in
// units of 2^-1074, and round-to-nearest-even of an exact rational to a
// format's key. Go's big.Rat rounds to the nearest float32/float64, ties to
// even, with overflow to ±∞ and gradual underflow — exactly Ieee.lean's
// `rkey` (`rnd`, `posKey`).

const (
	signBit = uint64(0x8000000000000000)
	infMagU = uint64(0x7FF0000000000000)
)

var (
	infMag    = new(big.Int).SetUint64(infMagU)
	negInfMag = neg(infMag)
	unitScale = new(big.Int).Lsh(bi(1), 1074)
)

// singleOf is `Fmt.ofDigits`: binary32 for 1..6 digits, binary64 above.
func singleOf(digits int) bool { return digits <= 6 }

// fltKey is the IEEE order on the bits: the magnitude, negated when the sign
// bit is set (-0.0 and +0.0 share the key 0).
func fltKey(bits uint64) *big.Int {
	m := new(big.Int).SetUint64(bits &^ signBit)
	if bits>>63 == 0 {
		return m
	}
	return m.Neg(m)
}

func fnan(bits uint64) bool { return bits&^signBit > infMagU }

// units: the exact value of a magnitude, in units of 2^-1074.
func units(mg uint64) *big.Int {
	e := mg >> 52
	m := mg & ((1 << 52) - 1)
	if e == 0 {
		return new(big.Int).SetUint64(m)
	}
	v := new(big.Int).SetUint64((1 << 52) + m)
	return v.Lsh(v, uint(e-1))
}

// keyVal: the exact value of a key, in units.
func keyVal(k *big.Int) *big.Int {
	if k.Sign() >= 0 {
		return units(k.Uint64())
	}
	return neg(units(neg(k).Uint64()))
}

// keyBits: the bits of a key (the non-negative zero for key 0).
func keyBits(k *big.Int) uint64 {
	if k.Sign() >= 0 {
		return k.Uint64()
	}
	return neg(k).Uint64() | signBit
}

// rkey rounds r (in units of 2^-1074) to the format and returns the key of
// the result (±∞ beyond the largest finite value).
func rkey(single bool, r *big.Rat) *big.Int {
	x := new(big.Rat).Quo(r, new(big.Rat).SetInt(unitScale))
	var f float64
	if single {
		f32, _ := x.Float32()
		f = float64(f32)
	} else {
		f, _ = x.Float64()
	}
	return fltKey(math.Float64bits(f))
}

func ratI(n *big.Int) *big.Rat { return new(big.Rat).SetInt(n) }

// fltFin: keys strictly between those of -∞ and +∞.
func fltFin(l, h *big.Int) bool { return negInfMag.Cmp(l) < 0 && h.Cmp(infMag) < 0 }

func qdiv(x, y *big.Int) *big.Rat {
	return new(big.Rat).SetFrac(mul(x, unitScale), y)
}

// fltArith is Proof.lean `fltArith`: the float result of op on two floats
// known by their keys, if both are finite and of one format; nil otherwise.
func fltArith(op string, a, b *AVal) *AVal {
	if a.K != AFlt || b.K != AFlt || a.Single != b.Single || !fltFin(a.Lo, a.Hi) || !fltFin(b.Lo, b.Hi) {
		return nil
	}
	f := a.Single
	A, B, C, D := keyVal(a.Lo), keyVal(a.Hi), keyVal(b.Lo), keyVal(b.Hi)
	switch op {
	case "add":
		return aflt(f, rkey(f, ratI(add(A, C))), rkey(f, ratI(add(B, D))))
	case "sub":
		return aflt(f, rkey(f, ratI(sub(A, D))), rkey(f, ratI(sub(B, C))))
	case "mul":
		ps := []*big.Int{mul(A, C), mul(A, D), mul(B, C), mul(B, D)}
		lo, hi := ps[0], ps[0]
		for _, p := range ps[1:] {
			lo, hi = minI(lo, p), maxI(hi, p)
		}
		us := ratI(unitScale)
		return aflt(f, rkey(f, new(big.Rat).Quo(ratI(lo), us)), rkey(f, new(big.Rat).Quo(ratI(hi), us)))
	case "quot":
		l2, h2 := b.Lo, b.Hi
		switch {
		case l2.Sign() > 0:
			var lo, hi *big.Rat
			if A.Sign() >= 0 {
				lo = qdiv(A, D)
			} else {
				lo = qdiv(A, C)
			}
			if B.Sign() >= 0 {
				hi = qdiv(B, C)
			} else {
				hi = qdiv(B, D)
			}
			return aflt(f, rkey(f, lo), rkey(f, hi))
		case h2.Sign() < 0:
			var lo, hi *big.Rat
			if B.Sign() <= 0 {
				lo = qdiv(B, C)
			} else {
				lo = qdiv(B, D)
			}
			if A.Sign() <= 0 {
				hi = qdiv(A, D)
			} else {
				hi = qdiv(A, C)
			}
			return aflt(f, rkey(f, lo), rkey(f, hi))
		}
	}
	return nil
}

func fmtFlt(b uint64) string {
	return strconv.FormatFloat(math.Float64frombits(b), 'g', -1, 64)
}

func fmtKey(k *big.Int) string {
	if k.Cmp(infMag) > 0 || k.Cmp(negInfMag) < 0 {
		return "NaN"
	}
	return fmtFlt(keyBits(k))
}

// floatBits rounds a decimal literal's text to the format and returns its
// binary64 bits (a binary32 value widened exactly).
func floatBits(text string, single bool) (uint64, bool) {
	r, ok := new(big.Rat).SetString(text)
	if !ok {
		return 0, false
	}
	if single {
		f, _ := r.Float32()
		return math.Float64bits(float64(f)), true
	}
	f, _ := r.Float64()
	return math.Float64bits(f), true
}
