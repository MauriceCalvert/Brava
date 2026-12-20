import NetCrypto.P256Words
import NetCrypto.P256Scalar

/-!
The P-256 rings of `standard_source/NetP256/net_p256.brava` and the
Montgomery domain of `NetMontgomery`.

* The `PRIME` and `ORDER` octets decode (`decode_words`) to the SEC 2
  values `p` and `n` at eight limbs, and `negative_inverse` gives the
  reduction factor `-m^(-1) mod 2^32` for both.
* `R = 2^256` has an explicit inverse modulo `p` and `n`, so a residue
  `r` with `r ≡ x * R` represents `x` (`MRep`).
* `multiply_words`, `add_mod` and `residue_subtract` act on
  representatives as multiplication, addition and subtraction.
* `power_words` with a public exponent computes the power, and with
  `p - 2` or `n - 2` the inverse of a nonzero value under Fermat's little
  theorem for the prime modulus, which is an explicit hypothesis.
-/
namespace NetCrypto.P256Domain

open NetCrypto.P256Words
open NetCrypto.P256Scalar

local notation "radix" => (4294967296 : Nat)

def PRIME : List Nat := [0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
def ORDER : List Nat := [0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xbc, 0xe6, 0xfa, 0xad, 0xa7, 0x17, 0x9e, 0x84,
  0xf3, 0xb9, 0xca, 0xc2, 0xfc, 0x63, 0x25, 0x51]

/-- SEC 2 v2 §2.4.2. -/
def p : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1
def n : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- `decode_words`: limb `i` collects octets `4i .. 4i + 3` counted from
the end of the big-endian input. -/
def decodeWords (bytes : List Nat) (width : Nat) : List Nat :=
  (List.range width).map fun i =>
    (List.range 4).foldl (fun word j =>
      if i * 4 + j < bytes.length then word ||| (bytes.getD (bytes.length - (i * 4 + j) - 1) 0 <<< (8 * j))
      else word) 0

def modulusP : List Nat := decodeWords PRIME 8
def modulusN : List Nat := decodeWords ORDER 8

theorem modulusP_value : val modulusP = p ∧ modulusP.length = 8 ∧ Limbs modulusP := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro w h; revert w; decide +kernel

theorem modulusN_value : val modulusN = n ∧ modulusN.length = 8 ∧ Limbs modulusN := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro w h; revert w; decide +kernel

theorem bytesValue_prime : bytesValue PRIME = p := by decide +kernel
theorem bytesValue_order : bytesValue ORDER = n := by decide +kernel

/-- `negative_inverse`: five Newton refinements from one, then negation. -/
def negativeInverse (low : Nat) : Nat :=
  let estimate := (List.range 5).foldl (fun estimate _ =>
    let lowProduct := (low * estimate) % radix
    let correction := (radix + 2 - lowProduct) % radix
    (estimate * correction) % radix) 1
  (radix - estimate) % radix

def factorP : Nat := negativeInverse (modulusP.headD 0)
def factorN : Nat := negativeInverse (modulusN.headD 0)

theorem factorP_inverse : (factorP * modulusP.headD 0) % radix = radix - 1 := by decide +kernel
theorem factorN_inverse : (factorN * modulusN.headD 0) % radix = radix - 1 := by decide +kernel

/-- `R = radix^8` is invertible modulo both primes. -/
def bigR : Nat := radix ^ 8
/-- Explicit inverses of `R`, computed outside Lean and checked here. -/
def rInvP : Nat := 0xfffffffe00000003fffffffd0000000200000001fffffffe0000000300000000
def rInvN : Nat := 0x60d066334905c1e907f8b6041e607725badef3e243566fafce1bc8f79c197c79

theorem rInvP_inverse : (bigR * rInvP) % p = 1 := by decide +kernel
theorem rInvN_inverse : (bigR * rInvN) % n = 1 := by decide +kernel

/-! ### Congruence -/

theorem congruent_refl (m a : Nat) : Congruent m a a := ⟨0, 0, rfl⟩

theorem congruent_symm {m a b : Nat} : Congruent m a b → Congruent m b a
  | ⟨c, d, h⟩ => ⟨d, c, h.symm⟩

theorem congruent_trans {m a b c : Nat} : Congruent m a b → Congruent m b c → Congruent m a c
  | ⟨x, y, h1⟩, ⟨u, v, h2⟩ => ⟨x + u, y + v, by grind⟩

theorem congruent_add {m a b c d : Nat} : Congruent m a b → Congruent m c d →
    Congruent m (a + c) (b + d)
  | ⟨x, y, h1⟩, ⟨u, v, h2⟩ => ⟨x + u, y + v, by grind⟩

theorem congruent_mul {m a b c d : Nat} : Congruent m a b → Congruent m c d →
    Congruent m (a * c) (b * d)
  | ⟨x, y, h1⟩, ⟨u, v, h2⟩ => by
    have e1 : a * c + m * (x * c + a * u + m * x * u) = (a + m * x) * (c + m * u) := by grind
    have e2 : b * d + m * (y * d + b * v + m * y * v) = (b + m * y) * (d + m * v) := by grind
    have e3 : (a + m * x) * (c + m * u) = (b + m * y) * (d + m * v) := by rw [h1, h2]
    exact ⟨x * c + a * u + m * x * u, y * d + b * v + m * y * v, e1.trans (e3.trans e2.symm)⟩

theorem congruent_mod (m a : Nat) : Congruent m (a % m) a :=
  ⟨a / m, 0, by have := Nat.mod_add_div a m; omega⟩

theorem congruent_of_mod_eq {m a b : Nat} (h : a % m = b % m) : Congruent m a b :=
  congruent_trans (congruent_symm (congruent_mod m a)) (h ▸ congruent_mod m b)

theorem mod_eq_of_congruent {m a b : Nat} : Congruent m a b → a % m = b % m
  | ⟨c, d, h⟩ => by
    have := congrArg (· % m) h
    simp only [Nat.add_mul_mod_self_left] at this
    exact this

/-- Cancel a factor with a known inverse. -/
theorem congruent_cancel {m a b k kinv : Nat} (inverse : (k * kinv) % m = 1)
    (h : Congruent m (a * k) (b * k)) : Congruent m a b := by
  have one : Congruent m (k * kinv) 1 := by
    have := congruent_mod m (k * kinv); rw [inverse] at this; exact congruent_symm this
  have h2 := congruent_mul h (congruent_refl m kinv)
  have l : Congruent m (a * k * kinv) a := by
    have := congruent_mul (congruent_refl m a) one
    rw [Nat.mul_one, ← Nat.mul_assoc] at this; exact this
  have r : Congruent m (b * k * kinv) b := by
    have := congruent_mul (congruent_refl m b) one
    rw [Nat.mul_one, ← Nat.mul_assoc] at this; exact this
  exact congruent_trans (congruent_symm l) (congruent_trans h2 r)

/-! ### The Montgomery representation -/

/-- A residue: eight limbs, canonical, representing `x` as `x * R`. -/
def MRep (modulus : List Nat) (r : List Nat) (x : Nat) : Prop :=
  r.length = 8 ∧ Limbs r ∧ val r < val modulus ∧ Congruent (val modulus) (val r) (x * bigR)

/-- A ring of `Montgomery`: its eight limbs, factor and `R` inverse. -/
structure Ring where
  modulus : List Nat
  factor : Nat
  rInv : Nat
  length : modulus.length = 8
  limbs : Limbs modulus
  pos : 0 < val modulus
  inverse : (factor * modulus.headD 0) % radix = radix - 1
  rInverse : (bigR * rInv) % val modulus = 1

def ringP : Ring := ⟨modulusP, factorP, rInvP, modulusP_value.2.1, modulusP_value.2.2,
  by rw [modulusP_value.1]; decide, factorP_inverse, by rw [modulusP_value.1]; exact rInvP_inverse⟩
def ringN : Ring := ⟨modulusN, factorN, rInvN, modulusN_value.2.1, modulusN_value.2.2,
  by rw [modulusN_value.1]; decide, factorN_inverse, by rw [modulusN_value.1]; exact rInvN_inverse⟩

/-- `multiply`: the product of represented values. -/
theorem multiply_rep (ring : Ring) {a b : List Nat} {x y : Nat}
    (ha : MRep ring.modulus a x) (hb : MRep ring.modulus b y) :
    MRep ring.modulus (multiplyWords ring.factor ring.modulus a b) (x * y) := by
  obtain ⟨la, lima, ra, ca⟩ := ha
  obtain ⟨lb, limb, rb, cb⟩ := hb
  obtain ⟨lt, len, lim, cong⟩ :=
    multiplyWords_value ring.factor ring.modulus a b 8 (by decide) ring.length la lb
      ring.limbs lima limb ring.inverse ring.pos ra
  refine ⟨len, lim, lt, ?_⟩
  apply congruent_cancel ring.rInverse
  have prod := congruent_mul ca cb
  have shape : x * bigR * (y * bigR) = x * y * bigR * bigR := by grind
  rw [shape] at prod
  exact congruent_trans cong prod

/-- `residue_add`: the sum of represented values. -/
theorem add_rep (ring : Ring) {a b : List Nat} {x y : Nat}
    (ha : MRep ring.modulus a x) (hb : MRep ring.modulus b y) :
    MRep ring.modulus (addMod a b ring.modulus) (x + y) := by
  obtain ⟨la, lima, ra, ca⟩ := ha
  obtain ⟨lb, limb, rb, cb⟩ := hb
  obtain ⟨v, l, lim⟩ := addMod_value a b ring.modulus (by rw [la, ring.length]) (by rw [lb, ring.length])
    lima limb ring.limbs ring.pos ra rb
  refine ⟨by rw [l, ring.length], lim, by rw [v]; exact Nat.mod_lt _ ring.pos, ?_⟩
  rw [v, Nat.add_mul]
  exact congruent_trans (congruent_mod _ _) (congruent_add ca cb)

/-- `residue_subtract`: the difference `x - y` read modulo the ring. -/
theorem subtract_rep (ring : Ring) {a b : List Nat} {x y : Nat}
    (ha : MRep ring.modulus a x) (hb : MRep ring.modulus b y) :
    ∃ z, Congruent (val ring.modulus) (z + y) x ∧
      MRep ring.modulus (residueSubtract a b ring.modulus) z := by
  obtain ⟨la, lima, ra, ca⟩ := ha
  obtain ⟨lb, limb, rb, cb⟩ := hb
  obtain ⟨v, l, lim⟩ := residueSubtract_value a b ring.modulus (by rw [la, ring.length])
    (by rw [lb, ring.length]) lima limb ring.limbs ra rb
  -- choose z = x + (M - 1) * y, which is x - y modulo M
  refine ⟨x + (val ring.modulus - 1) * y, ?_, ?_⟩
  · refine ⟨0, y, ?_⟩
    have e : (val ring.modulus - 1) * y + y = val ring.modulus * y := by
      rw [← Nat.succ_mul, show (val ring.modulus - 1).succ = val ring.modulus by have := ring.pos; omega]
    rw [Nat.mul_zero, Nat.add_zero, Nat.add_assoc, e]
  · refine ⟨by rw [l, ring.length], lim, by rw [v]; exact Nat.mod_lt _ ring.pos, ?_⟩
    rw [v]
    apply congruent_trans (congruent_mod _ _)
    -- a + M - b ≡ x R + (M - 1) y R
    have shape : (x + (val ring.modulus - 1) * y) * bigR = x * bigR + (val ring.modulus - 1) * (y * bigR) := by
      grind
    rw [shape]
    have b' : Congruent (val ring.modulus) ((val ring.modulus - 1) * val b) ((val ring.modulus - 1) * (y * bigR)) :=
      congruent_mul (congruent_refl _ _) cb
    have lhs : Congruent (val ring.modulus) (val a + val ring.modulus - val b)
        (val a + (val ring.modulus - 1) * val b) := by
      refine ⟨val b, 1, ?_⟩
      have e : (val ring.modulus - 1) * val b + val b = val ring.modulus * val b := by
        rw [← Nat.succ_mul, show (val ring.modulus - 1).succ = val ring.modulus by have := ring.pos; omega]
      omega
    exact congruent_trans lhs (congruent_add ca b')

/-! ### `power_words` -/

/-- `power_words`: square, then multiply by the base when the bit is set. -/
def powerWords (ring : Ring) (one base : List Nat) (exponent : List Nat) : List Nat :=
  (scalarBits exponent).foldl (fun result bit =>
    let squared := multiplyWords ring.factor ring.modulus result result
    if bit then multiplyWords ring.factor ring.modulus squared base else squared) one

theorem powerWords_rep (ring : Ring) {one base : List Nat} {x : Nat}
    (hone : MRep ring.modulus one 1) (hb : MRep ring.modulus base x)
    (exponent : List Nat) (octets : ∀ b ∈ exponent, b < 256) :
    MRep ring.modulus (powerWords ring one base exponent) (x ^ bytesValue exponent) := by
  rw [← scalarBits_value exponent octets]
  have general : ∀ (bits : List Bool) (r : List Nat) (k : Nat), MRep ring.modulus r (x ^ k) →
      MRep ring.modulus (bits.foldl (fun result bit =>
        let squared := multiplyWords ring.factor ring.modulus result result
        if bit then multiplyWords ring.factor ring.modulus squared base else squared) r)
        (x ^ (bits.foldl (fun v b => 2 * v + if b then 1 else 0) k)) := by
    intro bits
    induction bits with
    | nil => intro r k h; exact h
    | cons bit rest ih =>
      intro r k h
      simp only [List.foldl_cons]
      apply ih
      have sq := multiply_rep ring h h
      rw [← Nat.pow_add, ← Nat.two_mul] at sq
      cases bit
      · simpa using sq
      · have m := multiply_rep ring sq hb
        rw [← Nat.pow_succ] at m
        simpa using m
  have := general (scalarBits exponent) one 0 (by simpa using hone)
  simpa [powerWords, bitsValue] using this

/-- With Fermat's little theorem for the prime modulus, `power_words`
with exponent `m - 2` computes the inverse of a nonzero value. -/
theorem inverse_rep (ring : Ring) {one base exponent : List Nat} {x : Nat}
    (hone : MRep ring.modulus one 1) (hb : MRep ring.modulus base x)
    (octets : ∀ b ∈ exponent, b < 256) (minusTwo : bytesValue exponent + 2 = val ring.modulus)
    (fermat : ∀ a, a % val ring.modulus ≠ 0 → a ^ (val ring.modulus - 1) % val ring.modulus = 1)
    (nonzero : x % val ring.modulus ≠ 0) :
    ∃ y, MRep ring.modulus (powerWords ring one base exponent) y ∧ (x * y) % val ring.modulus = 1 := by
  refine ⟨x ^ bytesValue exponent, powerWords_rep ring hone hb exponent octets, ?_⟩
  have e : x * x ^ bytesValue exponent = x ^ (val ring.modulus - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [e]; exact fermat x nonzero

end NetCrypto.P256Domain
