import NetCrypto.P256Certificates
import NetCrypto.P256Scalar
import NetCrypto.P256Domain

/-!
The residues modulo the P-256 primes form a field, and the point theorems
hold there.

* `instField`: `Fin q` is a `Lean.Grind.Field` for an odd prime `q`; the
  inverse is `a ^ (q - 2)`, as `power_words` computes it.
* `fermat_p`, `fermat_n`: Fermat's little theorem for the two moduli, from
  the certificates of `P256Certificates`.
* `inverse_rep_p`, `inverse_rep_n`: `inverse_rep` with its Fermat
  hypothesis discharged.
* `addSpec_comm`, `addSpec_closed`, `curveLaw`: the chord-and-tangent sum
  is commutative with identity `none` and keeps points on the curve, so
  the curve points form a commutative monoid given associativity on the
  curve (`CurveAssoc`). `P256Group.curveAssoc` proves `CurveAssoc` for the
  P-256 coefficient, and `P256Group.scalar_multiply_correct_curve` is
  `scalar_multiply_correct_p` with it discharged.
* `add_represents_p`, `double_represents_p`, `scalar_multiply_correct_p`:
  the point theorems of `P256Points` and `P256Scalar` over `Fin p`.
* `toF_mul`, `toF_add`, `toF_sub`: the value a residue represents maps to
  `Fin p` (or `Fin n`) so that the residue operations of `P256Domain`
  (`multiply_rep`, `add_rep`, `subtract_rep`) are the field operations.
-/
namespace NetCrypto.P256Field

open Lean.Grind
open NetCrypto.P256Prime NetCrypto.P256Certificates
open NetCrypto.P256Domain NetCrypto.P256Points NetCrypto.P256Scalar NetCrypto.P256Words

/-- An odd prime modulus. -/
class OddPrime (q : Nat) : Prop where
  prime : IsPrime q
  odd : 3 ≤ q

instance (q : Nat) [h : OddPrime q] : NeZero q := ⟨by have := h.odd; omega⟩

section
variable {q : Nat} [hq : OddPrime q]

def finInv (a : Fin q) : Fin q := a ^ (q - 2)

def finZpow (a : Fin q) : Int → Fin q
  | .ofNat m => a ^ m
  | .negSucc m => finInv (a ^ (m + 1))

theorem val_one : (1 : Fin q).val = 1 := by
  show 1 % q = 1
  exact Nat.mod_eq_of_lt (by have := hq.odd; omega)

theorem fin_mul_inv {a : Fin q} (h : a ≠ 0) : a * finInv a = 1 := by
  apply Fin.ext
  rw [Fin.val_mul, finInv, Fin.val_pow, val_one, Nat.mul_mod_mod]
  have nz : a.val % q ≠ 0 := by
    rw [Nat.mod_eq_of_lt a.isLt]
    intro e; apply h; exact Fin.ext (by rw [e]; rfl)
  have e : a.val * a.val ^ (q - 2) = a.val ^ (q - 1) := by
    rw [← Nat.pow_succ']; congr 1; have := hq.odd; omega
  rw [e]
  exact fermat hq.prime nz

theorem fin_inv_zero : finInv (0 : Fin q) = 0 := by
  apply Fin.ext
  rw [finInv, Fin.val_pow]
  show 0 ^ (q - 2) % q = 0 % q
  rw [Nat.zero_pow (by have := hq.odd; omega)]

theorem fin_inv_inv (a : Fin q) : finInv (finInv a) = a := by
  by_cases h : a = 0
  · subst h; rw [fin_inv_zero, fin_inv_zero]
  · have h1 := fin_mul_inv h
    have h2 : finInv a ≠ 0 := by
      intro z; rw [z] at h1
      have := congrArg Fin.val h1
      rw [Fin.val_mul, val_one] at this
      simp at this
    have h3 := fin_mul_inv h2
    grind

theorem finZpow_zero (a : Fin q) : finZpow a 0 = 1 := Fin.pow_zero a

omit hq in
theorem finZpow_succ (a : Fin q) (m : Nat) : finZpow a ((m : Int) + 1) = finZpow a m * a :=
  Fin.pow_succ a m

theorem finZpow_neg (a : Fin q) : ∀ k : Int, finZpow a (-k) = finInv (finZpow a k)
  | .ofNat 0 => by
    show a ^ 0 = finInv (a ^ 0)
    rw [Fin.pow_zero]
    apply Fin.ext
    rw [finInv, Fin.val_pow, val_one, Nat.one_pow, Nat.mod_eq_of_lt (by have := hq.odd; omega)]
  | .ofNat (m + 1) => rfl
  | .negSucc m => (fin_inv_inv _).symm

instance instField : Field (Fin q) :=
  { (inferInstance : CommRing (Fin q)) with
    inv := finInv
    div := fun a b => a * finInv b
    zpow := ⟨finZpow⟩
    div_eq_mul_inv := fun _ _ => rfl
    zero_ne_one := by
      intro e
      have := congrArg Fin.val e
      rw [val_one] at this
      exact absurd this (by simp)
    inv_zero := fin_inv_zero
    mul_inv_cancel := fin_mul_inv
    zpow_zero := finZpow_zero
    zpow_succ := finZpow_succ
    zpow_neg := finZpow_neg }

end

/-! ### The two moduli -/

theorem p_value : p = 115792089210356248762697446949407573530086143415290314195533631308867097853951 := by
  decide +kernel

theorem n_value : n = 115792089210356248762697446949407573529996955224135760342422259061068512044369 := by
  decide +kernel

instance oddPrimeP : OddPrime p := ⟨p_value ▸ prime_p, by rw [p_value]; decide⟩
instance oddPrimeN : OddPrime n := ⟨n_value ▸ prime_n, by rw [n_value]; decide⟩

theorem fermat_p (a : Nat) (h : a % p ≠ 0) : a ^ (p - 1) % p = 1 := fermat oddPrimeP.prime h
theorem fermat_n (a : Nat) (h : a % n ≠ 0) : a ^ (n - 1) % n = 1 := fermat oddPrimeN.prime h

/-- `inverse_rep` for the field prime, its Fermat hypothesis proved. -/
theorem inverse_rep_p {one base exponent : List Nat} {x : Nat}
    (hone : MRep ringP.modulus one 1) (hb : MRep ringP.modulus base x)
    (octets : ∀ b ∈ exponent, b < 256) (minusTwo : bytesValue exponent + 2 = p)
    (nonzero : x % p ≠ 0) :
    ∃ y, MRep ringP.modulus (powerWords ringP one base exponent) y ∧ (x * y) % p = 1 := by
  have v : val ringP.modulus = p := modulusP_value.1
  have := inverse_rep ringP hone hb octets (v ▸ minusTwo) (v ▸ fermat_p) (v ▸ nonzero)
  rwa [v] at this

/-- `inverse_rep` for the group order, its Fermat hypothesis proved. -/
theorem inverse_rep_n {one base exponent : List Nat} {x : Nat}
    (hone : MRep ringN.modulus one 1) (hb : MRep ringN.modulus base x)
    (octets : ∀ b ∈ exponent, b < 256) (minusTwo : bytesValue exponent + 2 = n)
    (nonzero : x % n ≠ 0) :
    ∃ y, MRep ringN.modulus (powerWords ringN one base exponent) y ∧ (x * y) % n = 1 := by
  have v : val ringN.modulus = n := modulusN_value.1
  have := inverse_rep ringN hone hb octets (v ▸ minusTwo) (v ▸ fermat_n) (v ▸ nonzero)
  rwa [v] at this

/-! ### Residue values in the field -/

/-- The field element of a represented value. -/
def toF (q : Nat) [OddPrime q] (x : Nat) : Fin q := Fin.ofNat q x

theorem toF_mul (q : Nat) [OddPrime q] (x y : Nat) : toF q (x * y) = toF q x * toF q y := by
  apply Fin.ext; simp [toF, Fin.val_mul, Nat.mul_mod]

theorem toF_add (q : Nat) [OddPrime q] (x y : Nat) : toF q (x + y) = toF q x + toF q y := by
  apply Fin.ext; simp [toF, Fin.val_add, Nat.add_mod]

/-- A difference that `residue_subtract` represents (`z + y ≡ x`) is the
field difference. -/
theorem toF_sub (q : Nat) [OddPrime q] {x y z : Nat} (h : (z + y) % q = x % q) :
    toF q z = toF q x - toF q y := by
  have e : toF q z + toF q y = toF q x := by
    rw [← toF_add]; apply Fin.ext; simp [toF, h]
  rw [← e]; grind

/-- Equal field elements are congruent values: `zero_mask` and the
residue comparisons decide equality in the field (`mrep_eq_iff`). -/
theorem toF_eq_iff (q : Nat) [OddPrime q] (x y : Nat) : toF q x = toF q y ↔ x % q = y % q := by
  constructor
  · intro e; have := congrArg Fin.val e; simpa [toF] using this
  · intro e; apply Fin.ext; simpa [toF] using e

/-! ### The curve law

`addSpec` is defined on every pair of points. It is commutative with
`none` as identity everywhere, and it keeps points on the curve
`y^2 = x^3 - 3x + b`; these are proved here. Associativity holds on the
curve only (the classical group law), stated here as `CurveAssoc` and
proved for P-256 in `P256Group`. -/

section curve
variable {F : Type} [Field F] [DecidableEq F]

def OnCurve (b : F) : Point F → Prop
  | none => True
  | some (x, y) => y * y = x * x * x - 3 * x + b

/-- Associativity of the chord-and-tangent sum on the curve. -/
def CurveAssoc (b : F) : Prop :=
  ∀ P Q R : Point F, OnCurve b P → OnCurve b Q → OnCurve b R →
    addSpec (addSpec P Q) R = addSpec P (addSpec Q R)

omit [DecidableEq F] in
theorem sub_ne_zero_of_ne' {a b : F} (h : a ≠ b) : a - b ≠ 0 := fun e => h (by grind)

theorem addSpec_comm (P Q : Point F) : addSpec P Q = addSpec Q P := by
  match P, Q with
  | none, none => rfl
  | none, some _ => rfl
  | some _, none => rfl
  | some (x1, y1), some (x2, y2) =>
    simp only [addSpec]
    by_cases hx : x1 = x2
    · subst hx
      simp only [ite_true]
      by_cases hy : y1 = y2
      · subst hy; rfl
      · rw [if_neg (fun h => hy h.1), if_neg (fun h => hy h.1.symm)]
    · rw [if_neg hx, if_neg (Ne.symm hx)]
      have d1 := sub_ne_zero_of_ne' (Ne.symm hx)
      have d2 := sub_ne_zero_of_ne' hx
      congr 1
      apply Prod.ext <;> simp only <;> grind

theorem addSpec_closed (two : (2 : F) ≠ 0) (b : F) (P Q : Point F) (hP : OnCurve b P)
    (hQ : OnCurve b Q) : OnCurve b (addSpec P Q) := by
  match P, Q with
  | none, _ => exact hQ
  | some _, none => exact hP
  | some (x1, y1), some (x2, y2) =>
    simp only [OnCurve] at hP hQ
    simp only [addSpec]
    by_cases hx : x1 = x2
    · subst hx
      simp only [ite_true]
      by_cases hy : y1 = y2 ∧ y1 ≠ 0
      · rw [if_pos hy]
        obtain ⟨rfl, hy0⟩ := hy
        simp only [OnCurve]
        have : 2 * y1 ≠ 0 := fun e => by grind
        grind
      · rw [if_neg hy]; trivial
    · rw [if_neg hx]
      simp only [OnCurve]
      have d := sub_ne_zero_of_ne' (Ne.symm hx)
      grind

/-- The points of the curve with `addSpec` form a commutative monoid,
given associativity. -/
theorem curveLaw (two : (2 : F) ≠ 0) (b : F) (assoc : CurveAssoc b) :
    CommMonoidLawOn (Point F) (OnCurve b) addSpec none where
  closed := addSpec_closed two b
  zero_mem := trivial
  assoc := assoc
  comm := fun P Q _ _ => addSpec_comm P Q
  zero_op := fun _ _ => rfl

end curve

/-! ### The point theorems over `Fin p` -/

theorem two_ne_zero_p : (2 : Fin p) ≠ 0 := by decide +kernel

theorem add_represents_p (l r : Jacobian (Fin p)) (a b : Point (Fin p))
    (hl : Represents l a) (hr : Represents r b) : Represents (add l r) (addSpec a b) :=
  add_represents two_ne_zero_p l r a b hl hr

theorem double_represents_p (l : Jacobian (Fin p)) (a : Point (Fin p)) (hl : Represents l a) :
    Represents (double l) (addSpec a a) :=
  double_represents two_ne_zero_p l a hl

/-- `scalar_multiply` on a representation of a curve point `a` over
`Fin p` represents `(bytesValue scalar) • a`, given associativity on the
curve. -/
theorem scalar_multiply_correct_p (b : Fin p) (assoc : CurveAssoc b)
    (base : Jacobian (Fin p)) (a : Point (Fin p)) (ha : OnCurve b a) (hb : Represents base a)
    (scalar : List Nat) (octets : ∀ o ∈ scalar, o < 256) :
    Represents (ladder base (scalarBits scalar)) (nsmul addSpec none a (bytesValue scalar)) :=
  scalar_multiply_correct two_ne_zero_p (curveLaw two_ne_zero_p b assoc) base a ha hb scalar octets

end NetCrypto.P256Field
