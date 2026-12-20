import Lean

/-!
Carry folding for the radix-2^32 multiplication loop in NetMontgomery.
The input bounds describe a one-bit upper limb and the two word-sized carries
from the multiply and reduction passes.
-/

namespace NetCrypto.MontgomeryCarry

def radix : Nat := 4294967296

/-- Combining the carry passes preserves the low word and the next upper limb. -/
theorem combine (upper first second : Nat)
    (upperBound : upper ≤ 1) (firstBound : first < radix)
    (secondBound : second < radix) :
    let extra := upper + first
    let final := extra % radix + second
    let combined := extra + second
    combined % radix = final % radix ∧
    combined / radix = extra / radix + final / radix ∧
    combined / radix ≤ 1 := by
  unfold radix at *
  dsimp
  omega

/-- Extracting the low bit of the upper carry preserves its full value. -/
theorem upperMask (upper first second : Nat)
    (upperBound : upper ≤ 1) (firstBound : first < radix)
    (secondBound : second < radix) :
    ((upper + first + second) / radix &&& 1) = (upper + first + second) / radix := by
  let top := (upper + first + second) / radix
  change (top &&& 1) = top
  have bound : top ≤ 1 := (combine upper first second upperBound firstBound secondBound).2.2
  cases shape : top with
  | zero => decide
  | succ n =>
    rw [shape] at bound
    have noHigher : n ≤ 0 := Nat.le_of_succ_le_succ bound
    have isZero : n = 0 := Nat.eq_zero_of_le_zero noHigher
    subst n
    decide

def reductionLow (base modulus low upper : Nat) : Nat :=
  if upper = 1 ∨ modulus ≤ low then (low + base - modulus) % base else low

/-- With the one-subtraction bound, the selected low words represent
the complete value reduced modulo the modulus. -/
theorem reductionLow_eq (base modulus low upper : Nat)
    (modulusFits : modulus < base) (lowFits : low < base)
    (upperFits : upper ≤ 1) (oneSubtraction : low + upper * base < 2 * modulus) :
    reductionLow base modulus low upper = (low + upper * base) % modulus := by
  by_cases upperZero : upper = 0
  · subst upper
    simp only [Nat.zero_mul, Nat.add_zero] at oneSubtraction ⊢
    by_cases subtract : modulus ≤ low
    · have rearrange : low + base - modulus = base + (low - modulus) := by omega
      have reducedBound : low - modulus < modulus := by omega
      have reducedFits : low - modulus < base := Nat.lt_of_le_of_lt (Nat.sub_le _ _) lowFits
      simp only [reductionLow, subtract, or_true, ite_true, rearrange]
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt reducedFits, Nat.mod_eq_sub_mod subtract, Nat.mod_eq_of_lt reducedBound]
    · have below : low < modulus := Nat.lt_of_not_ge subtract
      simp [reductionLow, subtract, Nat.mod_eq_of_lt below]
  · have upperOne : upper = 1 := by omega
    subst upper
    simp only [Nat.one_mul] at oneSubtraction ⊢
    have subtract : modulus ≤ low + base := by omega
    have reducedBound : low + base - modulus < modulus := by omega
    have reducedFits : low + base - modulus < base := by omega
    simp only [reductionLow, true_or, ite_true]
    rw [Nat.mod_eq_of_lt reducedFits, Nat.mod_eq_sub_mod subtract, Nat.mod_eq_of_lt reducedBound]

/-- The masked word selection implements the conditional used in the model. -/
theorem maskedSelect (value difference : BitVec 32) (subtract : Bool) :
    value ^^^ ((value ^^^ difference) * (if subtract then 1 else 0)) =
      (if subtract then difference else value) := by
  cases subtract
  · simp
  · simp [← BitVec.xor_assoc]

/-- Read a little-endian residue at the public ring width. Missing high
limbs are zero. Limbs above the width are outside the resulting vector. -/
def residueWords (width : Nat) (words : List (BitVec 32)) : Fin width → BitVec 32 :=
  fun index => words[index.val]?.getD 0

def selectResidue (width : Nat) (left right : List (BitVec 32)) (flag : Bool) :
    Fin width → BitVec 32 :=
  fun index =>
    let first := residueWords width left index
    let second := residueWords width right index
    first ^^^ ((first ^^^ second) * (if flag then 1 else 0))

/-- The limb-wise calculation selects the complete normalized residue. -/
theorem selectResidue_eq (width : Nat) (left right : List (BitVec 32)) (flag : Bool) :
    selectResidue width left right flag = residueWords width (if flag then right else left) := by
  funext index
  change (_ ^^^ ((_ ^^^ _) * (if flag then 1 else 0))) = _
  rw [maskedSelect]
  cases flag <;> rfl

end NetCrypto.MontgomeryCarry
