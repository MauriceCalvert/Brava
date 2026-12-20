import Lean

/-!
The carry pass in standard_source/Field25519/field_25519.brava.
Limbs are little-endian. A low-to-high carry propagates in radix 2^16.
The carry out of the sixteenth limb is multiplied by 38 and added to
the first limb. This file models that pass using unbounded naturals.
-/
namespace NetCrypto.Field25519

def radix : Nat := 2 ^ 16
def limbCount : Nat := 16
def capacity : Nat := radix ^ limbCount
def fieldBits : Nat := 255
def topRadix : Nat := 2 ^ fieldBits
def topDifference : Nat := 19
def prime : Nat := topRadix - topDifference
def foldFactor : Nat := 2 * topDifference

-- A product limb sums at most sixteen products, each weighted at most 38.
def productLimbBound : Nat := limbCount * foldFactor * (radix - 1) ^ 2

/-- Addition, padded subtraction, and the bit-255 fold also satisfy the carry input bound. -/
theorem elementaryLimbBounds (left right top : Nat)
    (leftFits : left < radix) (rightFits : right < radix) (topFits : top < radix) :
    left + right ≤ productLimbBound ∧
    right ≤ left + 2 * (radix - foldFactor) ∧
    left + 2 * (radix - foldFactor) - right ≤ productLimbBound ∧
    right ≤ left + 2 * (radix - 1) ∧
    left + 2 * (radix - 1) - right ≤ productLimbBound ∧
    left + topDifference * (top / (radix / 2)) ≤ productLimbBound := by
  have addBound : 2 * radix ≤ productLimbBound := by decide
  have lowPad : radix ≤ 2 * (radix - foldFactor) := by decide
  have otherPad : radix ≤ 2 * (radix - 1) := by decide
  have lowPadBound : radix + 2 * (radix - foldFactor) ≤ productLimbBound := by decide
  have otherPadBound : radix + 2 * (radix - 1) ≤ productLimbBound := by decide
  have halfRadix : 2 * (radix / 2) = radix := by decide
  have topBit : top / (radix / 2) < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix / 2)).2
    simpa [halfRadix] using topFits
  have foldedCarry := Nat.mul_le_mul_left topDifference (show top / (radix / 2) ≤ 1 by omega)
  have foldBound : radix + topDifference ≤ productLimbBound := by decide
  rw [Nat.mul_one] at foldedCarry
  omega

def value : List Nat → Nat
  | [] => 0
  | limb :: rest => limb + radix * value rest

def propagate (carry : Nat) : List Nat → List Nat × Nat
  | [] => ([], carry)
  | limb :: rest =>
    let digit := limb + carry
    let (tail, high) := propagate (digit / radix) rest
    (digit % radix :: tail, high)

def addLow (extra : Nat) : List Nat → List Nat
  | [] => []
  | low :: rest => (low + extra) :: rest

def carryPass (limbs : List Nat) : List Nat :=
  let (low, high) := propagate 0 limbs
  addLow (foldFactor * high) low

def foldValue (n : Nat) : Nat := n % capacity + foldFactor * (n / capacity)

theorem radix_pos : 0 < radix := by decide
theorem capacity_pos : 0 < capacity := by decide
theorem factor_lt_radix : 2 * foldFactor < radix := by decide
theorem factor_lt_capacity : foldFactor < capacity := by decide

theorem propagate_length (carry : Nat) (limbs : List Nat) :
    (propagate carry limbs).1.length = limbs.length := by
  induction limbs generalizing carry with
  | nil => rfl
  | cons limb rest ih => simp [propagate, ih]

theorem propagate_fits (carry : Nat) (limbs : List Nat) :
    ∀ digit ∈ (propagate carry limbs).1, digit < radix := by
  induction limbs generalizing carry with
  | nil => simp [propagate]
  | cons limb rest ih =>
    intro digit member
    simp only [propagate, List.mem_cons] at member
    rcases member with eq | member
    · rw [eq]
      exact Nat.mod_lt _ radix_pos
    · exact ih _ _ member

theorem propagate_value (carry : Nat) (limbs : List Nat) :
    value (propagate carry limbs).1 + radix ^ limbs.length * (propagate carry limbs).2 =
      value limbs + carry := by
  induction limbs generalizing carry with
  | nil => simp [propagate, value]
  | cons limb rest ih =>
    simp only [propagate, value, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (radix ^ rest.length) radix, Nat.mul_assoc, Nat.add_assoc,
      ← Nat.mul_add, ih, Nat.mul_add]
    have h := Nat.mod_add_div (limb + carry) radix
    omega

theorem fitted_value_lt (limbs : List Nat) (fit : ∀ digit ∈ limbs, digit < radix) :
    value limbs < radix ^ limbs.length := by
  induction limbs with
  | nil => simp [value]
  | cons limb rest ih =>
    have head := fit limb (by simp)
    have tail := ih (fun digit member => fit digit (List.mem_cons_of_mem _ member))
    have bound := Nat.mul_le_mul_left radix (Nat.succ_le_of_lt tail)
    simp only [value, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (radix ^ rest.length) radix]
    change radix * (value rest + 1) ≤ _ at bound
    rw [Nat.mul_add, Nat.mul_one] at bound
    omega

theorem propagate_split (limbs : List Nat) (len : limbs.length = limbCount) :
    value (propagate 0 limbs).1 = value limbs % capacity ∧
    (propagate 0 limbs).2 = value limbs / capacity := by
  have exactValue := propagate_value 0 limbs
  rw [Nat.add_zero, len] at exactValue
  change value (propagate 0 limbs).1 + capacity * (propagate 0 limbs).2 = value limbs at exactValue
  have lowBound := fitted_value_lt (propagate 0 limbs).1 (propagate_fits 0 limbs)
  rw [propagate_length, len] at lowBound
  change value (propagate 0 limbs).1 < capacity at lowBound
  constructor
  · rw [← exactValue, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lowBound]
  · rw [← exactValue, Nat.add_mul_div_left _ _ capacity_pos, Nat.div_eq_of_lt lowBound, Nat.zero_add]

theorem addLow_length (extra : Nat) (limbs : List Nat) :
    (addLow extra limbs).length = limbs.length := by
  cases limbs <;> rfl

theorem addLow_value (extra : Nat) (limbs : List Nat) (nonempty : limbs ≠ []) :
    value (addLow extra limbs) = value limbs + extra := by
  cases limbs with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail =>
    simp only [addLow, value]
    omega

theorem carryPass_length (limbs : List Nat) : (carryPass limbs).length = limbs.length := by
  simp [carryPass, addLow_length, propagate_length]

theorem carryPass_value (limbs : List Nat) (len : limbs.length = limbCount) :
    value (carryPass limbs) = foldValue (value limbs) := by
  have nonempty : (propagate 0 limbs).1 ≠ [] := by
    intro empty
    have h := propagate_length 0 limbs
    rw [empty, len] at h
    contradiction
  have split := propagate_split limbs len
  unfold carryPass foldValue
  rw [addLow_value _ _ nonempty, split.1, split.2]

theorem foldFactor_congruent : foldFactor % prime = capacity % prime := by decide

theorem foldValue_mod (n : Nat) : foldValue n % prime = n % prime := by
  unfold foldValue
  calc
    (n % capacity + foldFactor * (n / capacity)) % prime =
        (n % capacity + capacity * (n / capacity)) % prime := by
          rw [Nat.add_mod (n % capacity) (foldFactor * (n / capacity)),
            Nat.add_mod (n % capacity) (capacity * (n / capacity))]
          rw [Nat.mul_mod foldFactor (n / capacity), Nat.mul_mod capacity (n / capacity),
            foldFactor_congruent]
    _ = n % prime := by rw [Nat.mod_add_div]

theorem value_add_cap_le (cap : Nat) (limbs : List Nat)
    (fit : ∀ digit ∈ limbs, digit < cap) :
    value limbs + cap ≤ cap * radix ^ limbs.length := by
  induction limbs with
  | nil => simp [value]
  | cons limb rest ih =>
    have head := fit limb (by simp)
    have tail := ih (fun digit member => fit digit (List.mem_cons_of_mem _ member))
    have bound := Nat.mul_le_mul_left radix tail
    simp only [value, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (radix ^ rest.length) radix, ← Nat.mul_assoc cap radix,
      Nat.mul_comm cap radix, Nat.mul_assoc]
    apply Nat.le_trans _ bound
    rw [Nat.mul_add]
    have capBound := Nat.mul_le_mul_right cap (show 2 ≤ radix by decide)
    omega

theorem first_fold_lt (n : Nat) (bound : n < (productLimbBound + 1) * capacity) :
    foldValue n < 2 * capacity := by
  have q := (Nat.div_lt_iff_lt_mul capacity_pos).2 bound
  have r := Nat.mod_lt n capacity_pos
  have small : foldFactor * (productLimbBound + 1) < capacity := by decide
  have term := Nat.mul_le_mul_left foldFactor (Nat.le_of_lt q)
  unfold foldValue
  omega

theorem second_fold_lt (n : Nat) (bound : n < 2 * capacity) :
    foldValue n < capacity + foldFactor := by
  have q : n / capacity < 2 := (Nat.div_lt_iff_lt_mul capacity_pos).2 bound
  have term := Nat.mul_le_mul_left foldFactor (show n / capacity ≤ 1 by omega)
  have r := Nat.mod_lt n capacity_pos
  unfold foldValue
  omega

theorem addLow_fits (limbs : List Nat) (extra : Nat)
    (fit : ∀ digit ∈ limbs, digit < radix)
    (safeLow : ∀ low rest, limbs = low :: rest → low + extra < radix) :
    ∀ digit ∈ addLow extra limbs, digit < radix := by
  cases limbs with
  | nil => simp [addLow]
  | cons low rest =>
    intro digit member
    simp only [addLow, List.mem_cons] at member
    rcases member with eq | member
    · rw [eq]
      exact safeLow low rest rfl
    · exact fit digit (List.mem_cons_of_mem _ member)

theorem last_pass_fits (limbs : List Nat) (len : limbs.length = limbCount)
    (small : value limbs < capacity + foldFactor) :
    ∀ digit ∈ carryPass limbs, digit < radix := by
  have split := propagate_split limbs len
  unfold carryPass
  apply addLow_fits
  · exact propagate_fits 0 limbs
  · intro low rest shape
    by_cases below : value limbs < capacity
    · rw [split.2, Nat.div_eq_of_lt below, Nat.mul_zero, Nat.add_zero]
      exact propagate_fits 0 limbs low (by rw [shape]; simp)
    · have hFactor := factor_lt_capacity
      have bound : value limbs < 2 * capacity := by omega
      have q : value limbs / capacity < 2 := (Nat.div_lt_iff_lt_mul capacity_pos).2 bound
      have qpos : 0 < value limbs / capacity := Nat.div_pos (by omega) capacity_pos
      have one : value limbs / capacity = 1 := by omega
      have parts := Nat.mod_add_div (value limbs) capacity
      rw [one, Nat.mul_one] at parts
      have smallLow : value (propagate 0 limbs).1 < foldFactor := by rw [split.1]; omega
      rw [shape] at smallLow
      simp only [value] at smallLow
      rw [split.2, one, Nat.mul_one]
      have hRadix := factor_lt_radix
      omega

/-- Three passes preserve the field value and put every digit in its 16-bit range. -/
theorem threeCarryPasses (limbs : List Nat) (len : limbs.length = limbCount)
    (bound : ∀ digit ∈ limbs, digit ≤ productLimbBound) :
    let result := carryPass (carryPass (carryPass limbs))
    result.length = limbCount ∧ (∀ digit ∈ result, digit < radix) ∧
      value result % prime = value limbs % prime := by
  have inputBound := value_add_cap_le (productLimbBound + 1) limbs (by
    intro digit mem
    exact Nat.lt_succ_of_le (bound digit mem))
  rw [len] at inputBound
  change value limbs + (productLimbBound + 1) ≤ (productLimbBound + 1) * capacity at inputBound
  have firstBound : value (carryPass limbs) < 2 * capacity := by
    rw [carryPass_value _ len]
    exact first_fold_lt _ (by omega)
  have firstLen : (carryPass limbs).length = limbCount := by simpa [carryPass_length] using len
  have secondLen : (carryPass (carryPass limbs)).length = limbCount := by simpa [carryPass_length] using len
  have secondBound : value (carryPass (carryPass limbs)) < capacity + foldFactor := by
    rw [carryPass_value _ firstLen]
    exact second_fold_lt _ firstBound
  refine ⟨?_, last_pass_fits _ secondLen secondBound, ?_⟩
  · simpa [carryPass_length] using len
  · rw [carryPass_value _ secondLen, foldValue_mod, carryPass_value _ firstLen, foldValue_mod,
      carryPass_value _ len, foldValue_mod]

/-- info: 'NetCrypto.Field25519.threeCarryPasses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms threeCarryPasses

/-- The indices used by the product loop, with zero-based indices in the model. -/
def coefficientTerms (index : Fin limbCount) : List (Fin limbCount × Fin limbCount) :=
  ((List.finRange limbCount).flatMap fun i => (List.finRange limbCount).map fun j => (i, j))
    |>.filter fun (i, j) => (i.val + j.val) % limbCount == index.val

set_option maxRecDepth 4096 in
theorem coefficientTerms_length : ∀ index : Fin limbCount,
    (coefficientTerms index).length = limbCount := by decide

def weightedProduct (left right : Fin limbCount → Nat) (pair : Fin limbCount × Fin limbCount) : Nat :=
  left pair.1 * right pair.2 *
    (if limbCount ≤ pair.1.val + pair.2.val then foldFactor else 1)

theorem sum_le_length_mul (terms : List Nat) (limit : Nat)
    (bound : ∀ term ∈ terms, term ≤ limit) : terms.sum ≤ terms.length * limit := by
  induction terms with
  | nil => simp
  | cons head tail ih =>
    have hHead := bound head (by simp)
    have hTail := ih (fun term member => bound term (List.mem_cons_of_mem _ member))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The weighted schoolbook products that reach one accumulator fit its input bound. -/
theorem coefficient_bounded (left right : Fin limbCount → Nat)
    (leftFits : ∀ i, left i < radix) (rightFits : ∀ i, right i < radix) (index : Fin limbCount) :
    ((coefficientTerms index).map (weightedProduct left right)).sum ≤ productLimbBound := by
  have h := sum_le_length_mul ((coefficientTerms index).map (weightedProduct left right))
    (foldFactor * (radix - 1) ^ 2) (by
      intro term member
      obtain ⟨pair, _, rfl⟩ := List.mem_map.mp member
      have hL : left pair.1 ≤ radix - 1 := by have := leftFits pair.1; omega
      have hR : right pair.2 ≤ radix - 1 := by have := rightFits pair.2; omega
      have one_le_factor : 1 ≤ foldFactor := by decide
      have hWeight : (if limbCount ≤ pair.1.val + pair.2.val then foldFactor else 1) ≤ foldFactor := by
        split <;> omega
      have hProduct := Nat.mul_le_mul (Nat.mul_le_mul hL hR) hWeight
      simpa [weightedProduct, Nat.pow_two, Nat.mul_comm] using hProduct)
  rwa [List.length_map, coefficientTerms_length, ← Nat.mul_assoc] at h

def carryBound : Nat := (2 * productLimbBound) / radix
def word64Limit : Nat := 2 ^ 64

theorem carryBound_le_input : carryBound ≤ productLimbBound := by decide
theorem digit_sum_fits_word : 2 * productLimbBound < word64Limit := by decide
theorem folded_digit_fits_input : (radix - 1) + foldFactor * carryBound ≤ productLimbBound := by
  decide

/-- All additions feeding the propagation steps fit in an unsigned 64-bit word. -/
def carriesFitWords (carry : Nat) : List Nat → Prop
  | [] => True
  | limb :: rest =>
    limb + carry < word64Limit ∧ carriesFitWords ((limb + carry) / radix) rest

theorem propagate_bounded (limbs : List Nat) (carry : Nat)
    (bound : ∀ digit ∈ limbs, digit ≤ productLimbBound)
    (inputCarry : carry ≤ carryBound) :
    carriesFitWords carry limbs ∧ (propagate carry limbs).2 ≤ carryBound := by
  induction limbs generalizing carry with
  | nil => exact ⟨True.intro, inputCarry⟩
  | cons limb rest ih =>
    have head := bound limb (by simp)
    have sum := Nat.add_le_add head (Nat.le_trans inputCarry carryBound_le_input)
    have smallSum : limb + carry ≤ 2 * productLimbBound := by omega
    have child := ih ((limb + carry) / radix) (fun digit mem => bound digit (List.mem_cons_of_mem _ mem))
      (Nat.div_le_div_right smallSum)
    exact ⟨⟨Nat.lt_of_le_of_lt smallSum digit_sum_fits_word, child.1⟩, child.2⟩

theorem pass_bounded (limbs : List Nat)
    (bound : ∀ digit ∈ limbs, digit ≤ productLimbBound) :
    carriesFitWords 0 limbs ∧ (∀ digit ∈ carryPass limbs, digit ≤ productLimbBound) := by
  have propagated := propagate_bounded limbs 0 bound (Nat.zero_le _)
  have fit := propagate_fits 0 limbs
  refine ⟨propagated.1, ?_⟩
  intro digit member
  change digit ∈ addLow (foldFactor * (propagate 0 limbs).2) (propagate 0 limbs).1 at member
  cases shape : (propagate 0 limbs).1 with
  | nil => simp [shape, addLow] at member
  | cons head rest =>
    rw [shape] at fit member
    simp only [addLow, List.mem_cons] at member
    rcases member with eq | mem
    · rw [eq]
      have headBound : head ≤ radix - 1 := by have := fit head (by simp); omega
      exact Nat.le_trans (Nat.add_le_add headBound (Nat.mul_le_mul_left _ propagated.2))
        folded_digit_fits_input
    · have small : digit < radix := fit digit (List.mem_cons_of_mem _ mem)
      have radixBound : radix ≤ productLimbBound := by decide
      omega

/-- The three propagation passes and their final low-limb folds stay in Word64. -/
theorem threeCarryPassesFitWords (limbs : List Nat)
    (bound : ∀ digit ∈ limbs, digit ≤ productLimbBound) :
    carriesFitWords 0 limbs ∧ carriesFitWords 0 (carryPass limbs) ∧
      carriesFitWords 0 (carryPass (carryPass limbs)) ∧
      (∀ digit ∈ carryPass (carryPass (carryPass limbs)), digit < word64Limit) := by
  have first := pass_bounded limbs bound
  have second := pass_bounded _ first.2
  have third := pass_bounded _ second.2
  refine ⟨first.1, second.1, third.1, ?_⟩
  intro digit mem
  exact Nat.lt_of_le_of_lt (third.2 digit mem) (by decide)

/-- The schoolbook loop wraps an index at most once. -/
theorem product_index (i j : Fin limbCount) :
    (i.val + j.val) % limbCount =
      if limbCount ≤ i.val + j.val then i.val + j.val - limbCount else i.val + j.val := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases wraps : limbCount ≤ i.val + j.val
  · simp only [wraps, ite_true]
    rw [Nat.mod_eq_sub_mod wraps, Nat.mod_eq_of_lt]
    omega
  · simp only [wraps, ite_false, Nat.mod_eq_of_lt (Nat.lt_of_not_ge wraps)]

/-- Wrapping a term and weighting it by 38 preserves its value modulo the prime. -/
theorem weightedProduct_mod (left right : Fin limbCount → Nat) (i j : Fin limbCount) :
    (weightedProduct left right (i, j) * radix ^ ((i.val + j.val) % limbCount)) % prime =
      (left i * right j * radix ^ (i.val + j.val)) % prime := by
  rw [product_index]
  by_cases wraps : limbCount ≤ i.val + j.val
  · simp only [weightedProduct, wraps, ite_true]
    calc
      (left i * right j * foldFactor * radix ^ (i.val + j.val - limbCount)) % prime =
          (left i * right j * radix ^ (i.val + j.val - limbCount) * foldFactor) % prime := by
            rw [Nat.mul_right_comm (left i * right j)]
      _ = (left i * right j * radix ^ (i.val + j.val - limbCount) * capacity) % prime := by
            rw [Nat.mul_mod _ foldFactor, Nat.mul_mod _ capacity, foldFactor_congruent]
      _ = _ := by
            unfold capacity
            rw [Nat.mul_assoc (left i * right j), ← Nat.pow_add, Nat.sub_add_cancel wraps]
  · simp [weightedProduct, wraps]

theorem partial_sum_le (count : Nat) (terms : List Nat) :
    (terms.take count).sum ≤ terms.sum := by
  induction terms generalizing count with
  | nil => simp
  | cons head tail ih =>
    cases count with
    | zero => simp
    | succ count =>
      simp only [List.take_succ_cons, List.sum_cons]
      exact Nat.add_le_add_left (ih count) head

/-- Every partial sum of the fixed-order product loop fits Word64. -/
theorem coefficient_partial_sum_fits_word (left right : Fin limbCount → Nat)
    (leftFits : ∀ i, left i < radix) (rightFits : ∀ i, right i < radix)
    (index : Fin limbCount) (count : Nat) :
    (((coefficientTerms index).map (weightedProduct left right)).take count).sum < word64Limit := by
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans (partial_sum_le _ _) (coefficient_bounded left right leftFits rightFits index))
    (by decide)

/-- info: 'NetCrypto.Field25519.weightedProduct_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms weightedProduct_mod

/-- info: 'NetCrypto.Field25519.coefficient_partial_sum_fits_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms coefficient_partial_sum_fits_word
/-- info: 'NetCrypto.Field25519.threeCarryPassesFitWords' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms threeCarryPassesFitWords

def foldTopValue (n : Nat) : Nat := n % topRadix + topDifference * (n / topRadix)

theorem topRadix_pos : 0 < topRadix := by decide
theorem prime_relation : prime + topDifference = topRadix := by decide
theorem topDifference_small : 2 * topDifference < topRadix := by decide
theorem topDifference_lt_prime : topDifference < prime := by decide
theorem capacity_relation : capacity = 2 * topRadix := by decide
theorem top_radix_congruent : topDifference % prime = topRadix % prime := by decide

theorem foldTopValue_mod (n : Nat) : foldTopValue n % prime = n % prime := by
  unfold foldTopValue
  calc
    (n % topRadix + topDifference * (n / topRadix)) % prime =
        (n % topRadix + topRadix * (n / topRadix)) % prime := by
          rw [Nat.add_mod (n % topRadix) (topDifference * (n / topRadix)),
            Nat.add_mod (n % topRadix) (topRadix * (n / topRadix))]
          rw [Nat.mul_mod topDifference (n / topRadix), Nat.mul_mod topRadix (n / topRadix),
            top_radix_congruent]
    _ = n % prime := by rw [Nat.mod_add_div]

theorem first_top_fold (n : Nat) (bound : n < capacity) :
    foldTopValue n < topRadix + topDifference := by
  rw [capacity_relation] at bound
  have q := (Nat.div_lt_iff_lt_mul topRadix_pos).2 bound
  have r := Nat.mod_lt n topRadix_pos
  have term := Nat.mul_le_mul_left topDifference (show n / topRadix ≤ 1 by omega)
  unfold foldTopValue
  omega

theorem second_top_fold (n : Nat) (bound : n < topRadix + topDifference) :
    foldTopValue n < topRadix := by
  unfold foldTopValue
  by_cases below : n < topRadix
  · simp [Nat.div_eq_of_lt below, Nat.mod_eq_of_lt below, below]
  · have margin := topDifference_small
    have high : n < 2 * topRadix := by omega
    have q := (Nat.div_lt_iff_lt_mul topRadix_pos).2 high
    have qpos : 0 < n / topRadix := Nat.div_pos (by omega) topRadix_pos
    have one : n / topRadix = 1 := by omega
    have parts := Nat.mod_add_div n topRadix
    rw [one, Nat.mul_one] at parts ⊢
    omega

-- This conditional describes the value selected by the implementation's XOR
-- swap. It makes no assertion about the timing of the generated machine code.
def selectCanonical (folded : Nat) : Nat :=
  if topRadix ≤ folded + topDifference then (folded + topDifference) % topRadix else folded

theorem selectCanonical_eq (folded : Nat) (bounded : folded < topRadix) :
    selectCanonical folded = folded % prime := by
  have pRel := prime_relation
  have dSmall := topDifference_lt_prime
  unfold selectCanonical
  by_cases chooseReduced : topRadix ≤ folded + topDifference
  · have pLe : prime ≤ folded := by omega
    have same : folded + topDifference - topRadix = folded - prime := by omega
    have rTop : folded - prime < topRadix := by omega
    have rPrime : folded - prime < prime := by omega
    simp only [chooseReduced, ite_true]
    rw [Nat.mod_eq_sub_mod chooseReduced, same, Nat.mod_eq_of_lt rTop,
      Nat.mod_eq_sub_mod pLe, Nat.mod_eq_of_lt rPrime]
  · have pBound : folded < prime := by omega
    simp [chooseReduced, Nat.mod_eq_of_lt pBound]

/-- Two bit-255 folds and the final selection produce the canonical field value. -/
theorem canonicalValue (n : Nat) (bound : n < capacity) :
    selectCanonical (foldTopValue (foldTopValue n)) = n % prime := by
  rw [selectCanonical_eq _ (second_top_fold _ (first_top_fold n bound)),
    foldTopValue_mod, foldTopValue_mod]

/-- info: 'NetCrypto.Field25519.canonicalValue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms canonicalValue

theorem scale_sum (terms : List Nat) (scale : Nat) :
    ((terms.map fun term => term * scale).sum) = terms.sum * scale := by
  induction terms with
  | nil => simp
  | cons head tail ih => simp [ih, Nat.add_mul]

theorem sum_pointwise_add (items : List α) (f g : α → Nat) :
    (items.map fun item => f item + g item).sum = (items.map f).sum + (items.map g).sum := by
  induction items with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_mod_congr (items : List α) (f g : α → Nat)
    (congruent : ∀ item ∈ items, f item % prime = g item % prime) :
    (items.map f).sum % prime = (items.map g).sum % prime := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod (f head), Nat.add_mod (g head),
      congruent head (by simp), ih (fun item member => congruent item (List.mem_cons_of_mem _ member))]

theorem sum_select [DecidableEq α] (items : List α) (key : α) (n : Nat)
    (unique : items.Nodup) :
    (items.map fun item => if key = item then n else 0).sum = if key ∈ items then n else 0 := by
  induction items with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨absent, uniqueTail⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons, List.sum_cons, ih uniqueTail, List.mem_cons]
    by_cases same : key = head
    · subst key
      simp [absent]
    · simp [same]

theorem sum_partition [DecidableEq κ] (keys : List κ) (items : List α)
    (key : α → κ) (term : α → Nat) (unique : keys.Nodup)
    (covered : ∀ item ∈ items, key item ∈ keys) :
    (keys.map fun k => ((items.filter fun item => key item == k).map term).sum).sum =
      (items.map term).sum := by
  induction items with
  | nil =>
    induction keys with
    | nil => rfl
    | cons head tail ih => simpa using ih (List.nodup_cons.mp unique).2 (by simp)
  | cons head tail ih =>
    have splitSum : ∀ k : κ,
        (((head :: tail).filter fun item => key item == k).map term).sum =
        (if key head = k then term head else 0) + ((tail.filter fun item => key item == k).map term).sum := by
      intro k
      by_cases same : key head = k <;> simp [same]
    rw [show (keys.map fun k => (((head :: tail).filter fun item => key item == k).map term).sum) =
        (keys.map fun k => (if key head = k then term head else 0) +
          ((tail.filter fun item => key item == k).map term).sum) from List.map_congr_left fun k _ => splitSum k]
    rw [sum_pointwise_add, sum_select keys (key head) (term head) unique]
    have present : key head ∈ keys := covered head (by simp)
    simp only [present, ↓reduceIte, List.map_cons, List.sum_cons]
    rw [ih (fun item member => covered item (List.mem_cons_of_mem _ member))]

theorem sum_flatMap_nat (items : List α) (expand : α → List Nat) :
    (items.flatMap expand).sum = (items.map fun item => (expand item).sum).sum := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp [ih]

theorem sum_products (items : List α) (left right : α → Nat) :
    ((items.flatMap fun i => items.map fun j => (i, j)).map
      fun pair => left pair.1 * right pair.2).sum =
      (items.map left).sum * (items.map right).sum := by
  simp only [List.map_flatMap, List.map_map, sum_flatMap_nat, Function.comp_def]
  rw [← scale_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have row := scale_sum (items.map right) (left i)
  rw [List.map_map] at row
  simpa [Function.comp_def, Nat.mul_comm] using row

/-- Radix evaluation for a complete vector of limb coefficients. -/
def vectorValue (limbs : Fin limbCount → Nat) : Nat :=
  ((List.finRange limbCount).map fun i => limbs i * radix ^ i.val).sum

def productCoefficient (left right : Fin limbCount → Nat) (i : Fin limbCount) : Nat :=
  ((coefficientTerms i).map (weightedProduct left right)).sum

/-- The weighted schoolbook coefficients encode the full product modulo the prime. -/
theorem productValue_mod (left right : Fin limbCount → Nat) :
    vectorValue (productCoefficient left right) % prime =
      (vectorValue left * vectorValue right) % prime := by
  let indices := List.finRange limbCount
  let pairs := indices.flatMap fun i => indices.map fun j => (i, j)
  let key (pair : Fin limbCount × Fin limbCount) : Fin limbCount :=
    ⟨(pair.1.val + pair.2.val) % limbCount, Nat.mod_lt _ (by decide)⟩
  let wrapped (pair : Fin limbCount × Fin limbCount) :=
    weightedProduct left right pair * radix ^ (key pair).val
  let unwrapped (pair : Fin limbCount × Fin limbCount) :=
    (left pair.1 * radix ^ pair.1.val) * (right pair.2 * radix ^ pair.2.val)
  have atIndex (i : Fin limbCount) :
      productCoefficient left right i * radix ^ i.val =
        (((pairs.filter fun pair => key pair == i).map wrapped).sum) := by
    have filters : (pairs.filter fun pair => key pair == i) = coefficientTerms i := by
      unfold coefficientTerms
      rfl
    rw [filters]
    unfold productCoefficient
    rw [← scale_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hi : (p.1.val + p.2.val) % limbCount = i.val := by
      exact beq_iff_eq.mp (List.mem_filter.mp hp).2
    simp [wrapped, key, hi]
  have regrouped : vectorValue (productCoefficient left right) = (pairs.map wrapped).sum := by
    unfold vectorValue
    rw [List.map_congr_left (fun i _ => atIndex i)]
    exact sum_partition indices pairs key wrapped (List.nodup_finRange _) (fun p _ => List.mem_finRange (key p))
  have distributed : (pairs.map unwrapped).sum = vectorValue left * vectorValue right :=
    sum_products indices (fun i => left i * radix ^ i.val) (fun j => right j * radix ^ j.val)
  rw [regrouped]
  refine Eq.trans (sum_mod_congr pairs wrapped unwrapped ?_) (congrArg (· % prime) distributed)
  intro pair _
  have product := weightedProduct_mod left right pair.1 pair.2
  have eq : unwrapped pair = left pair.1 * right pair.2 * radix ^ (pair.1.val + pair.2.val) := by
    rw [show radix ^ (pair.1.val + pair.2.val) = radix ^ pair.1.val * radix ^ pair.2.val from Nat.pow_add ..]
    simp [unwrapped, Nat.mul_assoc, Nat.mul_left_comm]
  rw [eq]
  exact product

theorem value_finRange (n : Nat) (digits : Fin n → Nat) :
    value ((List.finRange n).map digits) =
      ((List.finRange n).map fun i => digits i * radix ^ i.val).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.finRange_succ, List.map_cons, List.map_map, Function.comp_def,
      value, List.sum_cons, Fin.val_zero, Nat.pow_zero, Nat.mul_one, Fin.val_succ]
    rw [ih (fun i => digits i.succ)]
    congr 1
    rw [Nat.mul_comm radix, ← scale_sum, List.map_map]
    simp only [Function.comp_def, Nat.pow_succ, Nat.mul_assoc]

def canonicalCarried (raw : List Nat) : Nat :=
  selectCanonical (foldTopValue (foldTopValue (value (carryPass (carryPass (carryPass raw))))))

theorem canonicalCarried_eq (digits : Fin limbCount → Nat)
    (fits : ∀ i, digits i ≤ productLimbBound) :
    canonicalCarried ((List.finRange limbCount).map digits) = vectorValue digits % prime := by
  let raw := (List.finRange limbCount).map digits
  have len : raw.length = limbCount := by simp [raw]
  have bounded : ∀ digit ∈ raw, digit ≤ productLimbBound := by
    intro digit member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact fits i
  obtain ⟨carriedLen, carriedFits, carriedMod⟩ := threeCarryPasses raw len bounded
  have valueBound := fitted_value_lt _ carriedFits
  rw [carriedLen] at valueBound
  unfold canonicalCarried
  rw [canonicalValue _ valueBound, carriedMod]
  exact congrArg (· % prime) (value_finRange _ digits)

/-- Schoolbook multiplication followed by carry and canonical reduction returns the reduced product. -/
theorem canonicalProduct (left right : Fin limbCount → Nat)
    (leftFits : ∀ i, left i < radix) (rightFits : ∀ i, right i < radix) :
    canonicalCarried ((List.finRange limbCount).map (productCoefficient left right)) =
      (vectorValue left * vectorValue right) % prime := by
  rw [canonicalCarried_eq]
  · exact productValue_mod left right
  · exact coefficient_bounded left right leftFits rightFits

/-- info: 'NetCrypto.Field25519.canonicalProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonicalProduct

theorem vectorValue_add (left right : Fin limbCount → Nat) :
    vectorValue (fun i => left i + right i) = vectorValue left + vectorValue right := by
  unfold vectorValue
  simpa only [Nat.add_mul] using
    sum_pointwise_add (List.finRange limbCount)
      (fun i => left i * radix ^ i.val) (fun i => right i * radix ^ i.val)

/-- Accumulating the per-limb sums and reducing gives field addition. -/
theorem canonicalSum (left right : Fin limbCount → Nat)
    (leftFits : ∀ i, left i < radix) (rightFits : ∀ i, right i < radix) :
    canonicalCarried ((List.finRange limbCount).map fun i => left i + right i) =
      (vectorValue left + vectorValue right) % prime := by
  rw [canonicalCarried_eq (fun i => left i + right i), vectorValue_add]
  intro i
  exact (elementaryLimbBounds _ _ 0 (leftFits i) (rightFits i) radix_pos).1

def subtractPad (i : Fin limbCount) : Nat :=
  if i.val = 0 then 2 * (radix - foldFactor) else 2 * (radix - 1)

set_option maxRecDepth 4096 in
theorem subtractPad_value : vectorValue subtractPad = 4 * prime := by decide

def subtractDigit (left right : Fin limbCount → Nat) (i : Fin limbCount) : Nat :=
  left i + subtractPad i - right i

theorem subtractDigit_fits (left right : Fin limbCount → Nat) (i : Fin limbCount)
    (leftFits : left i < radix) (rightFits : right i < radix) :
    right i ≤ left i + subtractPad i ∧ subtractDigit left right i ≤ productLimbBound := by
  obtain ⟨_, lo, loBound, hi, hiBound, _⟩ :=
    elementaryLimbBounds _ _ 0 leftFits rightFits radix_pos
  by_cases low : i.val = 0
  · simpa [subtractDigit, subtractPad, low] using And.intro lo loBound
  · simpa [subtractDigit, subtractPad, low] using And.intro hi hiBound

theorem subtractDigits_value (left right : Fin limbCount → Nat)
    (leftFits : ∀ i, left i < radix) (rightFits : ∀ i, right i < radix) :
    vectorValue (subtractDigit left right) + vectorValue right =
      vectorValue left + 4 * prime := by
  have cancel : (fun i => subtractDigit left right i + right i) = (fun i => left i + subtractPad i) := by
    funext i
    exact Nat.sub_add_cancel (subtractDigit_fits left right i (leftFits i) (rightFits i)).1
  rw [← vectorValue_add (subtractDigit left right) right, cancel, vectorValue_add, subtractPad_value]

/-- Padded subtraction produces the canonical additive difference. -/
theorem canonicalDifference (left right : Fin limbCount → Nat)
    (leftFits : ∀ i, left i < radix) (rightFits : ∀ i, right i < radix) :
    let result := canonicalCarried ((List.finRange limbCount).map (subtractDigit left right))
    result < prime ∧ (result + vectorValue right) % prime = vectorValue left % prime := by
  intro result
  have reduced : result = vectorValue (subtractDigit left right) % prime :=
    canonicalCarried_eq _ (fun i => (subtractDigit_fits left right i (leftFits i) (rightFits i)).2)
  have primePos : 0 < prime := by decide
  refine ⟨reduced ▸ Nat.mod_lt _ primePos, ?_⟩
  calc
    (result + vectorValue right) % prime =
        (vectorValue (subtractDigit left right) + vectorValue right) % prime := by
      rw [reduced, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = vectorValue left % prime := by
      rw [subtractDigits_value left right leftFits rightFits, Nat.add_mul_mod_self_right]

def highLimbWeight : Nat := radix ^ (limbCount - 1)
def highLimbHalf : Nat := radix / 2

/-- Masking the high limb and adding its outgoing bit times 19 at the low end
    implements one mathematical bit-255 fold. -/
theorem foldTopLimbValue (lower high : Nat) (lowerFits : lower < highLimbWeight) :
    lower + high % highLimbHalf * highLimbWeight + topDifference * (high / highLimbHalf) =
      foldTopValue (lower + high * highLimbWeight) := by
  have halfPos : 0 < highLimbHalf := by decide
  have weightPos : 0 < highLimbWeight := by decide
  have topEq : highLimbHalf * highLimbWeight = topRadix := by decide
  have fit : lower + high % highLimbHalf * highLimbWeight < topRadix := by
    have highFit := Nat.mod_lt high halfPos
    have h := Nat.mul_le_mul_right highLimbWeight (Nat.succ_le_of_lt highFit)
    rw [Nat.succ_mul, topEq] at h
    omega
  have split : lower + high * highLimbWeight =
      (lower + high % highLimbHalf * highLimbWeight) + topRadix * (high / highLimbHalf) := by
    have h := congrArg (· * highLimbWeight) (Nat.mod_add_div high highLimbHalf)
    rw [Nat.add_mul, Nat.mul_right_comm highLimbHalf, topEq] at h
    omega
  unfold foldTopValue
  rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fit,
    Nat.mul_comm topRadix, Nat.add_mul_div_right _ _ topRadix_pos, Nat.div_eq_of_lt fit, Nat.zero_add]

/-- info: 'NetCrypto.Field25519.canonicalSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonicalSum

/-- info: 'NetCrypto.Field25519.canonicalDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonicalDifference

/-- info: 'NetCrypto.Field25519.foldTopLimbValue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms foldTopLimbValue

end NetCrypto.Field25519
