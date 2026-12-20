import Lean

namespace NetCrypto.PublicContracts

/-- Every needed HKDF block has a nonzero counter representable in one
octet for output lengths within the RFC 5869 limit. -/
theorem hkdfCounterBounds (hashLength outputLength counter : Nat)
    (withinLimit : outputLength ≤ 255 * hashLength)
    (counterPositive : 0 < counter)
    (needed : (counter - 1) * hashLength < outputLength) :
    1 ≤ counter ∧ counter < 256 := by
  constructor
  · exact counterPositive
  · by_cases h : counter < 256
    · exact h
    · exfalso
      have atLeast255 : 255 ≤ counter - 1 := by omega
      have tooLate := Nat.mul_le_mul_right hashLength atLeast255
      omega

/-- The byte mask selects either input for every pair of octets. -/
theorem selectOctet (condition : Bool) (a b : BitVec 8) :
    let mask : BitVec 8 := 0 - (if condition then 1 else 0)
    ((a &&& mask) ||| (b &&& ~~~mask)) = (if condition then a else b) := by
  cases condition
  · change ((a &&& 0#8) ||| (b &&& BitVec.allOnes 8)) = b
    rw [BitVec.and_zero, BitVec.zero_or, BitVec.and_allOnes]
  · change ((a &&& BitVec.allOnes 8) ||| (b &&& 0#8)) = a
    rw [BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

/-- The XOR selection used by the software public entry point. -/
theorem selectOctetXor (condition : Bool) (a b : BitVec 8) :
    let flag : BitVec 8 := if condition then 1 else 0
    let mask := 255 * flag
    (b ^^^ ((a ^^^ b) &&& mask)) = (if condition then a else b) := by
  cases condition
  · change (b ^^^ ((a ^^^ b) &&& 0)) = b
    simp
  · change (b ^^^ ((a ^^^ b) &&& BitVec.allOnes 8)) = a
    rw [BitVec.and_allOnes, BitVec.xor_comm a b, ← BitVec.xor_assoc,
      BitVec.xor_self, BitVec.zero_xor]

/-- The widened remainder gives the original byte. -/
theorem selectorByteRemainder (value : BitVec 8) :
    (256 + value.toNat) % 256 = value.toNat := by
  have within : value.toNat < 256 := value.isLt
  rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt within,
    Nat.mod_eq_of_lt within]

def selectLists (condition : Bool) (left right : List (BitVec 8)) : List (BitVec 8) :=
  let flag : BitVec 8 := if condition then 1 else 0
  List.zipWith (fun a b => b ^^^ ((a ^^^ b) &&& (255 * flag))) left right

/-- The masked fold selects an entire input when the two public lengths agree. -/
theorem selectLists_eq (condition : Bool) (left right : List (BitVec 8))
    (sameLength : left.length = right.length) :
    selectLists condition left right = if condition then left else right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => cases condition <;> rfl
    | cons b bs => simp at sameLength
  | cons a as ih =>
    cases right with
    | nil => simp at sameLength
    | cons b bs =>
      have tails : as.length = bs.length := by simpa using sameLength
      have head := selectOctetXor condition a b
      have tail := ih bs tails
      unfold selectLists at tail ⊢
      simp only [List.zipWith_cons_cons]
      cases condition <;> simp_all

/-- Every one-based loop index designates an octet in both inputs. -/
theorem selectIndicesPresent (left right : List (BitVec 8))
    (sameLength : left.length = right.length) (index : Nat)
    (positive : 0 < index) (within : index ≤ left.length) :
    ∃ a b, left[index - 1]? = some a ∧ right[index - 1]? = some b := by
  have inLeft : index - 1 < left.length := by omega
  have inRight : index - 1 < right.length := by omega
  exact ⟨left[index - 1]'inLeft, right[index - 1]'inRight,
    List.getElem?_eq_getElem inLeft, List.getElem?_eq_getElem inRight⟩

/-- A limb read that masks a full-width word preserves every stored radix digit. -/
theorem readStoredLimb (limb : BitVec 16) :
    ((limb.zeroExtend 64) &&& 0xffff).truncate 16 = limb := by
  apply BitVec.eq_of_toNat_eq
  have h : limb.toNat < 2 ^ 16 := limb.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and]
  have e : (0xffff : BitVec 64).toNat = 2 ^ 16 - 1 := by decide
  rw [e, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- An AEAD result fits precisely on the accepted plaintext range if
the list can hold the tag. -/
theorem aeadOutputFits (capacity plaintext : Nat) (tagFits : 16 ≤ capacity) :
    plaintext + 16 ≤ capacity ↔ plaintext ≤ capacity - 16 := by
  omega

/-- A mask formed from one bit implements a conditional pair swap
for all 16-bit limbs. -/
theorem swapLimb (condition : Bool) (a b : BitVec 16) :
    let flag : BitVec 16 := if condition then 1 else 0
    let mask := (0xFFFF * flag) &&& 0xFFFF
    let delta := (a ^^^ b) &&& mask
    (a ^^^ delta, b ^^^ delta) = (if condition then (b, a) else (a, b)) := by
  cases condition
  · change (a ^^^ ((a ^^^ b) &&& 0), b ^^^ ((a ^^^ b) &&& 0)) = (a, b)
    simp
  · change (a ^^^ ((a ^^^ b) &&& BitVec.allOnes 16),
              b ^^^ ((a ^^^ b) &&& BitVec.allOnes 16)) = (b, a)
    simp only [BitVec.and_allOnes]
    congr 1
    · rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · rw [BitVec.xor_comm a b, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

end NetCrypto.PublicContracts
