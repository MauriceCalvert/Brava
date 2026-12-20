import Lean

namespace NetCrypto.ChaChaWords

abbrev Word := BitVec 32

def maskedAdd (left right : Word) : Word :=
  (((left.zeroExtend 64 &&& 0xffffffff#64) + (right.zeroExtend 64 &&& 0xffffffff#64))
    &&& 0xffffffff#64).setWidth 32

/-- Keeping the operand widths explicit preserves addition modulo 2^32. -/
theorem maskedAdd_eq (left right : Word) : maskedAdd left right = left + right := by
  have mask : 0xffffffff#32 = BitVec.allOnes 32 := rfl
  simp [maskedAdd, BitVec.zeroExtend, BitVec.setWidth_add _ _ (by decide : 32 ≤ 64)]
  rw [mask]
  simp only [BitVec.and_allOnes]

def maskedRotate (word : Word) (distance : Nat) : Word :=
  let value := word.zeroExtend 64 &&& 0xffffffff#64
  (((value <<< distance) ||| (value >>> (32 - distance))) &&& 0xffffffff#64).setWidth 32

/-- The widened shifts implement the rotation at every quarter-round distance. -/
theorem maskedRotate_eq (word : Word) (distance : Nat) (within : distance < 32) :
    maskedRotate word distance = word.rotateLeft distance := by
  have mask : (0xffffffff#64).setWidth 32 = BitVec.allOnes 32 := rfl
  have bounded : word.zeroExtend 64 &&& 0xffffffff#64 = word.zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
    by_cases withinWord : i < 32
    · have withinWide : i < 64 := by omega
      have set : Nat.testBit 4294967295 i = true := by
        rw [show 4294967295 = 2 ^ 32 - 1 by decide, Nat.testBit_two_pow_sub_one]
        simp [withinWord]
      simp [withinWord, withinWide, set]
    · have zero : word.getLsbD i = false := BitVec.getLsbD_of_ge word i (by omega)
      simp [zero]
  have lowShift : (word.zeroExtend 64 >>> (32 - distance)).setWidth 32 =
      word >>> (32 - distance) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases inWord : i < 32
    · have inWide : 32 - distance + i < 64 := by omega
      simp [BitVec.zeroExtend, inWord, inWide]
    · simp [inWord]
  rw [maskedRotate, bounded, BitVec.setWidth_and, mask, BitVec.and_allOnes, BitVec.setWidth_or,
    BitVec.setWidth_shiftLeft_of_le (by decide : 32 ≤ 64), lowShift]
  simp [BitVec.zeroExtend, BitVec.rotateLeft_def, Nat.mod_eq_of_lt within]

structure Quarter where
  a : Word
  b : Word
  c : Word
  d : Word

def quarterRound (add : Word → Word → Word) (rotate : Word → Nat → Word)
    (state : Quarter) : Quarter :=
  let a := add state.a state.b
  let d := rotate (state.d ^^^ a) 16
  let c := add state.c d
  let b := rotate (state.b ^^^ c) 12
  let a := add a b
  let d := rotate (d ^^^ a) 8
  let c := add c d
  let b := rotate (b ^^^ c) 7
  ⟨a, b, c, d⟩

/-- The widened word operations give the reference quarter-round result. -/
theorem quarterRound_eq (state : Quarter) :
    quarterRound maskedAdd maskedRotate state =
      quarterRound (· + ·) BitVec.rotateLeft state := by
  simp [quarterRound, maskedAdd_eq, maskedRotate_eq]

end NetCrypto.ChaChaWords
