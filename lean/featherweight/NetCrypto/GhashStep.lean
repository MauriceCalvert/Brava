import Lean

namespace NetCrypto.GhashStep

abbrev Limb := BitVec 64

def shiftedLow (high low : Limb) : Limb :=
  (low >>> 1) ||| ((high &&& 1) <<< 63)

theorem shiftLimbs (high low : Limb) :
    (high >>> 1) ++ shiftedLow high low = (high ++ low) >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [shiftedLow, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  by_cases left : 64 ≤ i
  · have next : ¬ 1 + i < 64 := by omega
    have minus : 1 + (i - 64) = 1 + i - 64 := by omega
    simp [show ¬ i < 64 by omega, next, minus]
  · by_cases edge : i = 63
    · subst i
      simp
    · have current : i < 64 := by omega
      have next : 1 + i < 64 := by omega
      have below : i < 63 := by omega
      simp [current, next, below]

private theorem lowBit (low : Limb) :
    low &&& 1#64 = if low.getLsbD 0 then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  by_cases atLow : i = 0
  · subst i
    cases h : low.getLsbD 0 <;> simpa using h
  · cases low.getLsbD 0 <;> simp [atLow]

/-- Joining the two updated limbs gives the rolling multiplier step
in SP 800-38D Algorithm 1. -/
theorem advanceLimbs (high low : Limb) :
    ((high >>> 1) ^^^ (0xe100000000000000#64 * (low &&& 1#64))) ++ shiftedLow high low =
      ((high ++ low) >>> 1) ^^^
        (if (high ++ low).getLsbD 0 then 0xe1000000000000000000000000000000#128 else 0#128) := by
  have joined :
      ((high >>> 1) ^^^ (0xe100000000000000#64 * (low &&& 1#64))) ++ shiftedLow high low =
        ((high >>> 1) ++ shiftedLow high low) ^^^ ((0xe100000000000000#64 * (low &&& 1#64)) ++ 0#64) := by
    rw [BitVec.xor_append, BitVec.xor_zero]
  have mask :
      ((0xe100000000000000#64 * (low &&& 1#64)) ++ 0#64) =
        (if low.getLsbD 0 then 0xe1000000000000000000000000000000#128 else 0#128) := by
    rw [lowBit]
    cases low.getLsbD 0 <;> decide
  have least : (high ++ low).getLsbD 0 = low.getLsbD 0 := by
    rw [BitVec.getLsbD_append]
    rfl
  rw [joined, shiftLimbs, mask, least]

abbrev Limbs := Limb × Limb
abbrev State := Limbs × Limbs

def join (value : Limbs) : BitVec 128 := value.1 ++ value.2

def joinState (state : State) : BitVec 128 × BitVec 128 := (join state.1, join state.2)

def step (state : State) (bit : Bool) : State :=
  let digit : Limb := if bit then 1 else 0
  let (result, rolling) := state
  ((result.1 ^^^ (rolling.1 * digit), result.2 ^^^ (rolling.2 * digit)),
   ((rolling.1 >>> 1) ^^^ (0xe100000000000000#64 * (rolling.2 &&& 1#64)),
    shiftedLow rolling.1 rolling.2))

def referenceStep (state : BitVec 128 × BitVec 128) (bit : Bool) : BitVec 128 × BitVec 128 :=
  (if bit then state.1 ^^^ state.2 else state.1,
   (state.2 >>> 1) ^^^ (if state.2.getLsbD 0 then 0xe1000000000000000000000000000000#128 else 0#128))

theorem step_eq_reference (state : State) (bit : Bool) :
    joinState (step state bit) = referenceStep (joinState state) bit := by
  have advanced := advanceLimbs state.2.1 state.2.2
  cases bit <;> simp [step, referenceStep, joinState, join, advanced]
  rw [BitVec.xor_append]

/-- The split-word bit fold agrees with the reference fold for every bit
sequence, including the 128 bits of a GHASH multiplication input. -/
theorem fold_eq_reference (bits : List Bool) (state : State) :
    joinState (bits.foldl step state) = bits.foldl referenceStep (joinState state) := by
  induction bits generalizing state with
  | nil => rfl
  | cons bit bits ih =>
    simp only [List.foldl_cons, ih, step_eq_reference]

end NetCrypto.GhashStep
