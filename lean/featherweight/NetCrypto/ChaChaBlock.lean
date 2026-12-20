import NetCrypto.ChaChaWords

/-!
This is the indexed-state model of the ChaChaCore block function. Brava's
one-based state positions become Fin 16 positions in this model. The reference
block uses the column and diagonal schedule in RFC 8439 §2.3.
-/

namespace NetCrypto.ChaChaBlock

open NetCrypto.ChaChaWords

abbrev State := Fin 16 → Word

structure Indices where
  a : Fin 16
  b : Fin 16
  c : Fin 16
  d : Fin 16
  deriving DecidableEq

def Indices.distinct (q : Indices) : Prop :=
  q.a ≠ q.b ∧ q.a ≠ q.c ∧ q.a ≠ q.d ∧ q.b ≠ q.c ∧ q.b ≠ q.d ∧ q.c ≠ q.d

instance (q : Indices) : Decidable q.distinct := by
  unfold Indices.distinct
  infer_instance

def put (state : State) (slot : Fin 16) (word : Word) : State :=
  fun i => if i = slot then word else state i

def implementationQuarter (state : State) (q : Indices) : State :=
  let state := put state q.a (maskedAdd (state q.a) (state q.b))
  let state := put state q.d (maskedRotate (state q.d ^^^ state q.a) 16)
  let state := put state q.c (maskedAdd (state q.c) (state q.d))
  let state := put state q.b (maskedRotate (state q.b ^^^ state q.c) 12)
  let state := put state q.a (maskedAdd (state q.a) (state q.b))
  let state := put state q.d (maskedRotate (state q.d ^^^ state q.a) 8)
  let state := put state q.c (maskedAdd (state q.c) (state q.d))
  put state q.b (maskedRotate (state q.b ^^^ state q.c) 7)

def referenceQuarter (state : State) (q : Indices) : State :=
  let result := quarterRound (· + ·) BitVec.rotateLeft
    ⟨state q.a, state q.b, state q.c, state q.d⟩
  put (put (put (put state q.a result.a) q.d result.d) q.c result.c) q.b result.b

/-- The eight sequential writes implement the reference update of four distinct words. -/
theorem implementationQuarter_eq (state : State) (q : Indices) (h : q.distinct) :
    implementationQuarter state q = referenceQuarter state q := by
  rcases h with ⟨ab, ac, ad, bc, bd, cd⟩
  unfold referenceQuarter
  rw [← quarterRound_eq]
  funext slot
  by_cases ha : slot = q.a <;> by_cases hb : slot = q.b <;>
    by_cases hc : slot = q.c <;> by_cases hd : slot = q.d <;>
    simp [implementationQuarter, quarterRound, put, ab, ac, ad, bc, bd, cd,
      Ne.symm ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd, ha, hb, hc, hd]

def implementationSchedule : List Indices :=
  [⟨0, 4, 8, 12⟩, ⟨1, 5, 9, 13⟩, ⟨2, 6, 10, 14⟩, ⟨3, 7, 11, 15⟩,
   ⟨0, 5, 10, 15⟩, ⟨1, 6, 11, 12⟩, ⟨2, 7, 8, 13⟩, ⟨3, 4, 9, 14⟩]

def column (j : Nat) : Indices :=
  ⟨Fin.ofNat 16 j, Fin.ofNat 16 (4 + j), Fin.ofNat 16 (8 + j), Fin.ofNat 16 (12 + j)⟩

def diagonal (j : Nat) : Indices :=
  ⟨Fin.ofNat 16 j, Fin.ofNat 16 (4 + (j + 1) % 4),
   Fin.ofNat 16 (8 + (j + 2) % 4), Fin.ofNat 16 (12 + (j + 3) % 4)⟩

def referenceSchedule : List Indices :=
  (List.range 4).map column ++ (List.range 4).map diagonal

theorem schedule_eq : implementationSchedule = referenceSchedule := by decide

theorem applySchedule_eq (schedule : List Indices)
    (distinct : ∀ q ∈ schedule, q.distinct) (state : State) :
    schedule.foldl implementationQuarter state = schedule.foldl referenceQuarter state := by
  induction schedule generalizing state with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.foldl_cons]
    rw [implementationQuarter_eq state q (distinct q (by simp))]
    exact ih (fun p member => distinct p (by simp [member])) _

theorem doubleRound_eq (state : State) :
    implementationSchedule.foldl implementationQuarter state =
      referenceSchedule.foldl referenceQuarter state := by
  rw [← schedule_eq]
  apply applySchedule_eq
  have allDistinct : implementationSchedule.all (fun q => decide q.distinct) = true := by decide
  intro q member
  have property := List.all_eq_true.mp allDistinct q member
  exact of_decide_eq_true property

def iterate (step : State → State) : Nat → State → State
  | 0, state => state
  | n + 1, state => iterate step n (step state)

def implementationBlock (rounds : Nat) (initial : State) : State :=
  let state := iterate (fun s => implementationSchedule.foldl implementationQuarter s) rounds initial
  fun i => maskedAdd (state i) (initial i)

def referenceBlock (rounds : Nat) (initial : State) : State :=
  let state := iterate (fun s => referenceSchedule.foldl referenceQuarter s) rounds initial
  fun i => state i + initial i

/-- The modeled indexed block agrees with the reference for every initial
state and number of double rounds, including the ten used by ChaCha20. -/
theorem block_eq (rounds : Nat) (initial : State) :
    implementationBlock rounds initial = referenceBlock rounds initial := by
  have steps : (fun s => implementationSchedule.foldl implementationQuarter s) =
      (fun s => referenceSchedule.foldl referenceQuarter s) := funext doubleRound_eq
  simp [implementationBlock, referenceBlock, steps, maskedAdd_eq]

end NetCrypto.ChaChaBlock
