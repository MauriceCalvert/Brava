/-
Featherweight Brava — theorem T4 (no shared mutable state).

Rationale 27 §8: "A value contains no mutable location, and no handle unless its
type says so; sending a handle-free value shares nothing."

* **No mutable location.** `Val` has no location, pointer or cell: a value is its
  structure, and value equality is structural (`LawfulBEq Val`, `Core.lean`). The
  only state is the frame's bindings and the owner table, and a binding is updated
  only by name: updating one binding never changes another (`t4_noAlias`; for whole
  blocks, `Frame.lean`: a binding changes only if the block assigns or lends it).
* **No handle unless the type says so** (`t4`): a value of a type that mentions no
  `Releasable` handle (`Ty.hasHandle = false`) contains no handle anywhere — not in
  a field, element, key, payload, captured environment or iterator source. By
  induction over the value's typing derivation `WT`.
* **Sending shares nothing** (`t4_send`): a handle-free value names no entry of any
  owner table, so binding it in another task's frame changes neither task's owner
  table and no release in either task can reach it.
-/
import Featherweight.T3

namespace Core

/-! ## The handles inside a value -/

/-! ## Theorem T4 -/

/-- **T4 (no handle unless the type says so).** A value of a type that mentions no
handle contains no handle. By induction over the typing derivation (`WT.handles_nil`, used by
the T1/T2 proofs as well). -/
theorem t4 {p : Program} {t : Ty} {v : Val} (h : WT p t v) (ht : t.hasHandle = false) : v.handles = [] :=
  WT.handles_nil h ht

/-- **T4 (no mutable location).** Updating one binding of a frame changes no other:
bindings hold values, not references to shared cells. -/
theorem t4_noAlias (x y : String) (f : Binding → Binding) (hne : y ≠ x) :
    ∀ env : List (String × Binding), (updateEnv x f env).lookup y = env.lookup y
  | [] => rfl
  | (z, b) :: rest => by
      unfold updateEnv
      by_cases hz : z = x
      · subst hz
        simp only [beq_self_eq_true, ↓reduceIte, List.lookup_cons]
        have : (y == z) = false := by simpa using hne
        simp [this]
      · have hzx : (z == x) = false := by simpa using hz
        simp only [hzx, Bool.false_eq_true, ↓reduceIte, List.lookup_cons]
        split
        · rfl
        · exact t4_noAlias x y f hne rest

/-- **T4 (sending shares nothing).** A value of a handle-free type names no handle,
so no owner table (the sender's or the receiver's) has an entry for anything in it;
binding it in the receiver's frame leaves the receiver's owner table as it was, and
the sender's releases cannot reach it. -/
theorem t4_send {p : Program} {t : Ty} {v : Val} (hw : WT p t v) (ht : t.hasHandle = false)
    (x : String) (ty : Option Ty) (s : St) :
    (∀ h ∈ v.handles, h ∈ s.live ∨ h ∈ s.released → False) ∧
      ((ExceptT.run (declare x ty v)).run s).2.live = s.live ∧
      ((ExceptT.run (declare x ty v)).run s).2.released = s.released := by
  have hd : ∀ q : St → Prop, q s → (∀ s', s'.live = s.live → s'.released = s.released → q s') →
      q ((ExceptT.run (declare x ty v)).run s).2 := by
    intro q hq hk
    unfold declare
    simp only [run_bind_eq]
    have : (ExceptT.run (get : M St)).run s = (.ok s, s) := rfl
    rw [this]
    dsimp only
    split
    · exact hq
    · exact hk _ rfl rfl
  refine ⟨fun h hm _ => (by rw [t4 hw ht] at hm; cases hm), ?_, ?_⟩
  · exact hd (fun s' => s'.live = s.live) rfl fun _ h _ => h
  · exact hd (fun s' => s'.released = s.released) rfl fun _ _ h => h

end Core
