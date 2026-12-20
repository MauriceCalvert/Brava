/-
Featherweight Brava — T5: the state operations, related.

`EnvFree x`: `x` neither reads nor writes the frame (gateway steps, the owner table,
`conform`, the primitives), so it runs alike from two states that differ only in
their frames. The frame operations (`readVar`, `declare`, `setVal`, `checkPos`) are
related one by one under `EnvRev`.
-/
import Featherweight.T5Base

namespace Core
namespace Deloan

open Core.Proof

/-! ## Computations that ignore the frame -/

def EnvFree (x : M α) : Prop :=
  ∀ s e, (ExceptT.run x).run { s with env := e } =
    (((ExceptT.run x).run s).1, { ((ExceptT.run x).run s).2 with env := e })

namespace EnvFree

theorem pure' (a : α) : EnvFree (pure a : M α) := fun _ _ => rfl
theorem throw' (e : Signal) : EnvFree (throw e : M α) := fun _ _ => rfl
theorem stuck' (m : String) : EnvFree (stuck m : M α) := fun _ _ => rfl
theorem raise' (g : Catalogue) : EnvFree (raise g : M α) := fun _ _ => rfl

theorem bind' {x : M α} {f : α → M β} (hx : EnvFree x) (hf : ∀ a, EnvFree (f a)) : EnvFree (x >>= f) := by
  intro s e
  rw [run_bind_eq, run_bind_eq, hx s e]
  generalize (ExceptT.run x).run s = q
  obtain ⟨r, t⟩ := q
  cases r with
  | ok a => exact hf a t e
  | error _ => rfl

theorem map' {x : M α} {f : α → β} (hx : EnvFree x) : EnvFree (f <$> x) := by
  rw [← bind_pure_comp]; exact bind' hx fun _ => pure' _

theorem ofConst {x : M α} {r : Except Signal α} (h : Const x r) : EnvFree x := by
  intro s e; rw [h, h]

theorem ofIs {x : M α} (h : Const.Is x) : EnvFree x := let ⟨_, hr⟩ := h; ofConst hr

theorem forIn' {l : List α} {f : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a, EnvFree (f a ⟨⟩)) :
    EnvFree (forIn l ⟨⟩ f) := by
  induction l with
  | nil => exact pure' _
  | cons a l ih =>
      rw [List.forIn_cons]
      refine bind' (hf a) fun r => ?_
      cases r with
      | done b => exact pure' _
      | yield b => exact ih

/-- A step that reads the state and sets a state built from it without touching
the frame. -/
theorem getSet {g : St → St} {k : St → M α} (hg : ∀ s e, g { s with env := e } = { g s with env := e })
    (hk : ∀ s, EnvFree (k s)) (hk' : ∀ s e, k { s with env := e } = k s) :
    EnvFree (get >>= fun s => set (g s) >>= fun _ => k s) := by
  intro s e
  show (ExceptT.run (set (g { s with env := e }) >>= fun _ => k { s with env := e })).run { s with env := e } = _
  rw [run_bind_eq, hk' s e]
  show (ExceptT.run (k s)).run (g { s with env := e }) = _
  rw [hg s e, hk s _]
  rfl

end EnvFree

theorem envFree_checkLive (v : Val) : EnvFree (checkLive v) := by
  cases v
  case handle h =>
    unfold checkLive
    intro s e
    simp only [run_bind_eq]
    have h1 : (ExceptT.run (get : M St)).run { s with env := e } = (.ok { s with env := e }, { s with env := e }) := rfl
    have h2 : (ExceptT.run (get : M St)).run s = (.ok s, s) := rfl
    rw [h1, h2]
    dsimp only
    by_cases hc : s.live.contains h = true <;> simp only [hc, ↓reduceIte] <;> rfl
  all_goals (unfold checkLive; exact EnvFree.pure' _)

theorem envFree_releaseId (cx : Ctx) (h : HandleId) : EnvFree (releaseId cx h) := by
  intro s e
  rw [releaseId_run, releaseId_run]
  by_cases hc : s.live.contains h = true <;> simp only [hc, ↓reduceIte, Bool.false_eq_true]
  cases cx.oracle releaseGw [.handle h] s.gwCalls <;> rfl

theorem envFree_releaseUnwind (cx : Ctx) : ∀ (q : Panic) (hs : List HandleId), EnvFree (releaseUnwind (releaseId cx) q hs)
  | _, [] => by rw [releaseUnwind]; exact EnvFree.pure' _
  | _, _ :: _ => by
      rw [releaseUnwind]
      exact EnvFree.bind' (envFree_releaseId cx _) fun r => by cases r <;> exact envFree_releaseUnwind cx _ _

theorem envFree_releaseAll (cx : Ctx) : ∀ (hs : List HandleId), EnvFree (releaseAll (releaseId cx) hs)
  | [] => by rw [releaseAll]; exact EnvFree.pure' _
  | _ :: _ => by
      rw [releaseAll]
      exact EnvFree.bind' (envFree_releaseId cx _) fun r => by
        cases r
        · exact envFree_releaseAll cx _
        · exact EnvFree.map' (envFree_releaseUnwind cx _ _)

theorem envFree_newHandle : EnvFree newHandle := by
  unfold newHandle
  intro s e
  rfl

theorem envFree_conform (t : Ty) (v : Val) : EnvFree (conform t v) := EnvFree.ofIs (conform_const t v)
theorem envFree_evalPrim (op : Prim) (vs : List Val) : EnvFree (evalPrim op vs) :=
  EnvFree.ofIs (evalPrim_const op vs)

theorem envFree_gateway (cx : Ctx) (g : String) (vs : List Val) : EnvFree (gatewayStep cx g vs) := by
  unfold gatewayStep
  dsimp only
  cases hg : cx.prog.gateways.find? (·.name == g) with
  | none => exact EnvFree.stuck' _
  | some gw =>
      dsimp only
      have rest : EnvFree (do
          forIn vs PUnit.unit fun v _ => do
            checkLive v
            pure (ForInStep.yield PUnit.unit)
          let s ← get
          set { s with gwCalls := s.gwCalls + 1, gwLog := (g, vs, s.gwCalls) :: s.gwLog }
          match cx.oracle g vs s.gwCalls with
            | GwResult.foreignFault => throw Signal.fatal
            | GwResult.newHandle => newHandle
            | GwResult.value v => conform (gw : Gateway).result v
            | GwResult.raise _ => stuck s!"gateway {g} answered a panic (§7)" : M Val) := by
        refine EnvFree.bind' (EnvFree.forIn' fun v => EnvFree.bind' (envFree_checkLive v) fun _ => EnvFree.pure' _)
          fun _ => ?_
        refine EnvFree.getSet (fun _ _ => rfl) (fun st => ?_) (fun _ _ => rfl)
        split
        · exact EnvFree.throw' _
        · exact envFree_newHandle
        · exact envFree_conform _ _
        · exact EnvFree.stuck' _
      split
      · exact EnvFree.bind' (EnvFree.stuck' _) fun _ => rest
      · exact rest

end Deloan
end Core
