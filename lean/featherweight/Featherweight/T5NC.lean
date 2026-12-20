/-
Featherweight Brava — T5: expressions and calls never end with a jump.

An expression ends with a value or with a panic, a foreign fault, a stuck state or
fuel exhaustion — never with `return`, `exit` or `next`: a call catches its body's
`return` and turns a stray `exit` or `next` into a stuck state. For every program.
-/
import Featherweight.T5Ops

namespace Core
namespace Deloan

/-- `x` never ends with a jump. -/
def NC (x : M α) : Prop := ∀ s e, ((ExceptT.run x).run s).1 = .error e → NoCtl e

namespace NC

theorem pure' (a : α) : NC (pure a : M α) := fun _ _ h => by cases h
theorem throw' {e : Signal} (h : NoCtl e) : NC (throw e : M α) := fun _ _ he => by cases he; exact h
theorem stuck' (m : String) : NC (stuck m : M α) := throw' trivial
theorem raise' (g : Catalogue) : NC (raise g : M α) := throw' trivial

theorem bind' {x : M α} {f : α → M β} (hx : NC x) (hf : ∀ a, NC (f a)) : NC (x >>= f) := by
  intro s e
  rw [run_bind_eq]
  have h := hx s
  revert h
  generalize (ExceptT.run x).run s = q
  obtain ⟨r, t⟩ := q
  cases r with
  | ok a => intro _; exact hf a t e
  | error e' => intro h he; cases he; exact h e rfl

theorem map' {x : M α} {f : α → β} (hx : NC x) : NC (f <$> x) := by
  rw [← bind_pure_comp]; exact bind' hx fun _ => pure' _

theorem mapM' {f : α → M β} (hf : ∀ a, NC (f a)) : ∀ l : List α, NC (l.mapM f)
  | [] => pure' _
  | a :: l => by
      simp only [List.mapM_cons]
      exact bind' (hf a) fun _ => bind' (mapM' hf l) fun _ => pure' _

theorem forIn' {l : List α} {f : α → PUnit → M (ForInStep PUnit)} (hf : ∀ a, NC (f a ⟨⟩)) :
    NC (forIn l ⟨⟩ f) := by
  induction l with
  | nil => exact pure' _
  | cons a l ih =>
      rw [List.forIn_cons]
      refine bind' (hf a) fun r => ?_
      cases r with
      | done b => exact pure' _
      | yield b => exact ih

theorem get' : NC (get : M St) := fun _ _ h => by cases h
theorem set' (t : St) : NC (set t : M PUnit) := fun _ _ h => by cases h
theorem modify' (g : St → St) : NC (modify g : M PUnit) := fun _ _ h => by cases h
theorem getBind {f : St → M α} (hf : ∀ st, NC (f st)) : NC (get >>= f) := bind' get' hf

theorem ofIs {x : M α} (hx : Const.Is x) (h : ∀ s e, ((ExceptT.run x).run s).1 = .error e → NoCtl e) : NC x := h

end NC

macro "ncp" : tactic => `(tactic| repeat' (first
  | exact NC.pure' _
  | exact NC.throw' trivial
  | exact NC.stuck' _
  | exact NC.raise' _
  | exact NC.get'
  | exact NC.set' _
  | exact NC.modify' _
  | refine NC.bind' ?_ (fun _ => ?_)
  | apply NC.map'
  | (apply NC.mapM'; intro _)
  | (apply NC.forIn'; intro _)
  | (unfold stuck)
  | (unfold raise)
  | (dsimp only; done)
  | split
  | (dsimp only)))

/-- `conform` raises only `RangeOverflow` or is stuck (`conform_sig`): no control signal. -/
theorem nc_of_sig {x : M α} (h : ∀ s0, Hoare (· = s0) x (fun _ s => s = s0) (fun e s => s = s0 ∧ CSig e)) :
    NC x := by
  intro s e he
  have := h s s rfl
  revert this he
  generalize (ExceptT.run x).run s = r
  obtain ⟨r, s'⟩ := r
  cases r with
  | ok a => intro he _; simp at he
  | error e' =>
      intro he hc
      simp only [Except.error.injEq] at he
      subst he
      rcases hc.2 with h1 | ⟨m, h1⟩ <;> subst h1 <;> trivial
theorem conform_nc (t : Ty) (v : Val) : NC (conform t v) := nc_of_sig (conform_sig t v)
theorem conformFields_nc (fts : List (String × Ty)) (fvs : List (String × Val)) : NC (conformFields fts fvs) :=
  nc_of_sig (conformFields_sig fts fvs)
theorem conformMember_nc (tag : String) (p : Val) (ms : List (String × Ty)) : NC (conformMember tag p ms) :=
  nc_of_sig (conformMember_sig tag p ms)

set_option maxHeartbeats 2000000 in
theorem evalPrim_nc (op : Prim) (vs : List Val) : NC (evalPrim op vs) := by
  unfold evalPrim
  split <;> (try unfold orderResult) <;> (try unfold grown) <;> ncp

theorem lookup_nc (x : String) : NC (lookup x) := by unfold lookup; ncp
theorem readVar_nc (x : String) : NC (readVar x) := by
  unfold readVar; exact NC.bind' (lookup_nc x) fun _ => by ncp
theorem declare_nc (x : String) (t : Option Ty) (v : Val) : NC (declare x t v) := by unfold declare; ncp
theorem findFn_nc (cx : Ctx) (f : String) : NC (findFn cx f) := by unfold findFn; ncp
theorem checkLive_nc (v : Val) : NC (checkLive v) := by unfold checkLive; ncp
theorem checkFx_nc (cx : Ctx) (f : String) (i : Bool) (c : FnPanics) : NC (checkFx cx f i c) := by
  unfold checkFx; ncp
theorem newHandle_nc : NC newHandle := by unfold newHandle; ncp
theorem checkPos_nc : (t : Ty) → (v : Val) → NC (checkPos t v)
  | t, v => by
    unfold checkPos
    split
    · exact NC.bind' (lookup_nc _) fun _ => by ncp
    · exact checkPos_nc _ _
    · exact NC.pure' _
theorem bindParams_nc (fn : Fn) (vs : List Val) : NC (bindParams fn vs) := by
  unfold bindParams
  refine NC.bind' (NC.forIn' fun _ => ?_) fun _ => NC.pure' _
  dsimp only
  exact NC.bind' (conform_nc _ _) fun _ => NC.bind' (checkPos_nc _ _) fun _ =>
    NC.bind' (declare_nc _ _ _) fun _ => NC.bind' (declare_nc _ _ _) fun _ => NC.pure' _

theorem gateway_nc (cx : Ctx) (g : String) (vs : List Val) : NC (gatewayStep cx g vs) := by
  unfold gatewayStep
  dsimp only
  cases hg : cx.prog.gateways.find? (·.name == g) with
  | none => exact NC.stuck' _
  | some gw =>
      dsimp only
      have rest : NC (do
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
        refine NC.bind' (NC.forIn' fun v => NC.bind' (checkLive_nc v) fun _ => NC.pure' _) fun _ => ?_
        refine NC.getBind fun st => NC.bind' (NC.set' _) fun _ => ?_
        split
        · exact NC.throw' trivial
        · exact newHandle_nc
        · exact conform_nc _ _
        · exact NC.stuck' _
      split
      · exact NC.bind' (NC.stuck' _) fun _ => rest
      · exact rest

theorem attempt_nc {x : M α} {f : Except Signal α → M β} (hx : NC x)
    (hf : ∀ r, (∀ e, r = .error e → NoCtl e) → NC (f r)) : NC (attempt x >>= f) := by
  intro s e
  rw [run_bind_eq, attempt_run]
  dsimp only
  have h := hx s
  revert h
  generalize (ExceptT.run x).run s = q
  obtain ⟨r, t⟩ := q
  intro h
  exact hf r (fun e he => h e he) t e

theorem attempt_any {x : M α} {f : Except Signal α → M β} (hf : ∀ r, NC (f r)) : NC (attempt x >>= f) := by
  intro s e
  rw [run_bind_eq, attempt_run]
  exact hf _ _ e

theorem liftExcept_nc {r : Except Signal α} (h : ∀ e, r = .error e → NoCtl e) : NC (liftExcept r) := by
  intro s e he; cases r with
  | ok _ => cases he
  | error e' => cases he; exact h _ rfl

section
attribute [local irreducible] withScope declare setVal attempt liftExcept lookup readVar releaseId
  checkPos checkModes evalExpr evalArgs evalFields evalCallArgs callFn execBlock execWhile execStmt
  gatewayStep stuck raise findFn bindParams newHandle evalPrim checkLive

/-- A run that ends only normally or in a quiet completion never ends in a jump. -/
theorem nc_of_rq {x : M α} (h : Hoare TT x (fun _ => TT) RelQE) : NC x := by
  intro s e he
  have H := h s trivial
  revert H he
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  cases r with
  | ok a => intro he; cases he
  | error e' =>
      intro he H
      cases he
      rcases H with h | ⟨m, h⟩ | h <;> subst h <;> trivial


/-- Expressions and calls, at every fuel, in every program, never end with a jump. -/
theorem nc (cx : Ctx) : ∀ n,
    (∀ e, NC (evalExpr cx n e)) ∧ (∀ es, NC (evalArgs cx n es)) ∧ (∀ fs, NC (evalFields cx n fs)) ∧
      (∀ fn vs, NC (callFn cx n fn vs))
  | 0 => ⟨fun _ => by unfold evalExpr; exact NC.throw' trivial, fun _ => by unfold evalArgs; exact NC.throw' trivial,
      fun _ => by unfold evalFields; exact NC.throw' trivial, fun _ _ => by unfold callFn; exact NC.throw' trivial⟩
  | n + 1 => by
    obtain ⟨he, ha, hf, hc⟩ := nc cx n
    have hend : ∀ fn res, NC (endPhase cx n fn res) := fun fn res => by
      unfold endPhase
      ncp
      all_goals first | exact declare_nc _ _ _ | exact he _ | exact readVar_nc _
    have hcall : ∀ fn vs, NC (callFn cx (n + 1) fn vs) := by
      intro fn vs
      rw [callFn_eq]
      have inner : NC (callInner cx n fn vs) := by
        unfold callInner
        refine NC.bind' (bindParams_nc _ _) fun _ => ?_
        refine NC.bind' (NC.forIn' fun c => NC.bind' (he c) fun _ => by ncp) fun _ => ?_
        refine attempt_any fun r => ?_
        dsimp only
        split
        · split
          · rw [pure_bind]; exact hend fn none
          · exact NC.bind' (NC.stuck' _) fun _ => hend _ _
        · split
          · refine NC.bind' (conform_nc _ _) fun _ => NC.bind' (checkPos_nc _ _) fun _ => ?_
            rw [pure_bind]; exact hend fn (some _)
          · exact NC.bind' (NC.stuck' _) fun _ => hend _ _
        · exact NC.bind' (NC.stuck' _) fun _ => hend _ _
        · exact NC.bind' (NC.stuck' _) fun _ => hend _ _
        · rename_i e h1 h2 h3
          refine NC.bind' (NC.throw' ?_) fun _ => hend _ _
          cases e
          case ret v => exact (h1 v rfl).elim
          case exit => exact (h2 rfl).elim
          case next => exact (h3 rfl).elim
          all_goals trivial
      dsimp only
      -- the frame: `StackExhausted` is a panic, not a jump
      have enter : NC enterFrame := by
        unfold enterFrame
        refine NC.getBind fun _ => ?_
        split
        · exact NC.raise' _
        · exact NC.bind' (NC.set' _) fun _ => NC.pure' _
      -- the unwind of the `mutable` parameters on a panic (#811) ends in a panic
      have unw : NC (unwindMut cx (callRelease cx n) fn vs (callInner cx n fn vs)) := by
        unfold unwindMut
        split
        · refine attempt_nc inner fun r hr => ?_
          cases r with
          | ok a => exact NC.pure' _
          | error e =>
            cases e with
            | panic q =>
              have hst : ∀ u, Hoare TT (relStepOf cx (callRelease cx n) u) (fun _ => TT) RelQE := fun u => by
                cases u with
                | handle _ => exact releaseId_rq
                | call fn' vs' => exact callRelease_rq cx n fn' vs'
              exact NC.bind' (nc_of_rq lentUnits_rq) fun _ =>
                NC.bind' (nc_of_rq (releaseUnwind_rqG hst)) fun _ => NC.throw' trivial
            | _ => exact NC.throw' (hr _ rfl)
        · exact inner
      have rest : NC (frameCall (unwindMut cx (callRelease cx n) fn vs (callInner cx n fn vs))) := by
        unfold frameCall
        exact NC.bind' enter fun _ =>
          attempt_nc unw fun r hr => NC.bind' (NC.modify' _) fun _ => liftExcept_nc hr
      -- `StackExhausted` releases the lent argument units (#811) and ends in a panic
      have smut : NC (stackMut cx (callRelease cx n) fn vs) := by
        unfold stackMut
        split
        · refine NC.getBind fun _ => ?_
          split
          · have hst : ∀ u, Hoare TT (relStepOf cx (callRelease cx n) u) (fun _ => TT) RelQE := fun u => by
              cases u with
              | handle _ => exact releaseId_rq
              | call fn' vs' => exact callRelease_rq cx n fn' vs'
            exact NC.bind' (nc_of_rq (releaseUnwind_rqG hst)) fun _ => NC.throw' trivial
          · exact NC.pure' _
        · exact NC.pure' _
      split
      · exact NC.bind' (NC.stuck' _) fun _ => NC.bind' smut fun _ => rest
      · exact NC.bind' smut fun _ => rest
    refine ⟨fun e => ?_, fun es => ?_, fun fs => ?_, hcall⟩
    · cases e
      case prim op args =>
        unfold evalExpr
        try dsimp only
        ncp
        all_goals first | exact he _ | exact ha _ | exact evalPrim_nc _ _ | exact hf _ | exact readVar_nc _ | exact findFn_nc _ _ | exact hc _ _ | exact gateway_nc _ _ _ | exact checkFx_nc _ _ _ _
      all_goals (rw [evalExpr]; ncp; all_goals first | exact he _ | exact ha _ | exact hf _ | exact readVar_nc _ | exact findFn_nc _ _ | exact hc _ _ | exact gateway_nc _ _ _ | exact checkFx_nc _ _ _ _)
    · cases es with
      | nil => rw [evalArgs] <;> first | exact NC.pure' _ | exact Nat.succ_ne_zero _
      | cons a as => rw [evalArgs]; exact NC.bind' (he a) fun _ => NC.bind' (ha as) fun _ => NC.pure' _
    · cases fs with
      | nil => rw [evalFields] <;> first | exact NC.pure' _ | exact Nat.succ_ne_zero _
      | cons q fs => rw [evalFields]; exact NC.bind' (he _) fun _ => NC.bind' (hf fs) fun _ => NC.pure' _

end

end Deloan
end Core
