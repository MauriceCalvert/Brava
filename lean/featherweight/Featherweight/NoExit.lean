/-
Featherweight Brava — a block with no `exit` of its own never ends in `exit` (T7, finding #483).

The exact lower bound of the trip-count rule (R-10-INVARIANT-1, `tripLeave` in `Proof.lean`)
needs to know that a counted loop is left only by its exit test: the statements before the test
have no `exit` of this loop (`exitFreeB`: none outside a nested `while`, which catches its own).
Here that syntactic fact becomes a fact of the run: such a block never completes with the `exit`
signal. Expressions never do (a call turns an `exit` of its body into a stuck state), nor does a
`while`; the rest is the structure of the block.
-/
import Featherweight.StmtProof

namespace Core

open Core.Proof

/-- Every state. -/
def TT (_ : St) : Prop := True

/-- An abrupt completion that is not `exit`. -/
def NX (e : Signal) (_ : St) : Prop := e ≠ .exit

theorem nx_stuck {m : String} {s : St} : NX (.stuck m) s := fun h => by cases h
theorem nx_panic {p : Panic} {s : St} : NX (.panic p) s := fun h => by cases h
theorem nx_fatal {s : St} : NX .fatal s := fun h => by cases h
theorem nx_fuel {s : St} : NX .fuel s := fun h => by cases h

theorem stuck_nx {α : Type} {P : St → Prop} {Q : α → St → Prop} {m : String} :
    Hoare P (stuck m : M α) Q NX := Hoare.stuck' fun _ _ => nx_stuck

theorem raise_nx {α : Type} {P : St → Prop} {Q : α → St → Prop} {g : Catalogue} :
    Hoare P (raise g : M α) Q NX := Hoare.raise' fun _ _ => nx_panic

theorem stuckThen_nx {α β : Type} {P : St → Prop} {Q : β → St → Prop} {msg : String} {f : α → M β} :
    Hoare P (stuck msg >>= f) Q NX :=
  Hoare.bind' (R := fun _ _ => False) stuck_nx fun _ _ h => h.elim

theorem raiseThen_nx {α β : Type} {P : St → Prop} {Q : β → St → Prop} {g : Catalogue} {f : α → M β} :
    Hoare P (raise g >>= f) Q NX :=
  Hoare.bind' (R := fun _ _ => False) raise_nx fun _ _ h => h.elim

/-- Anything, with nothing claimed. -/
theorem hoare_triv {α : Type} {P : St → Prop} {x : M α} : Hoare P x (fun _ => TT) (fun _ => TT) := by
  intro s _
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  cases r <;> trivial

theorem lookup_nx {x : String} : Hoare TT (lookup x) (fun _ => TT) NX := by
  unfold lookup
  refine Hoare.bind' Hoare.get' fun st => ?_
  split
  · exact Hoare.pure' fun _ _ => trivial
  · exact stuck_nx

theorem readVar_nx {x : String} : Hoare TT (readVar x) (fun _ => TT) NX := by
  unfold readVar
  refine Hoare.bind' lookup_nx fun b => ?_
  split
  · exact Hoare.pure' fun _ _ => trivial
  · exact stuck_nx

theorem setVal_nx {x : String} {o : Option Val} : Hoare TT (setVal x o) (fun _ => TT) NX := by
  unfold setVal
  exact Hoare.post Hoare.modify' fun _ _ _ => trivial

theorem declare_nx {x : String} {ty : Option Ty} {v : Val} : Hoare TT (declare x ty v) (fun _ => TT) NX := by
  unfold declare
  refine Hoare.bind' Hoare.get' fun st => ?_
  dsimp only
  split
  · exact stuckThen_nx
  · exact Hoare.pre (Hoare.post Hoare.modify' fun _ _ _ => trivial) fun _ _ => trivial

theorem withScope_nx {α : Type} {x : M α} (h : Hoare TT x (fun _ => TT) NX) :
    Hoare TT (withScope x) (fun _ => TT) NX := by
  unfold withScope
  refine Hoare.bind' Hoare.get' fun st => ?_
  refine Hoare.bind' (R := fun r _ => match r with | .ok _ => True | .error e => e ≠ .exit)
    (Hoare.pre (Hoare.attempt' (Q := fun r _ => match r with | .ok _ => True | .error e => e ≠ .exit)
      (Hoare.conseq h (fun _ h => h) (fun _ _ _ => trivial) (fun _ _ h => h))) fun _ _ => trivial) fun r => ?_
  refine Hoare.bind' (R := fun _ _ => match r with | .ok _ => True | .error e => e ≠ .exit)
    (Hoare.intro fun s0 h0 => Hoare.post Hoare.modify' fun _ _ _ => h0) fun _ => ?_
  cases r with
  | ok a => exact Hoare.pure' fun _ _ => trivial
  | error e => exact Hoare.throw' fun _ h => h

theorem evalPrim_nx {op : Prim} {vs : List Val} : Hoare TT (evalPrim op vs) (fun _ => TT) NX := by
  intro s _
  generalize h : (ExceptT.run (evalPrim op vs)).run s = p
  obtain ⟨r, s'⟩ := p
  cases r with
  | ok _ => trivial
  | error e =>
    show e ≠ .exit
    unfold evalPrim at h
    split at h
    all_goals (try simp only [run_pure, run_throw, stuck, raise, orderResult, grown] at h)
    all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise, grown] at h)))
    all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h)))
    all_goals (try (have hf := congrArg Prod.fst h; simp at hf; done))
    all_goals (cases h; exact fun hh => by cases hh)

theorem findFn_nx {cx : Ctx} {f : String} : Hoare TT (findFn cx f) (fun _ => TT) NX := by
  unfold findFn
  split
  · exact Hoare.pure' fun _ h => h
  · exact stuck_nx

theorem checkFx_nx {cx : Ctx} {f : String} {i : Bool} {c : FnPanics} :
    Hoare TT (checkFx cx f i c) (fun _ => TT) NX := by
  unfold checkFx
  split
  · exact Hoare.pure' fun _ h => h
  · exact stuck_nx

theorem checkLive_nx {v : Val} : Hoare TT (checkLive v) (fun _ => TT) NX := by
  unfold checkLive
  split
  · refine Hoare.bind' Hoare.get' fun st => ?_
    split
    · exact Hoare.pure' fun _ _ => trivial
    · exact stuck_nx
  · exact Hoare.pure' fun _ h => h

theorem conform_nx {t : Ty} {v : Val} : Hoare TT (conform t v) (fun _ => TT) NX :=
  Hoare.intro fun s0 _ => Hoare.conseq (conform_sig t v s0) (fun _ h => h) (fun _ _ _ => trivial)
    (fun e _ h => by rcases h.2 with h | ⟨m, h⟩ <;> subst h <;> exact fun hh => by cases hh)

theorem gatewayStep_nx {cx : Ctx} {g : String} {vs : List Val} :
    Hoare TT (gatewayStep cx g vs) (fun _ => TT) NX := by
  unfold gatewayStep
  split
  · rename_i gw _
    split
    · exact stuckThen_nx
    refine Hoare.bind' (Hoare.forIn' fun v _ => Hoare.bind' checkLive_nx fun _ => Hoare.pure' fun _ h => h) fun _ => ?_
    refine Hoare.bind' Hoare.get' fun st => ?_
    refine Hoare.bind' (R := fun _ => TT) (Hoare.post Hoare.set' fun _ _ _ => trivial) fun _ => ?_
    split
    · exact Hoare.throw' fun _ _ => nx_fatal
    · unfold newHandle
      refine Hoare.bind' Hoare.get' fun st' => ?_
      refine Hoare.bind' (R := fun _ => TT) (Hoare.post Hoare.set' fun _ _ _ => trivial) fun _ => ?_
      exact Hoare.pure' fun _ _ => trivial
    · exact conform_nx
    · exact stuck_nx
  · exact stuck_nx

theorem checkPos_nx : ∀ (t : Ty) (v : Val), Hoare TT (checkPos t v) (fun _ => TT) NX
  | .position xs, .int n => by
      rw [checkPos]
      refine Hoare.bind' lookup_nx fun b => ?_
      split
      · split
        · exact Hoare.pure' fun _ h => h
        · exact stuck_nx
      · exact stuck_nx
  | .opt t, .some v => by rw [checkPos]; exact checkPos_nx t v
  | t, v => by
      unfold checkPos
      split
      · refine Hoare.bind' lookup_nx fun b => ?_
        split
        · split
          · exact Hoare.pure' fun _ h => h
          · exact stuck_nx
        · exact stuck_nx
      · exact checkPos_nx _ _
      · exact Hoare.pure' fun _ h => h

theorem checkModes_nx {fn : Fn} {args : List Arg} : Hoare TT (checkModes fn args) (fun _ => TT) NX := by
  unfold checkModes
  dsimp only
  have rest : Hoare TT (do
      forIn (fn.params.zip args) PUnit.unit fun pa _ => do
        match pa.2 with
        | .loan _ => unless pa.1.isMutable do stuck s!"loan to ordinary parameter {pa.1.name}"
        | .value _ => if pa.1.isMutable then stuck s!"value to mutable parameter {pa.1.name}"
        pure (ForInStep.yield PUnit.unit)
      let loans := args.filterMap fun | .loan x => some x | _ => none
      if loans.eraseDups.length != loans.length then stuck "variable loaned twice in one call")
      (fun _ => TT) NX := by
    refine Hoare.bind' (Hoare.forIn' fun pa _ => ?_) fun _ => ?_
    · dsimp only
      split <;> split <;> first
        | exact Hoare.pure' fun _ h => h
        | exact stuckThen_nx
    · dsimp only
      split
      · exact stuck_nx
      · exact Hoare.pure' fun _ h => h
  split
  · exact stuckThen_nx
  · exact rest

theorem releaseId_nx {cx : Ctx} {h : HandleId} : Hoare TT (releaseId cx h) (fun _ => TT) NX :=
  Hoare.releaseId' (fun _ _ _ _ _ => trivial) (fun _ _ _ => nx_fatal) (fun _ _ _ _ => nx_stuck)

theorem releaseUnwind_nx {cx : Ctx} : ∀ {p : Panic} {hs : List HandleId},
    Hoare TT (releaseUnwind (releaseId cx) p hs) (fun _ => TT) NX
  | _, [] => by rw [releaseUnwind]; exact Hoare.pure' fun _ h => h
  | _, _ :: _ => by
      rw [releaseUnwind]
      refine Hoare.bind' releaseId_nx fun q => ?_
      cases q with
      | none => exact releaseUnwind_nx
      | some q => exact releaseUnwind_nx

theorem releaseAll_nx {cx : Ctx} : ∀ {hs : List HandleId}, Hoare TT (releaseAll (releaseId cx) hs) (fun _ => TT) NX
  | [] => by rw [releaseAll]; exact Hoare.pure' fun _ h => h
  | _ :: _ => by
      rw [releaseAll]
      refine Hoare.bind' releaseId_nx fun q => ?_
      cases q with
      | none => exact releaseAll_nx
      | some q => exact Hoare.map' releaseUnwind_nx

theorem moveOne_nx {x : String} : Hoare TT (moveOne x) (fun _ => TT) NX := by
  unfold moveOne
  refine Hoare.bind' lookup_nx fun b => ?_
  split
  · exact setVal_nx
  · exact Hoare.pure' fun _ h => h

theorem moveAll_nx : ∀ {xs : List String}, Hoare TT (moveAll xs) (fun _ => TT) NX
  | [] => by rw [moveAll]; exact Hoare.pure' fun _ h => h
  | _ :: _ => by rw [moveAll]; exact Hoare.bind' moveOne_nx fun _ => moveAll_nx

theorem bindParams_nx {fn : Fn} {vs : List Val} : Hoare TT (bindParams fn vs) (fun _ => TT) NX := by
  unfold bindParams
  refine Hoare.bind' (Hoare.forIn' (I := TT) fun pv _ => ?_) fun _ => Hoare.pure' fun _ h => h
  dsimp only
  refine Hoare.bind' conform_nx fun v' => ?_
  refine Hoare.bind' (checkPos_nx _ v') fun _ => ?_
  refine Hoare.bind' declare_nx fun _ => ?_
  refine Hoare.bind' declare_nx fun _ => ?_
  exact Hoare.pure' fun _ h => h

theorem liftExcept_nx {α : Type} {r : Except Signal α} (h : ∀ e, r = .error e → e ≠ .exit) :
    Hoare TT (liftExcept r) (fun _ => TT) NX := by
  cases r with
  | ok u => exact Hoare.pure' fun _ _ => trivial
  | error e => exact Hoare.throw' fun _ _ => h e rfl

theorem withExit_nx {cx : Ctx} {h : String} {r : Except Signal Unit} (hr : ∀ e, r = .error e → e ≠ .exit) :
    Hoare TT (withExit (releaseId cx) Val.handles h r) (fun _ => TT) NX := by
  rcases withExit_cases (releaseId cx) Val.handles h r with ⟨_, he⟩ | ⟨p, rfl, he⟩ | ⟨_, he⟩ <;> rw [he]
  · exact liftExcept_nx hr
  · unfold withUnwind
    refine Hoare.bind' lookup_nx fun b => ?_
    refine Hoare.bind' releaseUnwind_nx fun p' => ?_
    exact Hoare.throw' fun _ _ => nx_panic
  · unfold withNormal
    refine Hoare.bind' lookup_nx fun b => ?_
    refine Hoare.bind' releaseAll_nx fun q => ?_
    cases q with
    | none => exact liftExcept_nx hr
    | some q =>
      dsimp only
      split
      · refine Hoare.bind' releaseUnwind_nx fun _ => ?_
        exact Hoare.throw' fun _ _ => nx_panic
      · exact Hoare.throw' fun _ _ => nx_panic

theorem releaseUnwind_nxG {step : α → M (Option Panic)} (hst : ∀ u, Hoare TT (step u) (fun _ => TT) NX) :
    ∀ {p : Panic} {us : List α}, Hoare TT (releaseUnwind step p us) (fun _ => TT) NX
  | _, [] => by rw [releaseUnwind]; exact Hoare.pure' fun _ h => h
  | _, _ :: _ => by
      rw [releaseUnwind]
      refine Hoare.bind' (hst _) fun q => ?_
      cases q with
      | none => exact releaseUnwind_nxG hst
      | some q => exact releaseUnwind_nxG hst

theorem releaseAll_nxG {step : α → M (Option Panic)} (hst : ∀ u, Hoare TT (step u) (fun _ => TT) NX) :
    ∀ {us : List α}, Hoare TT (releaseAll step us) (fun _ => TT) NX
  | [] => by rw [releaseAll]; exact Hoare.pure' fun _ h => h
  | _ :: _ => by
      rw [releaseAll]
      refine Hoare.bind' (hst _) fun q => ?_
      cases q with
      | none => exact releaseAll_nxG hst
      | some q => exact Hoare.map' (releaseUnwind_nxG hst)

theorem withExit_nxG {step : α → M (Option Panic)} (hst : ∀ u, Hoare TT (step u) (fun _ => TT) NX)
    {units : Val → List α} {h : String} {r : Except Signal Unit} (hr : ∀ e, r = .error e → e ≠ .exit) :
    Hoare TT (withExit step units h r) (fun _ => TT) NX := by
  rcases withExit_cases step units h r with ⟨_, he⟩ | ⟨p, rfl, he⟩ | ⟨_, he⟩ <;> rw [he]
  · exact liftExcept_nx hr
  · unfold withUnwind
    refine Hoare.bind' lookup_nx fun b => ?_
    refine Hoare.bind' (releaseUnwind_nxG hst) fun p' => ?_
    exact Hoare.throw' fun _ _ => nx_panic
  · unfold withNormal
    refine Hoare.bind' lookup_nx fun b => ?_
    refine Hoare.bind' (releaseAll_nxG hst) fun q => ?_
    cases q with
    | none => exact liftExcept_nx hr
    | some q =>
      dsimp only
      split
      · refine Hoare.bind' (releaseUnwind_nxG hst) fun _ => ?_
        exact Hoare.throw' fun _ _ => nx_panic
      · exact Hoare.throw' fun _ _ => nx_panic

theorem bindRelease_nx {fn : Fn} {vs : List Val} : Hoare TT (bindRelease fn vs) (fun _ => TT) NX := by
  unfold bindRelease
  refine Hoare.bind' (Hoare.forIn' (I := TT) fun pv _ => ?_) fun _ => Hoare.pure' fun _ h => h
  dsimp only
  refine Hoare.bind' declare_nx fun _ => ?_
  exact Hoare.pure' fun _ h => h

theorem lentUnits_nx {prog : Program} {ps : List (Param × Val)} : Hoare TT (lentUnits prog ps) (fun _ => TT) NX := by
  unfold lentUnits
  exact Hoare.bind' Hoare.get' fun _ => Hoare.pure' fun _ _ => trivial

theorem liveOwnedUnits_nx {prog : Program} : ∀ {qs : List Param},
    Hoare TT (liveOwnedUnits prog qs) (fun _ => TT) NX
  | [] => by rw [liveOwnedUnits]; exact Hoare.pure' fun _ h => h
  | _ :: _ => by
      rw [liveOwnedUnits]
      exact Hoare.bind' lookup_nx fun _ => Hoare.bind' liveOwnedUnits_nx fun _ => Hoare.pure' fun _ h => h

theorem mergeAll_nx {a b : String} {resolve : Val → Val → Val → M Val} {step : RelUnit → M (Option Panic)}
    {units : Val → List RelUnit} (hr : ∀ k va vb, Hoare TT (resolve k va vb) (fun _ => TT) NX)
    (hst : ∀ u, Hoare TT (step u) (fun _ => TT) NX) :
    ∀ es, Hoare TT (mergeAll a b resolve step units es) (fun _ => TT) NX
  | [] => by rw [mergeAll]; exact Hoare.pure' fun _ h => h
  | (k, vb) :: es => by
      rw [mergeAll]
      refine Hoare.bind' ?_ fun _ => mergeAll_nx hr hst es
      unfold mergeOne
      refine Hoare.bind' lookup_nx fun _ => ?_
      split
      · split
        · exact Hoare.bind' evalPrim_nx fun _ => Hoare.bind' setVal_nx fun _ => setVal_nx
        · exact Hoare.bind' (hr _ _ _) fun _ => Hoare.bind' setVal_nx fun _ => Hoare.bind' setVal_nx fun _ =>
            Hoare.bind' (releaseAll_nxG hst) fun q => by
              cases q with
              | none => exact Hoare.pure' fun _ h => h
              | some p => exact Hoare.throw' fun _ _ => nx_panic
      · exact stuck_nx

/-- A release call never ends in `exit`: its body's `exit` is stuck. -/
theorem callRelease_nx (cx : Ctx) : ∀ n fn vs, Hoare TT (callRelease cx n fn vs) (fun _ => TT) NX
  | 0, _, _ => by rw [callRelease]; exact Hoare.throw' fun _ _ => nx_fuel
  | n + 1, fn, vs => by
      have hst : ∀ u, Hoare TT (relStepOf cx (callRelease cx n) u) (fun _ => TT) NX := fun u => by
        cases u with
        | handle _ => exact releaseId_nx
        | call fn' vs' => exact callRelease_nx cx n fn' vs'
      rw [callRelease]
      split
      · exact stuckThen_nx
      refine Hoare.bind' (Hoare.post Hoare.get' fun _ _ _ => trivial) fun st => ?_
      split
      · exact Hoare.map' (releaseUnwind_nxG hst)
      refine Hoare.frameCall' (fun s0 _ _ => ?_) (fun _ _ _ => nx_panic)
      refine Hoare.conseq (P := TT) (Q := fun _ => TT) (E := NX) ?_ (fun _ _ => trivial)
        (fun _ _ _ => trivial) (fun _ _ h => h)
      refine Hoare.bind' bindRelease_nx fun _ => ?_
      refine Hoare.bind' (R := fun _ => TT) (Hoare.attempt' (Q := fun _ => TT)
        (hoare_triv (x := execBlock cx n fn.body))) fun rb => ?_
      cases rb with
      | ok u =>
        dsimp only
        refine Hoare.bind' (Hoare.forIn' (I := TT) fun q _ => ?_) fun _ => Hoare.pure' fun _ h => h
        refine Hoare.bind' lookup_nx fun b => ?_
        split
        · exact stuckThen_nx
        · exact Hoare.pure' fun _ h => h
      | error e =>
        cases e with
        | panic p =>
          dsimp only
          refine Hoare.bind' liveOwnedUnits_nx fun us => ?_
          exact Hoare.map' (releaseUnwind_nxG hst)
        | ret v => exact stuck_nx
        | exit => exact stuck_nx
        | next => exact stuck_nx
        | fatal => exact Hoare.throw' fun _ _ => nx_fatal
        | stuck m => exact Hoare.throw' fun _ _ => nx_stuck
        | fuel => exact Hoare.throw' fun _ _ => nx_fuel

theorem relStep_nx (cx : Ctx) (n : Nat) : ∀ u, Hoare TT (relStepOf cx (callRelease cx n) u) (fun _ => TT) NX
  | .handle _ => releaseId_nx
  | .call fn vs => callRelease_nx cx n fn vs

/-! ## Expressions and calls -/

/-- Expressions and calls of fuel `n` never end in `exit`. -/
structure NXAt (cx : Ctx) (n : Nat) : Prop where
  expr : ∀ e, Hoare TT (evalExpr cx n e) (fun _ => TT) NX
  args : ∀ es, Hoare TT (evalArgs cx n es) (fun _ => TT) NX
  fields : ∀ fs, Hoare TT (evalFields cx n fs) (fun _ => TT) NX
  callArgs : ∀ as, Hoare TT (evalCallArgs cx n as) (fun _ => TT) NX
  call : ∀ fn vs, Hoare TT (callFn cx n fn vs) (fun _ => TT) NX
  loop : ∀ c invs body, Hoare TT (execWhile cx n c invs body) (fun _ => TT) NX

theorem fuel_nx {α : Type} {Q : α → St → Prop} : Hoare TT (throw .fuel : M α) Q NX :=
  Hoare.throw' fun _ _ => nx_fuel

theorem nxAt_zero (cx : Ctx) : NXAt cx 0 where
  expr _ := by rw [evalExpr]; exact fuel_nx
  args _ := by rw [evalArgs]; exact fuel_nx
  fields _ := by rw [evalFields]; exact fuel_nx
  callArgs _ := by rw [evalCallArgs]; exact fuel_nx
  call _ _ := by rw [callFn]; exact fuel_nx
  loop _ _ _ := by rw [execWhile]; exact fuel_nx

section succ
variable {cx : Ctx} {n : Nat} (ih : NXAt cx n)
include ih

theorem nx_args_succ : ∀ es, Hoare TT (evalArgs cx (n + 1) es) (fun _ => TT) NX
  | [] => by simp only [evalArgs]; exact Hoare.pure' fun _ h => h
  | a :: as => by
      rw [evalArgs]
      exact Hoare.bind' (ih.expr a) fun v => Hoare.bind' (ih.args as) fun vs => Hoare.pure' fun _ h => h

theorem nx_fields_succ : ∀ fs, Hoare TT (evalFields cx (n + 1) fs) (fun _ => TT) NX
  | [] => by simp only [evalFields]; exact Hoare.pure' fun _ h => h
  | (f, e) :: fs => by
      rw [evalFields]
      exact Hoare.bind' (ih.expr e) fun v => Hoare.bind' (ih.fields fs) fun _ => Hoare.pure' fun _ h => h

theorem nx_callArgs_succ : ∀ as, Hoare TT (evalCallArgs cx (n + 1) as) (fun _ => TT) NX
  | [] => by simp only [evalCallArgs]; exact Hoare.pure' fun _ h => h
  | a :: as => by
      simp only [evalCallArgs]
      have rest : ∀ v, Hoare TT (do let r ← evalCallArgs cx n as; pure (v :: r)) (fun _ => TT) NX :=
        fun v => Hoare.bind' (ih.callArgs as) fun _ => Hoare.pure' fun _ h => h
      cases a with
      | value e => exact Hoare.bind' (ih.expr e) rest
      | loan x => exact Hoare.bind' readVar_nx rest

theorem nx_expr_succ : ∀ e, Hoare TT (evalExpr cx (n + 1) e) (fun _ => TT) NX := by
  intro e
  cases e with
  | val v =>
      have : evalExpr cx (n + 1) (.val v) =
          (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
      rw [this]
      split
      · exact Hoare.pure' fun _ h => h
      · exact raise_nx
  | var x => rw [evalExpr]; exact readVar_nx
  | prim op args =>
      by_cases hab : (op = .and ∨ op = .or) ∧ args.length = 2
      · obtain ⟨hop, hl⟩ := hab
        match args, hl with
        | [a, b], _ =>
          rcases hop with rfl | rfl <;> (rw [evalExpr]) <;>
            refine Hoare.bind' (ih.expr a) fun v => ?_ <;>
            split <;> first
              | exact Hoare.pure' fun _ h => h
              | exact ih.expr b
              | exact stuck_nx
      · rw [evalExpr_prim_gen hab]
        exact Hoare.bind' (ih.args args) fun vs => evalPrim_nx
  | record name fs =>
      rw [evalExpr]
      exact Hoare.bind' (ih.fields fs) fun fvs => Hoare.pure' fun _ h => h
  | field r f =>
      rw [evalExpr]
      refine Hoare.bind' (ih.expr r) fun v => ?_
      split
      · split
        · exact Hoare.pure' fun _ h => h
        · exact stuck_nx
      · exact stuck_nx
  | inject t p =>
      rw [evalExpr]
      exact Hoare.bind' (ih.expr p) fun v => Hoare.pure' fun _ h => h
  | call f args =>
      rw [evalExpr]
      refine Hoare.bind' findFn_nx fun fn => ?_
      have rest : Hoare TT (do
          let (r, _) ← callFn cx n fn (← evalArgs cx n args)
          match r with
          | some v => pure v
          | none => stuck s!"{f} returns no value") (fun _ => TT) NX := by
        refine Hoare.bind' (ih.args args) fun vs => ?_
        refine Hoare.bind' (ih.call fn vs) fun rp => ?_
        obtain ⟨r, fin⟩ := rp
        cases r with
        | some w => exact Hoare.pure' fun _ h => h
        | none => exact stuck_nx
      split
      · exact stuckThen_nx
      · exact rest
  | callValue fe args i c =>
      rw [evalExpr]
      refine Hoare.bind' (ih.expr fe) fun v => ?_
      split
      · refine Hoare.bind' checkFx_nx fun _ => ?_
        refine Hoare.bind' findFn_nx fun fn => ?_
        refine Hoare.bind' (ih.args args) fun vs => ?_
        refine Hoare.bind' (ih.call fn _) fun rp => ?_
        obtain ⟨r, fin⟩ := rp
        cases r with
        | some w => exact Hoare.pure' fun _ h => h
        | none => exact stuck_nx
      · exact stuck_nx
  | gateway g args =>
      rw [evalExpr]
      exact Hoare.bind' (ih.args args) fun vs => gatewayStep_nx
  | «opaque» ty args w t o c sc i cv => rw [evalExpr_opaque]; exact stuck_nx

/-- `require` / `ensure` / invariant checks. -/
theorem nx_checks (cs : List Expr) :
    Hoare TT (forIn cs PUnit.unit fun c _ => do
      match ← evalExpr cx n c with
      | .bool true => pure ()
      | .bool false => raise .assertError
      | _ => stuck "require is not Boolean"
      pure (ForInStep.yield PUnit.unit)) (fun _ => TT) NX := by
  refine Hoare.forIn' fun c _ => Hoare.bind' (ih.expr c) fun v => ?_
  split
  · exact Hoare.pure' fun _ h => h
  · exact raiseThen_nx
  · exact stuckThen_nx

theorem nx_loop_succ : ∀ c invs body, Hoare TT (execWhile cx (n + 1) c invs body) (fun _ => TT) NX := by
  intro c invs body
  rw [execWhile]
  refine Hoare.bind' (Hoare.forIn' fun inv _ => ?_) fun _ => ?_
  · refine Hoare.bind' (ih.expr inv) fun v => ?_
    split
    · exact Hoare.pure' fun _ h => h
    · exact raiseThen_nx
    · exact stuckThen_nx
  · refine Hoare.bind' (ih.expr c) fun v => ?_
    split
    · exact Hoare.pure' fun _ h => h
    · refine Hoare.bind' (R := fun _ => TT) (Hoare.attempt' (Q := fun _ => TT)
        (hoare_triv (x := withScope (execBlock cx n body)))) fun r => ?_
      rcases r with e | u
      · cases e with
        | next => exact ih.loop c invs body
        | exit => exact Hoare.pure' fun _ h => h
        | panic p => exact Hoare.throw' fun _ _ => nx_panic
        | ret v => exact Hoare.throw' fun _ _ => fun h => by cases h
        | fatal => exact Hoare.throw' fun _ _ => nx_fatal
        | stuck m => exact Hoare.throw' fun _ _ => nx_stuck
        | fuel => exact Hoare.throw' fun _ _ => nx_fuel
      · exact ih.loop c invs body
    · exact stuck_nx

theorem nx_call_succ : ∀ fn vs, Hoare TT (callFn cx (n + 1) fn vs) (fun _ => TT) NX := by
  intro fn vs
  rw [callFn]
  split
  · exact stuckThen_nx
  -- `StackExhausted` releases the lent argument units (#811) and ends in a panic
  refine Hoare.bind' (Hoare.stackMut' fun _ => Hoare.pre (Hoare.bind' (releaseUnwind_nxG fun u => by
      cases u with
      | handle _ => exact releaseId_nx
      | call fn' vs' => exact callRelease_nx cx n fn' vs') fun _ => Hoare.throw' fun _ _ => nx_panic)
    fun _ _ => trivial) fun _ => ?_
  refine Hoare.frameCall' (fun s0 _ _ => ?_) (fun _ _ _ => nx_panic)
  refine Hoare.conseq (P := TT) (Q := fun _ => TT) (E := NX) ?_ (fun _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ h => h)
  -- the unwind of the `mutable` parameters on a panic (#811) ends in a panic
  refine Hoare.unwindMut' ?_ fun _ => Hoare.pre (Hoare.bind' lentUnits_nx fun _ =>
    Hoare.bind' (releaseUnwind_nxG fun u => by
      cases u with
      | handle _ => exact releaseId_nx
      | call fn' vs' => exact callRelease_nx cx n fn' vs') fun _ => Hoare.throw' fun _ _ => nx_panic)
    fun _ _ => trivial
  refine Hoare.bind' bindParams_nx fun _ => ?_
  refine Hoare.bind' (Hoare.forIn' fun c _ => ?_) fun _ => ?_
  · refine Hoare.bind' (ih.expr c) fun v => ?_
    split
    · exact Hoare.pure' fun _ h => h
    · exact raiseThen_nx
    · exact stuckThen_nx
  refine Hoare.bind' (R := fun _ => TT) (Hoare.attempt' (Q := fun _ => TT)
    (hoare_triv (x := execBlock cx n fn.body))) fun rb => ?_
  dsimp only
  have tail : ∀ (res : Option Val), Hoare TT (do
      if let some v := res then declare "result" none v
      forIn fn.ensure PUnit.unit fun c _ => do
        match ← evalExpr cx n c with
        | .bool true => pure ()
        | .bool false => raise .assertError
        | _ => stuck "ensure is not Boolean"
        pure (ForInStep.yield PUnit.unit)
      let finals ← (fn.params.filter (·.isMutable)).mapM (readVar ·.name)
      pure (res, finals)) (fun _ => TT) NX := by
    intro res
    have rest : Hoare TT (do
        forIn fn.ensure PUnit.unit fun c _ => do
          match ← evalExpr cx n c with
          | .bool true => pure ()
          | .bool false => raise .assertError
          | _ => stuck "ensure is not Boolean"
          pure (ForInStep.yield PUnit.unit)
        let finals ← (fn.params.filter (·.isMutable)).mapM (readVar ·.name)
        pure (res, finals)) (fun _ => TT) NX := by
      refine Hoare.bind' (Hoare.forIn' fun c _ => ?_) fun _ => ?_
      · refine Hoare.bind' (ih.expr c) fun v => ?_
        split
        · exact Hoare.pure' fun _ h => h
        · exact raiseThen_nx
        · exact stuckThen_nx
      refine Hoare.bind' (Hoare.post (Hoare.mapM' (I := TT) (R := fun _ => True) fun p _ =>
        Hoare.post readVar_nx fun _ _ h => ⟨h, trivial⟩) fun _ _ h => h.1) fun finals => ?_
      exact Hoare.pure' fun _ h => h
    split
    · exact Hoare.bind' declare_nx fun _ => rest
    · exact rest
  cases rb with
  | error e =>
    cases e with
    | ret v =>
        dsimp only
        split
        · refine Hoare.bind' conform_nx fun v' => ?_
          refine Hoare.bind' (checkPos_nx _ v') fun _ => ?_
          exact Hoare.bind' (Hoare.pure' fun _ h => h) tail
        · exact stuckThen_nx
    | exit | next => exact stuckThen_nx
    | panic p => exact Hoare.bind' (Hoare.throw' fun _ _ => nx_panic) tail
    | fatal => exact Hoare.bind' (Hoare.throw' fun _ _ => nx_fatal) tail
    | stuck m => exact Hoare.bind' (Hoare.throw' fun _ _ => nx_stuck) tail
    | fuel => exact Hoare.bind' (Hoare.throw' fun _ _ => nx_fuel) tail
  | ok u =>
    dsimp only
    split
    · exact Hoare.bind' (Hoare.pure' fun _ h => h) tail
    · exact stuckThen_nx

end succ

theorem nxAt_succ {cx : Ctx} {n : Nat} (ih : NXAt cx n) : NXAt cx (n + 1) where
  expr := nx_expr_succ ih
  args := nx_args_succ ih
  fields := nx_fields_succ ih
  callArgs := nx_callArgs_succ ih
  call := nx_call_succ ih
  loop := nx_loop_succ ih

theorem nxAt (cx : Ctx) : ∀ n, NXAt cx n
  | 0 => nxAt_zero cx
  | n + 1 => nxAt_succ (nxAt cx n)

/-! ## Statements -/

theorem exitFreeArms_mem : ∀ {arms : List (Pat × List Stmt)} {p : Pat} {b : List Stmt},
    exitFreeArms arms = true → (p, b) ∈ arms → exitFreeB b = true
  | [], _, _, _, h => by cases h
  | (q, c) :: as, p, b, hx, hm => by
      simp only [exitFreeArms, Bool.and_eq_true] at hx
      rcases List.mem_cons.mp hm with h | h
      · cases h; exact hx.1
      · exact exitFreeArms_mem hx.2 h

theorem exitFreeH_mem : ∀ {hs : List (Catch × String × List Stmt)} {c : Catch} {x : String} {b : List Stmt},
    exitFreeH hs = true → (c, x, b) ∈ hs → exitFreeB b = true
  | [], _, _, _, _, h => by cases h
  | (c', y, d) :: hs, c, x, b, hx, hm => by
      simp only [exitFreeH, Bool.and_eq_true] at hx
      rcases List.mem_cons.mp hm with h | h
      · cases h; exact hx.1
      · exact exitFreeH_mem hx.2 h

mutual
theorem nx_stmt (cx : Ctx) : ∀ (n : Nat) (st : Stmt), stmtExitFree st = true →
    Hoare TT (execStmt cx n st) (fun _ => TT) NX
  | 0, _, _ => by rw [execStmt]; exact fuel_nx
  | n + 1, st, hx => by
    have ih := nxAt cx n
    cases st with
    | decl x t e =>
        rw [execStmt]
        exact Hoare.bind' (ih.expr e) fun _ => Hoare.bind' conform_nx fun v =>
          Hoare.bind' (checkPos_nx t v) fun _ => declare_nx
    | assign x e =>
        rw [execStmt]
        refine Hoare.bind' lookup_nx fun b => ?_
        dsimp only
        split
        · rename_i t _
          split
          · exact stuckThen_nx
          · exact Hoare.bind' (ih.expr e) fun _ => Hoare.bind' conform_nx fun v =>
              Hoare.bind' (checkPos_nx t v) fun _ => setVal_nx
        · exact stuck_nx
    | loanCall f args =>
        rw [execStmt]
        refine Hoare.bind' findFn_nx fun fn => ?_
        refine Hoare.bind' checkModes_nx fun _ => ?_
        refine Hoare.bind' (ih.callArgs args) fun vs => ?_
        dsimp only
        refine Hoare.bind' (Hoare.attempt' (Q := fun r _ => match r with
            | .ok _ => True | .error e => e ≠ .exit)
          (Hoare.conseq (ih.call fn vs) (fun _ h => h) (fun _ _ _ => trivial) (fun _ _ h => h))) fun r => ?_
        cases r with
        | ok p =>
            obtain ⟨res, finals⟩ := p
            dsimp only
            refine Hoare.bind' (Hoare.pre (Hoare.forIn' (I := TT) fun xv _ => ?_) fun _ _ => trivial)
              fun _ => Hoare.pure' fun _ h => h
            refine Hoare.bind' lookup_nx fun b => ?_
            split
            · exact Hoare.bind' conform_nx fun _ => Hoare.bind' setVal_nx fun _ => Hoare.pure' fun _ h => h
            · exact stuckThen_nx
        | error e =>
            dsimp only
            cases e with
            | panic p =>
                refine Hoare.bind' (Hoare.pre (Hoare.forIn' (I := TT) fun x _ =>
                  Hoare.bind' setVal_nx fun _ => Hoare.pure' fun _ h => h) fun _ _ => trivial) fun _ => ?_
                exact Hoare.throw' fun _ _ => nx_panic
            | _ => exact Hoare.throw' fun _ h => h
    | cond c t f =>
        simp only [stmtExitFree, Bool.and_eq_true] at hx
        rw [execStmt]
        refine Hoare.bind' (ih.expr c) fun v => ?_
        split
        · exact withScope_nx (nx_block cx n t hx.1)
        · exact withScope_nx (nx_block cx n f hx.2)
        · exact stuck_nx
    | case scr arms =>
        simp only [stmtExitFree] at hx
        rw [execStmt]
        refine Hoare.bind' (ih.expr scr) fun v => ?_
        split
        · rename_i bound body hfs
          obtain ⟨⟨p, b⟩, hm, hp⟩ := List.exists_of_findSome?_eq_some hfs
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
          obtain ⟨_, _, _, rfl⟩ := hp
          have hb := exitFreeArms_mem hx hm
          refine withScope_nx ?_
          dsimp only
          split
          · exact Hoare.bind' declare_nx fun _ => nx_block cx n _ hb
          · exact nx_block cx n _ hb
        · exact stuck_nx
    | «while» c invs body => rw [execStmt]; exact ih.loop c invs body
    | exit => simp [stmtExitFree] at hx
    | next => rw [execStmt]; exact Hoare.throw' fun _ _ => fun h => by cases h
    | ret e =>
        rw [execStmt]
        exact Hoare.bind' (ih.expr e) fun v => Hoare.throw' fun _ _ => fun h => by cases h
    | panic e r site =>
        rw [execStmt]
        unfold payloadAt
        exact Hoare.bind' (ih.expr e) fun v => by
          rcases payloadSig_cases r v with hp | ⟨m, hp⟩ | ⟨_, hp⟩ <;> rw [hp]
          · exact Hoare.throw' fun _ _ => nx_panic
          · exact Hoare.throw' fun _ _ => fun h => by cases h
          · exact Hoare.throw' fun _ _ => nx_panic
    | raise g =>
        rw [execStmt]; unfold raise
        exact Hoare.throw' fun _ _ => fun h => by cases h
    | «try» body handlers =>
        simp only [stmtExitFree, Bool.and_eq_true] at hx
        rw [execStmt]
        refine Hoare.bind' (Hoare.attempt' (Q := fun r _ => match r with
            | .ok _ => True | .error e => e ≠ .exit)
          (Hoare.conseq (withScope_nx (nx_block cx n body hx.1)) (fun _ h => h) (fun _ _ _ => trivial)
            (fun _ _ h => h))) fun r => ?_
        cases r with
        | ok u => exact Hoare.pure' fun _ _ => trivial
        | error e =>
            cases e with
            | panic p =>
                dsimp only
                split
                · rename_i c x hbody hfh
                  have hm := findHandler_mem hfh
                  exact Hoare.pre (withScope_nx (Hoare.bind' declare_nx fun _ =>
                    nx_block cx n _ (exitFreeH_mem hx.2 hm))) fun _ _ => trivial
                · exact Hoare.throw' fun _ _ => nx_panic
            | _ => exact Hoare.throw' fun _ h => h
    | «with» h t e body =>
        simp only [stmtExitFree] at hx
        rw [execStmt]
        refine Hoare.bind' (ih.expr e) fun v0 => ?_
        refine Hoare.bind' conform_nx fun v => ?_
        refine Hoare.bind' moveAll_nx fun _ => ?_
        refine withScope_nx ?_
        refine Hoare.bind' declare_nx fun _ => ?_
        refine Hoare.bind' (Hoare.attempt' (Q := fun r _ => ∀ e, r = .error e → e ≠ .exit)
          (Hoare.conseq (nx_block cx n body hx) (fun _ h => h) (fun _ _ _ _ he => by cases he)
            (fun _ _ h _ he => by cases he; exact h))) fun r => ?_
        exact Hoare.intro fun s0 h0 => Hoare.pre (withExit_nxG (relStep_nx cx n) h0) fun _ _ => trivial
    | move dst src =>
        rw [execStmt]
        refine Hoare.bind' lookup_nx fun b => ?_
        split
        · exact Hoare.bind' declare_nx fun _ => setVal_nx
        · exact stuck_nx
    | release h =>
        rw [execStmt]
        refine Hoare.bind' lookup_nx fun b => ?_
        split
        · dsimp only
          split
          · exact Hoare.bind' (releaseAll_nxG (relStep_nx cx n)) fun q => Hoare.bind' setVal_nx fun _ => by
              cases q with
              | none => exact Hoare.pure' fun _ h => h
              | some p => exact Hoare.throw' fun _ _ => nx_panic
          · exact stuckThen_nx
        · exact stuck_nx
    | mapRelease m k =>
        rw [execStmt]
        refine Hoare.bind' (ih.expr k) fun _ => Hoare.bind' lookup_nx fun b => ?_
        split
        · split
          · exact Hoare.pure' fun _ h => h
          · exact Hoare.bind' setVal_nx fun _ => Hoare.bind' (releaseAll_nxG (relStep_nx cx n)) fun q => by
              cases q with
              | none => exact Hoare.pure' fun _ h => h
              | some p => exact Hoare.throw' fun _ _ => nx_panic
        · exact stuck_nx
    | mapClear m =>
        rw [execStmt]
        refine Hoare.bind' lookup_nx fun b => ?_
        split
        · exact Hoare.bind' setVal_nx fun _ => Hoare.bind' (releaseAll_nxG (relStep_nx cx n)) fun q => by
            cases q with
            | none => exact Hoare.pure' fun _ h => h
            | some p => exact Hoare.throw' fun _ _ => nx_panic
        · exact stuck_nx
    | mapPut m k x =>
        rw [execStmt]
        refine Hoare.bind' (ih.expr k) fun _ => Hoare.bind' lookup_nx fun b => ?_
        split
        · split
          rotate_left
          · exact stuck_nx
          refine Hoare.bind' conform_nx fun _ => Hoare.bind' lookup_nx fun bx => ?_
          split
          · split
            · exact Hoare.bind' evalPrim_nx fun _ => Hoare.bind' setVal_nx fun _ => setVal_nx
            · exact Hoare.bind' setVal_nx fun _ =>
                Hoare.bind' setVal_nx fun _ => Hoare.bind' (releaseAll_nxG (relStep_nx cx n)) fun q => by
                  cases q with
                  | none => exact Hoare.pure' fun _ h => h
                  | some p => exact Hoare.throw' fun _ _ => nx_panic
          · exact stuck_nx
        · exact stuck_nx
    | mapMerge a b f =>
        rw [execStmt]
        refine Hoare.bind' lookup_nx fun _ => ?_
        split
        · refine Hoare.bind' lookup_nx fun _ => ?_
          split
          · refine Hoare.bind' findFn_nx fun fn => ?_
            have tail : ∀ es, Hoare TT (do
                mergeAll a b (fun k va vb => do
                    let (r, _) ← callFn cx n fn [k, va, vb]
                    match r with
                    | some v => pure v
                    | none => stuck s!"{f} returns no value")
                  (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) es
                setVal b none) (fun _ => TT) NX := fun es =>
              Hoare.bind' (mergeAll_nx (fun _ _ _ => Hoare.bind' (ih.call _ _) fun rp => by
                  obtain ⟨r, _⟩ := rp
                  cases r with
                  | some w => exact Hoare.pure' fun _ h => h
                  | none => exact stuck_nx) (relStep_nx cx n) es) fun _ => setVal_nx
            dsimp only
            split
            · exact Hoare.bind' stuck_nx fun _ => tail _
            · exact tail _
          · exact stuck_nx
        · exact stuck_nx
    | withMatch src x success error failure =>
        simp only [stmtExitFree, Bool.and_eq_true] at hx
        rw [execStmt]
        refine Hoare.bind' lookup_nx fun b => ?_
        split
        · split
          · split
            · refine Hoare.bind' setVal_nx fun _ => ?_
              split
              · refine withScope_nx (Hoare.bind' declare_nx fun _ => ?_)
                refine Hoare.bind' (Hoare.attempt' (Q := fun r _ => ∀ e, r = .error e → e ≠ .exit)
                  (Hoare.conseq (nx_block cx n success hx.1) (fun _ h => h) (fun _ _ _ _ he => by cases he)
                    (fun _ _ h _ he => by cases he; exact h))) fun r => ?_
                exact Hoare.intro fun s0 h0 => Hoare.pre (withExit_nxG (relStep_nx cx n) h0) fun _ _ => trivial
              · refine withScope_nx ?_
                split
                · exact Hoare.bind' declare_nx fun _ => nx_block cx n failure hx.2
                · exact nx_block cx n failure hx.2
                · exact Hoare.bind' stuck_nx fun _ => nx_block cx n failure hx.2
            · exact stuck_nx
          · exact stuck_nx
        · exact stuck_nx
    | mapTake x m k body =>
        simp only [stmtExitFree] at hx
        rw [execStmt]
        refine Hoare.bind' (ih.expr k) fun _ => Hoare.bind' lookup_nx fun b => ?_
        split
        · split
          · split
            · refine Hoare.bind' setVal_nx fun _ => ?_
              refine withScope_nx ?_
              refine Hoare.bind' declare_nx fun _ => ?_
              refine Hoare.bind' (Hoare.attempt' (Q := fun r _ => ∀ e, r = .error e → e ≠ .exit)
                (Hoare.conseq (nx_block cx n body hx) (fun _ h => h) (fun _ _ _ _ he => by cases he)
                  (fun _ _ h _ he => by cases he; exact h))) fun r => ?_
              exact Hoare.intro fun s0 h0 => Hoare.pre (withExit_nxG (relStep_nx cx n) h0) fun _ _ => trivial
            · refine withScope_nx ?_
              refine Hoare.bind' declare_nx fun _ => ?_
              refine Hoare.bind' (Hoare.attempt' (Q := fun r _ => ∀ e, r = .error e → e ≠ .exit)
                (Hoare.conseq (nx_block cx n body hx) (fun _ h => h) (fun _ _ _ _ he => by cases he)
                  (fun _ _ h _ he => by cases he; exact h))) fun r => ?_
              exact Hoare.intro fun s0 h0 => Hoare.pre (withExit_nxG (relStep_nx cx n) h0) fun _ _ => trivial
          · exact stuck_nx
        · exact stuck_nx
    | «opaque» es as w => rw [execStmt]; exact stuck_nx
    | opaqueBlock b => rw [execStmt]; exact stuck_nx

theorem nx_block (cx : Ctx) : ∀ (n : Nat) (b : List Stmt), exitFreeB b = true →
    Hoare TT (execBlock cx n b) (fun _ => TT) NX
  | 0, _, _ => by rw [execBlock]; exact fuel_nx
  | n + 1, [], _ => by simp only [execBlock]; exact Hoare.pure' fun _ h => h
  | n + 1, s :: ss, hx => by
      simp only [exitFreeB, Bool.and_eq_true] at hx
      rw [execBlock]
      exact Hoare.bind' (nx_stmt cx n s hx.1) fun _ => nx_block cx n ss hx.2
end

/-- **A block with no `exit` of its own never ends in `exit`.** -/
theorem block_not_exit {cx : Ctx} {n : Nat} {b : List Stmt} (hx : exitFreeB b = true) {s s' : St}
    (h : (ExceptT.run (execBlock cx n b)).run s = (.error .exit, s')) : False := by
  have := nx_block cx n b hx s trivial
  rw [h] at this
  exact this rfl

/-! ## Release steps complete quietly (T7, LEAN-RELEASE-BODY)

A release step answers with an optional panic; the only completions it throws end the run: a
ForeignFault, a stuck state or the fuel. A release call catches its body's panic (it is the
answer), and its body's `return`, `exit` and `next` are stuck. -/

/-- A completion that ends the run: neither a panic nor a jump. -/
def RelQuiet (e : Signal) : Prop := e = .fatal ∨ (∃ m, e = .stuck m) ∨ e = .fuel

/-- `RelQuiet` as an error postcondition. -/
def RelQE (e : Signal) (_ : St) : Prop := RelQuiet e

/-- A release step that leaves the frame alone and throws only a quiet completion. -/
def StepQ {α : Type} (step : α → M (Option Panic)) : Prop :=
  ∀ u e0, Hoare (fun s => s.env = e0) (step u) (fun _ s => s.env = e0) (fun e s => s.env = e0 ∧ RelQuiet e)

theorem stuck_rq {α : Type} {P : St → Prop} {Q : α → St → Prop} {m : String} :
    Hoare P (stuck m : M α) Q RelQE := Hoare.stuck' fun _ _ => .inr (.inl ⟨_, rfl⟩)

theorem stuckThen_rq {α β : Type} {P : St → Prop} {Q : β → St → Prop} {msg : String} {f : α → M β} :
    Hoare P (stuck msg >>= f) Q RelQE :=
  Hoare.bind' (R := fun _ _ => False) stuck_rq fun _ _ h => h.elim

theorem lookup_rq {x : String} : Hoare TT (lookup x) (fun _ => TT) RelQE := by
  unfold lookup
  refine Hoare.bind' Hoare.get' fun st => ?_
  split
  · exact Hoare.pure' fun _ _ => trivial
  · exact stuck_rq

theorem declare_rq {x : String} {ty : Option Ty} {v : Val} : Hoare TT (declare x ty v) (fun _ => TT) RelQE := by
  unfold declare
  refine Hoare.bind' Hoare.get' fun st => ?_
  dsimp only
  split
  · exact stuckThen_rq
  · exact Hoare.pre (Hoare.post Hoare.modify' fun _ _ _ => trivial) fun _ _ => trivial

theorem releaseId_rq {cx : Ctx} {h : HandleId} : Hoare TT (releaseId cx h) (fun _ => TT) RelQE :=
  Hoare.releaseId' (fun _ _ _ _ _ => trivial) (fun _ _ _ => .inl rfl) (fun _ _ _ _ => .inr (.inl ⟨_, rfl⟩))

theorem releaseUnwind_rqG {step : α → M (Option Panic)} (hst : ∀ u, Hoare TT (step u) (fun _ => TT) RelQE) :
    ∀ {p : Panic} {us : List α}, Hoare TT (releaseUnwind step p us) (fun _ => TT) RelQE
  | _, [] => by rw [releaseUnwind]; exact Hoare.pure' fun _ h => h
  | _, _ :: _ => by
      rw [releaseUnwind]
      refine Hoare.bind' (hst _) fun q => ?_
      cases q with
      | none => exact releaseUnwind_rqG hst
      | some q => exact releaseUnwind_rqG hst

theorem bindRelease_rq {fn : Fn} {vs : List Val} : Hoare TT (bindRelease fn vs) (fun _ => TT) RelQE := by
  unfold bindRelease
  refine Hoare.bind' (Hoare.forIn' (I := TT) fun pv _ => ?_) fun _ => Hoare.pure' fun _ h => h
  dsimp only
  refine Hoare.bind' declare_rq fun _ => ?_
  exact Hoare.pure' fun _ h => h

theorem lentUnits_rq {prog : Program} {ps : List (Param × Val)} : Hoare TT (lentUnits prog ps) (fun _ => TT) RelQE := by
  unfold lentUnits
  exact Hoare.bind' Hoare.get' fun _ => Hoare.pure' fun _ _ => trivial

theorem liveOwnedUnits_rq {prog : Program} : ∀ {qs : List Param},
    Hoare TT (liveOwnedUnits prog qs) (fun _ => TT) RelQE
  | [] => by rw [liveOwnedUnits]; exact Hoare.pure' fun _ h => h
  | _ :: _ => by
      rw [liveOwnedUnits]
      exact Hoare.bind' lookup_rq fun _ => Hoare.bind' liveOwnedUnits_rq fun _ => Hoare.pure' fun _ h => h

/-- A release call throws only a quiet completion. -/
theorem callRelease_rq (cx : Ctx) : ∀ n fn vs, Hoare TT (callRelease cx n fn vs) (fun _ => TT) RelQE
  | 0, _, _ => by rw [callRelease]; exact Hoare.throw' fun _ _ => .inr (.inr rfl)
  | n + 1, fn, vs => by
      have hst : ∀ u, Hoare TT (relStepOf cx (callRelease cx n) u) (fun _ => TT) RelQE := fun u => by
        cases u with
        | handle _ => exact releaseId_rq
        | call fn' vs' => exact callRelease_rq cx n fn' vs'
      rw [callRelease]
      split
      · exact stuckThen_rq
      refine Hoare.bind' (Hoare.get' (P := TT)) fun st => ?_
      split
      · exact Hoare.map' (Hoare.pre (releaseUnwind_rqG hst) fun _ _ => trivial)
      rename_i hs0
      refine Hoare.frameCall' (fun s1 _ _ => ?_) (fun s1 h1 hs1 => ?_)
      · refine Hoare.conseq (P := TT) (Q := fun _ => TT) (E := RelQE) ?_ (fun _ _ => trivial)
          (fun _ _ _ => trivial) (fun _ _ h => h)
        refine Hoare.bind' bindRelease_rq fun _ => ?_
        refine Hoare.bind' (R := fun _ => TT) (Hoare.attempt' (Q := fun _ => TT)
          (hoare_triv (x := execBlock cx n fn.body))) fun rb => ?_
        cases rb with
        | ok u =>
          dsimp only
          refine Hoare.bind' (Hoare.forIn' (I := TT) fun q _ => ?_) fun _ => Hoare.pure' fun _ h => h
          refine Hoare.bind' lookup_rq fun b => ?_
          split
          · exact stuckThen_rq
          · exact Hoare.pure' fun _ h => h
        | error e =>
          cases e with
          | panic p =>
            dsimp only
            refine Hoare.bind' liveOwnedUnits_rq fun us => ?_
            exact Hoare.map' (releaseUnwind_rqG hst)
          | ret v => exact stuck_rq
          | exit => exact stuck_rq
          | next => exact stuck_rq
          | fatal => exact Hoare.throw' fun _ _ => .inl rfl
          | stuck m => exact Hoare.throw' fun _ _ => .inr (.inl ⟨_, rfl⟩)
          | fuel => exact Hoare.throw' fun _ _ => .inr (.inr rfl)
      · rw [← h1.2] at hs1; exact absurd hs1 hs0

theorem relStep_rq (cx : Ctx) (n : Nat) : ∀ u, Hoare TT (relStepOf cx (callRelease cx n) u) (fun _ => TT) RelQE
  | .handle _ => releaseId_rq
  | .call fn vs => callRelease_rq cx n fn vs

/-- A frame-preserving computation that throws only `E`, from a frame `e0`. -/
theorem hoare_envPres {α : Type} {x : M α} {E : Signal → Prop} (hx : EnvPres x)
    (h : Hoare TT x (fun _ => TT) (fun e _ => E e)) (e0 : List (String × Binding)) :
    Hoare (fun s => s.env = e0) x (fun _ s => s.env = e0) (fun e s => s.env = e0 ∧ E e) := by
  intro s hs
  have h1 := hx s
  have h2 := h s trivial
  revert h1 h2
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  intro h1 h2
  simp only at h1
  cases r with
  | ok a => exact h1.trans hs
  | error e => exact ⟨h1.trans hs, h2⟩

/-- **Every release step completes quietly**, at every fuel. -/
theorem relStep_quiet (cx : Ctx) (n : Nat) : StepQ (relStepOf cx (callRelease cx n)) :=
  fun u e0 => hoare_envPres (relStep_env cx n u) (relStep_rq cx n u) e0

end Core
