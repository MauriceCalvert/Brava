/-
Featherweight Brava — every value of a run fits `MAX_LENGTH` (towards T7).

The run-level half of `Fits`: from a frame whose bindings fit, and with
gateways that return values that fit, every expression yields a value that
fits, every statement keeps the frame fitting, and every signal carries only
values that fit. `runFits` is `RunFits`, the premise of `peval_sound`.
-/
import Featherweight.Fits

namespace Core

open Core.Proof

/-- The frame's bindings fit. -/
def SF (s : St) : Prop := EnvFits s.env

/-- An abrupt end: the frame fits and the signal carries values that fit. -/
def SE (e : Signal) (s : St) : Prop := SF s ∧ SigFits e

/-- The gateways keep R-07-COLL-6: every value they return fits. -/
def OracleFits (cx : Ctx) : Prop := ∀ g vs k v, cx.oracle g vs k = .value v → Fits v

/-! ## Frames -/

theorem EnvFits.nil : EnvFits [] := fun _ h => by cases h

theorem EnvFits.cons {env : List (String × Binding)} {x : String} {b : Binding}
    (hb : ∀ v, b.val = some v → Fits v) (he : EnvFits env) : EnvFits ((x, b) :: env) :=
  fun p hp v hv => by
    cases hp with
    | head => exact hb v hv
    | tail _ hp => exact he p hp v hv

theorem EnvFits.drop {env : List (String × Binding)} (he : EnvFits env) (k : Nat) :
    EnvFits (env.drop k) := fun p hp v hv => he p (List.mem_of_mem_drop hp) v hv

theorem EnvFits.update {x : String} {o : Option Val} (ho : ∀ w, o = some w → Fits w) :
    ∀ {env : List (String × Binding)}, EnvFits env →
      EnvFits (updateEnv x (fun b => { b with val := o }) env)
  | [], _ => EnvFits.nil
  | (y, b) :: env, he => by
      simp only [updateEnv]
      split
      · exact EnvFits.cons (fun v hv => ho v hv) (fun p hp => he p (List.mem_cons_of_mem _ hp))
      · exact EnvFits.cons (fun v hv => he _ (List.mem_cons_self ..) v hv)
          (EnvFits.update ho fun p hp => he p (List.mem_cons_of_mem _ hp))

/-- A computation that leaves the state alone, yields values satisfying `R`
and signals that carry nothing unfitting. -/
theorem Hoare.ofSt {x : M α} {R : α → Prop} (hst : StPres x)
    (hok : ∀ s a s', (ExceptT.run x).run s = (.ok a, s') → R a)
    (herr : ∀ s e s', (ExceptT.run x).run s = (.error e, s') → SigFits e) :
    Hoare SF x (fun a s => SF s ∧ R a) SE := by
  intro s hs
  have h1 := hst s
  have h2 := hok s
  have h3 := herr s
  revert h1 h2 h3
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  intro h1 h2 h3
  simp only at h1
  subst h1
  cases r with
  | ok a => exact ⟨hs, h2 a _ rfl⟩
  | error e => exact ⟨hs, h3 e _ rfl⟩

theorem conform_h {t : Ty} {v : Val} (hf : Fits v) :
    Hoare SF (conform t v) (fun v' s => SF s ∧ Fits v') SE :=
  Hoare.intro fun s0 h0 => Hoare.conseq (conform_fits t v s0 hf) (fun _ h => h)
    (fun _ _ ⟨e, f⟩ => ⟨e ▸ h0, f⟩) (fun _ _ ⟨e, f⟩ => ⟨e ▸ h0, f⟩)

theorem lookup_h {x : String} :
    Hoare SF (lookup x) (fun b s => SF s ∧ ∀ v, b.val = some v → Fits v) SE := by
  unfold lookup
  refine Hoare.bind' Hoare.get' fun st => ?_
  split
  · rename_i b hb
    exact Hoare.pure' fun s ⟨hs, he⟩ => ⟨hs, fun v hv => by subst he; exact hs.lookup hb hv⟩
  · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩

theorem readVar_h {x : String} : Hoare SF (readVar x) (fun v s => SF s ∧ Fits v) SE := by
  unfold readVar
  refine Hoare.bind' lookup_h fun b => ?_
  split
  · rename_i v hv
    exact Hoare.pure' fun _ ⟨hs, hb⟩ => ⟨hs, hb v hv⟩
  · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩

theorem setVal_h {x : String} {o : Option Val} (ho : ∀ w, o = some w → Fits w) :
    Hoare SF (setVal x o) (fun _ => SF) SE := by
  unfold setVal
  exact Hoare.post Hoare.modify' fun _ _ ⟨s0, h0, e⟩ => by subst e; exact EnvFits.update ho h0

theorem declare_h {x : String} {ty : Option Ty} {v : Val} (hv : Fits v) :
    Hoare SF (declare x ty v) (fun _ => SF) SE := by
  unfold declare
  refine Hoare.bind' Hoare.get' fun st => ?_
  dsimp only
  split
  · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ h => ⟨h.1, trivial⟩)
      fun _ _ h => h.elim
  · refine Hoare.pre (Hoare.post Hoare.modify' fun _ _ ⟨s0, h0, e⟩ => ?_) fun _ h => h.1
    subst e; exact EnvFits.cons (fun w hw => by cases hw; exact hv) h0

theorem withScope_h {x : M α} {R : α → Prop} (h : Hoare SF x (fun a s => SF s ∧ R a) SE) :
    Hoare SF (withScope x) (fun a s => SF s ∧ R a) SE := by
  unfold withScope
  refine Hoare.bind' Hoare.get' fun st => ?_
  refine Hoare.bind' (R := fun r s => SF s ∧ match r with | .ok a => R a | .error e => SigFits e)
    (Hoare.pre (Hoare.attempt' (Q := fun r s => SF s ∧ match r with | .ok a => R a | .error e => SigFits e)
      (Hoare.conseq h (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h))) fun _ h => h.1) fun r => ?_
  refine Hoare.bind' (R := fun _ s => SF s ∧ match r with | .ok a => R a | .error e => SigFits e)
    (Hoare.post Hoare.modify' fun _ _ ⟨s0, ⟨h0, hr⟩, e⟩ => by subst e; exact ⟨h0.drop _, hr⟩)
    fun _ => ?_
  cases r with
  | ok a => exact Hoare.pure' fun _ h => h
  | error e => exact Hoare.throw' fun _ h => h

/-! ## Primitives, positions, gateways -/

theorem evalPrim_sig {op : Prim} {vs : List Val} {e : Signal} {s s' : St}
    (h : (ExceptT.run (evalPrim op vs)).run s = (.error e, s')) : SigFits e := by
  unfold evalPrim at h
  split at h
  all_goals (try simp only [run_pure, run_throw, stuck, raise, orderResult, grown] at h)
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise, grown] at h)))
  all_goals (try (split at h <;> (try simp only [run_pure, run_throw, stuck, raise] at h)))
  all_goals (try (have hf := congrArg Prod.fst h; simp at hf; done))
  all_goals (cases h; trivial)

theorem evalPrim_h {op : Prim} {vs : List Val} (hv : ∀ w ∈ vs, Fits w) :
    Hoare SF (evalPrim op vs) (fun v s => SF s ∧ Fits v) SE :=
  Hoare.ofSt (evalPrim_st op vs) (fun _ _ _ h => evalPrim_fits hv h) (fun _ _ _ h => evalPrim_sig h)

theorem findFn_h {cx : Ctx} {f : String} : Hoare SF (findFn cx f) (fun _ => SF) SE := by
  unfold findFn
  split
  · exact Hoare.pure' fun _ h => h
  · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩

theorem checkFx_h {cx : Ctx} {f : String} {i : Bool} {c : FnPanics} :
    Hoare SF (checkFx cx f i c) (fun _ => SF) SE := by
  unfold checkFx
  split
  · exact Hoare.pure' fun _ h => h
  · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩

theorem checkLive_h {v : Val} : Hoare SF (checkLive v) (fun _ => SF) SE := by
  unfold checkLive
  split
  · refine Hoare.bind' Hoare.get' fun st => ?_
    split
    · exact Hoare.pure' fun _ h => h.1
    · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
  · exact Hoare.pure' fun _ h => h

/-- A gateway step returns a value that fits when the oracle's do. -/
theorem gatewayStep_h {cx : Ctx} (ho : OracleFits cx) {g : String} {vs : List Val} :
    Hoare SF (gatewayStep cx g vs) (fun v s => SF s ∧ Fits v) SE := by
  unfold gatewayStep
  split
  · rename_i gw _
    split
    · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
    refine Hoare.bind' (Hoare.forIn' fun v _ => Hoare.bind' checkLive_h fun _ => Hoare.pure' fun _ h => h) fun _ => ?_
    refine Hoare.bind' Hoare.get' fun st => ?_
    refine Hoare.bind' (R := fun _ s => SF s) (Hoare.intro fun s0 ⟨h0, e0⟩ =>
      Hoare.post Hoare.set' fun _ _ e => by subst e; subst e0; exact h0) fun _ => ?_
    split
    · exact Hoare.throw' fun _ h => ⟨h, trivial⟩
    · unfold newHandle
      refine Hoare.bind' Hoare.get' fun st' => ?_
      refine Hoare.bind' (R := fun _ s => SF s) (Hoare.intro fun s0 ⟨h0, e0⟩ =>
        Hoare.post Hoare.set' fun _ _ e => by subst e; subst e0; exact h0) fun _ => ?_
      exact Hoare.pure' fun _ h => ⟨h, .handle _⟩
    · rename_i v hv
      exact conform_h (ho _ _ _ _ hv)
    · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩

theorem stuckThen_h {α β : Type} {P : St → Prop} {Q : β → St → Prop} {msg : String} {f : α → M β}
    (hp : ∀ s, P s → SF s) : Hoare P (stuck msg >>= f) Q SE :=
  Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun s h => ⟨hp s h, trivial⟩) fun _ _ h => h.elim

theorem checkPos_h : ∀ (t : Ty) (v : Val), Hoare SF (checkPos t v) (fun _ => SF) SE
  | .position xs, .int n => by
      rw [checkPos]
      refine Hoare.bind' (Hoare.post lookup_h fun _ _ h => h.1) fun b => ?_
      split
      · split
        · exact Hoare.pure' fun _ h => h
        · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | .opt t, .some v => by rw [checkPos]; exact checkPos_h t v
  | t, v => by
      unfold checkPos
      split
      · refine Hoare.bind' (Hoare.post lookup_h fun _ _ h => h.1) fun b => ?_
        split
        · split
          · exact Hoare.pure' fun _ h => h
          · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
        · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
      · exact checkPos_h _ _
      · exact Hoare.pure' fun _ h => h

theorem checkModes_h {fn : Fn} {args : List Arg} : Hoare SF (checkModes fn args) (fun _ => SF) SE := by
  unfold checkModes
  dsimp only
  have rest : Hoare SF (do
      forIn (fn.params.zip args) PUnit.unit fun pa _ => do
        match pa.2 with
        | .loan _ => unless pa.1.isMutable do stuck s!"loan to ordinary parameter {pa.1.name}"
        | .value _ => if pa.1.isMutable then stuck s!"value to mutable parameter {pa.1.name}"
        pure (ForInStep.yield PUnit.unit)
      let loans := args.filterMap fun | .loan x => some x | _ => none
      if loans.eraseDups.length != loans.length then stuck "variable loaned twice in one call")
      (fun _ => SF) SE := by
    refine Hoare.bind' (Hoare.forIn' fun pa _ => ?_) fun _ => ?_
    · dsimp only
      split <;> split <;> first
        | exact Hoare.pure' fun _ h => h
        | exact stuckThen_h fun _ h => h
    · dsimp only
      split
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
      · exact Hoare.pure' fun _ h => h
  split
  · exact stuckThen_h fun _ h => h
  · exact rest

/-- A release step's panic is a catalogue group: it carries no payload. -/
theorem releaseId_h {cx : Ctx} {h : HandleId} :
    Hoare SF (releaseId cx h) (fun q s => SF s ∧ ∀ p, q = some p → p.PFits) SE :=
  Hoare.releaseId' (fun _ hs _ q hq => ⟨hs, fun p hp => by
      rcases hq with rfl | ⟨g, _, rfl⟩
      · cases hp
      · cases hp; trivial⟩)
    (fun _ hs _ => ⟨hs, trivial⟩) (fun _ _ hs _ => ⟨hs, trivial⟩)

theorem releaseUnwind_h {cx : Ctx} : ∀ {p : Panic} {hs : List HandleId},
    Hoare (fun s => SF s ∧ p.PFits) (releaseUnwind (releaseId cx) p hs) (fun p' s => SF s ∧ p'.PFits) SE
  | _, [] => by rw [releaseUnwind]; exact Hoare.pure' fun _ h => h
  | _, _ :: _ => by
      rw [releaseUnwind]
      refine Hoare.withFact fun hp => Hoare.bind' (Hoare.pre releaseId_h fun _ h => h.1) fun q => ?_
      cases q with
      | none => exact Hoare.pre releaseUnwind_h fun _ h => ⟨h.1, hp⟩
      | some q => exact Hoare.pre releaseUnwind_h fun _ h => ⟨h.1, Panic.pfits_suppress hp⟩

theorem releaseAll_h {cx : Ctx} : ∀ {hs : List HandleId},
    Hoare SF (releaseAll (releaseId cx) hs) (fun q s => SF s ∧ ∀ p, q = some p → p.PFits) SE
  | [] => by rw [releaseAll]; exact Hoare.pure' fun _ h => ⟨h, fun _ hp => by cases hp⟩
  | _ :: _ => by
      rw [releaseAll]
      refine Hoare.bind' releaseId_h fun q => ?_
      cases q with
      | none => exact Hoare.pre releaseAll_h fun _ h => h.1
      | some q =>
          exact Hoare.map' (Hoare.post (Hoare.pre releaseUnwind_h fun _ h => ⟨h.1, h.2 q rfl⟩)
            fun _ _ h => ⟨h.1, fun _ hp => by cases hp; exact h.2⟩)

/-- A release unit fits: a call unit's arguments fit. -/
def UFits : RelUnit → Prop
  | .handle _ => True
  | .call _ vs => ∀ v ∈ vs, Fits v

theorem fieldVals_fits : ∀ {fvs : List (String × Val)}, (∀ p ∈ fvs, Fits p.2) → ∀ v ∈ fieldVals fvs, Fits v
  | [], _, _, h => by simp [fieldVals] at h
  | (_, w) :: fs, hf, v, h => by
      simp only [fieldVals, List.mem_cons] at h
      rcases h with rfl | h
      · exact hf _ (List.mem_cons_self ..)
      · exact fieldVals_fits (fun p hp => hf p (List.mem_cons_of_mem _ hp)) v h

mutual
theorem relUnits_fits {p : Program} : ∀ {v : Val}, Fits v → ∀ u ∈ Val.relUnits p v, UFits u
  | .handle _, _, u, hu => by simp only [Val.relUnits, List.mem_singleton] at hu; subst hu; exact trivial
  | .record r fvs, hv, u, hu => by
      have hf : ∀ q ∈ fvs, Fits q.2 := by cases hv; assumption
      rw [Val.relUnits] at hu
      split at hu
      · simp only [List.mem_singleton] at hu; subst hu; exact fieldVals_fits hf
      · exact relUnitsFields_fits hf u hu
  | .tagged _ w, hv, u, hu => by rw [Val.relUnits] at hu; cases hv; exact relUnits_fits ‹_› u hu
  | .some w, hv, u, hu => by rw [Val.relUnits] at hu; cases hv; exact relUnits_fits ‹_› u hu
  | .closure _ w, hv, u, hu => by rw [Val.relUnits] at hu; cases hv; exact relUnits_fits ‹_› u hu
  | .iter w _, hv, u, hu => by rw [Val.relUnits] at hu; cases hv; exact relUnits_fits ‹_› u hu
  | .list vs, hv, u, hu => by rw [Val.relUnits] at hu; exact relUnitsList_fits (Fits.list_inv hv).2 u hu
  | .set vs, hv, u, hu => by rw [Val.relUnits] at hu; exact relUnitsList_fits (Fits.set_inv hv).2 u hu
  | .map es, hv, u, hu => by
      rw [Val.relUnits] at hu
      exact relUnitsPairs_fits (Fits.map_inv hv).2.1 (Fits.map_inv hv).2.2 u hu
  | .int _, _, u, hu | .dec .., _, u, hu | .flt .., _, u, hu | .bool _, _, u, hu | .lit .., _, u, hu
  | .none, _, u, hu => by rw [Val.relUnits] at hu; cases hu

theorem relUnitsFields_fits {p : Program} : ∀ {fs : List (String × Val)}, (∀ q ∈ fs, Fits q.2) →
    ∀ u ∈ Val.relUnitsFields p fs, UFits u
  | [], _, u, hu => by rw [Val.relUnitsFields] at hu; cases hu
  | (_, w) :: fs, hf, u, hu => by
      rw [Val.relUnitsFields, List.mem_append] at hu
      rcases hu with hu | hu
      · exact relUnits_fits (hf _ (List.mem_cons_self ..)) u hu
      · exact relUnitsFields_fits (fun q hq => hf q (List.mem_cons_of_mem _ hq)) u hu

theorem relUnitsList_fits {p : Program} : ∀ {vs : List Val}, (∀ w ∈ vs, Fits w) →
    ∀ u ∈ Val.relUnitsList p vs, UFits u
  | [], _, u, hu => by rw [Val.relUnitsList] at hu; cases hu
  | w :: vs, hf, u, hu => by
      rw [Val.relUnitsList, List.mem_append] at hu
      rcases hu with hu | hu
      · exact relUnits_fits (hf _ (List.mem_cons_self ..)) u hu
      · exact relUnitsList_fits (fun q hq => hf q (List.mem_cons_of_mem _ hq)) u hu

theorem relUnitsPairs_fits {p : Program} : ∀ {es : List (Val × Val)}, (∀ kv ∈ es, Fits kv.1) →
    (∀ kv ∈ es, Fits kv.2) → ∀ u ∈ Val.relUnitsPairs p es, UFits u
  | [], _, _, u, hu => by rw [Val.relUnitsPairs] at hu; cases hu
  | (k, w) :: es, hk, hw, u, hu => by
      rw [Val.relUnitsPairs, List.mem_append, List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · exact relUnits_fits (hk _ (List.mem_cons_self ..)) u hu
      · exact relUnits_fits (hw _ (List.mem_cons_self ..)) u hu
      · exact relUnitsPairs_fits (fun q hq => hk q (List.mem_cons_of_mem _ hq))
          (fun q hq => hw q (List.mem_cons_of_mem _ hq)) u hu
end

/-- A release step that keeps values fitting, on units that fit. -/
def StepFits (step : α → M (Option Panic)) (UF : α → Prop) : Prop :=
  ∀ u, UF u → Hoare SF (step u) (fun q s => SF s ∧ ∀ p, q = some p → p.PFits) SE

theorem releaseUnwind_hG {step : α → M (Option Panic)} {UF : α → Prop} (hst : StepFits step UF) :
    ∀ {p : Panic} {us : List α}, (∀ u ∈ us, UF u) →
    Hoare (fun s => SF s ∧ p.PFits) (releaseUnwind step p us) (fun p' s => SF s ∧ p'.PFits) SE
  | _, [], _ => by rw [releaseUnwind]; exact Hoare.pure' fun _ h => h
  | _, u :: us, hu => by
      rw [releaseUnwind]
      have hus : ∀ u ∈ us, UF u := fun u h => hu u (List.mem_cons_of_mem _ h)
      refine Hoare.withFact fun hp =>
        Hoare.bind' (Hoare.pre (hst u (hu u (List.mem_cons_self ..))) fun _ h => h.1) fun q => ?_
      cases q with
      | none => exact Hoare.pre (releaseUnwind_hG hst hus) fun _ h => ⟨h.1, hp⟩
      | some q => exact Hoare.pre (releaseUnwind_hG hst hus) fun _ h => ⟨h.1, Panic.pfits_suppress hp⟩

theorem releaseAll_hG {step : α → M (Option Panic)} {UF : α → Prop} (hst : StepFits step UF) :
    ∀ {us : List α}, (∀ u ∈ us, UF u) →
    Hoare SF (releaseAll step us) (fun q s => SF s ∧ ∀ p, q = some p → p.PFits) SE
  | [], _ => by rw [releaseAll]; exact Hoare.pure' fun _ h => ⟨h, fun _ hp => by cases hp⟩
  | u :: us, hu => by
      rw [releaseAll]
      have hus : ∀ u ∈ us, UF u := fun u h => hu u (List.mem_cons_of_mem _ h)
      refine Hoare.bind' (hst u (hu u (List.mem_cons_self ..))) fun q => ?_
      cases q with
      | none => exact Hoare.pre (releaseAll_hG hst hus) fun _ h => h.1
      | some q =>
          exact Hoare.map' (Hoare.post (Hoare.pre (releaseUnwind_hG hst hus) fun _ h => ⟨h.1, h.2 q rfl⟩)
            fun _ _ h => ⟨h.1, fun _ hp => by cases hp; exact h.2⟩)

/-- The release step on units, given a call step that keeps values fitting. -/
theorem relStepOf_h {cx : Ctx} {c : Fn → List Val → M (Option Panic)}
    (hc : ∀ fn vs, (∀ v ∈ vs, Fits v) → Hoare SF (c fn vs) (fun q s => SF s ∧ ∀ p, q = some p → p.PFits) SE) :
    StepFits (relStepOf cx c) UFits
  | .handle _, _ => releaseId_h
  | .call fn vs, hu => hc fn vs hu

theorem map_cons_fits {k v : Val} {es : List (Val × Val)} (h : Fits (.map ((k, v) :: es))) :
    Fits k ∧ Fits v ∧ Fits (.map es) := by
  obtain ⟨hl, hk, hv⟩ := h.map_inv
  refine ⟨hk _ (List.mem_cons_self ..), hv _ (List.mem_cons_self ..), .map _ ?_ (fun kv h => hk kv
    (List.mem_cons_of_mem _ h)) (fun kv h => hv kv (List.mem_cons_of_mem _ h))⟩
  simp only [List.length_cons] at hl; omega

/-- The merge loop keeps values fitting, given a resolver and a release step that do. -/
theorem mergeAll_h {a b : String} {resolve : Val → Val → Val → M Val} {step : RelUnit → M (Option Panic)}
    {units : Val → List RelUnit} {UF : RelUnit → Prop}
    (hr : ∀ k va vb, Fits k → Fits va → Fits vb → Hoare SF (resolve k va vb) (fun v s => SF s ∧ Fits v) SE)
    (hst : StepFits step UF) (hu : ∀ v, Fits v → ∀ u ∈ units v, UF u) :
    ∀ es, Fits (.map es) → Hoare SF (mergeAll a b resolve step units es) (fun _ => SF) SE
  | [], _ => by rw [mergeAll]; exact Hoare.pure' fun _ h => h
  | (k, vb) :: es, hes => by
      obtain ⟨hk, hvb, hes'⟩ := map_cons_fits hes
      rw [mergeAll]
      refine Hoare.bind' ?_ fun _ => mergeAll_h hr hst hu es hes'
      unfold mergeOne
      refine Hoare.bind' lookup_h fun ba => ?_
      refine Hoare.withFact fun hba => Hoare.pre ?_ fun _ h => h.1
      split
      · rename_i esa hesa
        have hma := hba _ hesa
        split
        · refine Hoare.bind' (evalPrim_h (op := .insert) (vs := [.map esa, k, vb]) ?_) fun mv => ?_
          · intro w hw
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl
            · exact hma
            · exact hk
            · exact hvb
          refine Hoare.withFact fun hmv => Hoare.pre ?_ fun _ h => h.1
          exact Hoare.bind' (setVal_h fun _ h => by cases h; exact hes') fun _ => setVal_h fun _ h => by
            cases h; exact hmv
        · rename_i va rest hrm
          obtain ⟨hva, _⟩ := removeEntry_fits hma hrm
          refine Hoare.bind' (hr k va vb hk hva hvb) fun r => ?_
          refine Hoare.withFact fun hrf => Hoare.pre ?_ fun _ h => h.1
          refine Hoare.bind' (setVal_h fun _ h => by cases h; exact hes') fun _ => ?_
          refine Hoare.bind' (setVal_h fun _ h => by cases h; exact replaceEntry_fits hma hk hrf) fun _ => ?_
          refine Hoare.bind' (releaseAll_hG hst (us := units va ++ units vb) fun u h => ?_) fun q => ?_
          · rcases List.mem_append.mp h with h | h
            · exact hu va hva u h
            · exact hu vb hvb u h
          cases q with
          | none => exact Hoare.pure' fun _ h => h.1
          | some p => exact Hoare.throw' fun _ h => ⟨h.1, h.2 p rfl⟩
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩

theorem bindRelease_h {fn : Fn} {vs : List Val} :
    Hoare (fun s => SF s ∧ ∀ v ∈ vs, Fits v) (bindRelease fn vs) (fun _ => SF) SE := by
  unfold bindRelease
  refine Hoare.bind' (Hoare.forIn' (I := fun s => SF s ∧ ∀ v ∈ vs, Fits v) fun pv hpv => ?_)
    fun _ => Hoare.pure' fun _ h => h.1
  obtain ⟨p, v⟩ := pv
  refine Hoare.withFact fun hvs => Hoare.keep (R := ∀ v ∈ vs, Fits v) ?_
  have hv : Fits v := hvs v (List.of_mem_zip hpv).2
  dsimp only
  refine Hoare.bind' (declare_h hv) fun _ => ?_
  exact Hoare.pure' fun _ h => h

theorem liveOwnedUnits_h {prog : Program} : ∀ {qs : List Param},
    Hoare SF (liveOwnedUnits prog qs) (fun us s => SF s ∧ ∀ u ∈ us, UFits u) SE
  | [] => by rw [liveOwnedUnits]; exact Hoare.pure' fun _ h => ⟨h, fun _ hu => by cases hu⟩
  | q :: qs => by
      rw [liveOwnedUnits]
      refine Hoare.bind' lookup_h fun b => ?_
      refine Hoare.withFact fun hb => Hoare.pre ?_ fun _ h => h.1
      refine Hoare.bind' (liveOwnedUnits_h (qs := qs)) fun us => ?_
      refine Hoare.pure' fun _ h => ⟨h.1, fun u hu => ?_⟩
      rcases List.mem_append.mp hu with hu | hu
      · split at hu
        · cases hbv : b.val with
          | none => rw [hbv] at hu; cases hu
          | some w => rw [hbv] at hu; exact relUnits_fits (hb w hbv) u hu
        · cases hu
      · exact h.2 u hu

theorem moveOne_h {x : String} : Hoare SF (moveOne x) (fun _ => SF) SE := by
  unfold moveOne
  refine Hoare.bind' (Hoare.post lookup_h fun _ _ h => h.1) fun b => ?_
  split
  · exact setVal_h fun _ h => by cases h
  · exact Hoare.pure' fun _ h => h

theorem moveAll_h : ∀ {xs : List String}, Hoare SF (moveAll xs) (fun _ => SF) SE
  | [] => by rw [moveAll]; exact Hoare.pure' fun _ h => h
  | _ :: _ => by rw [moveAll]; exact Hoare.bind' moveOne_h fun _ => moveAll_h

theorem bindParams_h {fn : Fn} {vs : List Val} :
    Hoare (fun s => SF s ∧ ∀ v ∈ vs, Fits v) (bindParams fn vs) (fun _ => SF) SE := by
  unfold bindParams
  refine Hoare.bind' (Hoare.forIn' (I := fun s => SF s ∧ ∀ v ∈ vs, Fits v) fun pv hpv => ?_)
    fun _ => Hoare.pure' fun _ h => h.1
  obtain ⟨p, v⟩ := pv
  refine Hoare.withFact fun hvs => Hoare.keep (R := ∀ v ∈ vs, Fits v) ?_
  have hv : Fits v := hvs v (List.of_mem_zip hpv).2
  dsimp only
  refine Hoare.bind' (conform_h hv) fun v' => ?_
  refine Hoare.bind' (Hoare.keep (R := Fits v') (checkPos_h p.ty v')) fun _ => ?_
  refine Hoare.withFact fun hv' => ?_
  refine Hoare.bind' (Hoare.keep (R := Fits v') (declare_h hv')) fun _ => ?_
  refine Hoare.bind' (Hoare.pre (declare_h hv') fun _ h => h.1) fun _ => ?_
  exact Hoare.pure' fun _ h => h

theorem payload_fits : ∀ {p : Panic}, SigFits (.panic p) → Fits p.payload
  | .runtime _, _ => .record _ _ fun _ hp => by cases hp
  | .user _, h => h
  | .located p _ _, h | .suppressing p _, h => payload_fits (p := p) h

theorem handlerPayload_fits {c : Catch} {p : Panic} (h : SigFits (.panic p)) :
    Fits (handlerPayload c p) := by
  cases c with
  | typedPayload name fields | observed arm =>
      simp only [handlerPayload]
      split
      · rename_i v hv
        exact .some v (fitsB_fits (checkedPayload_some_full hv).2.2)
      · exact .none
  | group _ | payload _ | others => exact payload_fits h

theorem matchPat_fits {p : Pat} {v pv : Val} {x : String} (hv : Fits v)
    (h : matchPat p v = some (some (x, pv))) : Fits pv := by
  cases p <;> cases v <;> simp only [matchPat, reduceCtorEq] at h
  all_goals first
    | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; cases hv; assumption)
    | (split at h
       · simp only [Option.some.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         cases hv; assumption
       · simp at h)
    | (simp at h; done)
    | (split at h <;> simp at h)

theorem lentUnitsOf_fits {prog : Program} {env : List (String × Binding)} (he : EnvFits env) :
    ∀ {ps : List (Param × Val)}, (∀ q ∈ ps, Fits q.2) → ∀ u ∈ lentUnitsOf prog env ps, UFits u
  | [], _, u, hu => by cases hu
  | (q, v) :: ps, hv, u, hu => by
      rw [lentUnitsOf] at hu
      rcases List.mem_append.mp hu with hu | hu
      · split at hu
        · split at hu
          · exact relUnits_fits (he.lookup (by assumption) rfl) u hu
          · cases hu
          · exact relUnits_fits (hv _ (.head _)) u hu
        · cases hu
      · exact lentUnitsOf_fits he (fun q' h => hv q' (.tail _ h)) u hu

theorem lentUnits_h {prog : Program} {ps : List (Param × Val)} (hv : ∀ q ∈ ps, Fits q.2) :
    Hoare SF (lentUnits prog ps) (fun us s => SF s ∧ ∀ u ∈ us, UFits u) SE := by
  unfold lentUnits
  refine Hoare.bind' Hoare.get' fun st => ?_
  exact Hoare.pure' fun s ⟨hs, he⟩ => ⟨hs, by subst he; exact lentUnitsOf_fits hs hv⟩

/-- The unwind of a call's `mutable` parameters on a panic (#811) keeps values fitting. -/
theorem unwindMut_panic_h {cx : Ctx} {c : Fn → List Val → M (Option Panic)} {α : Type}
    {Q : α → St → Prop} (hst : StepFits (relStepOf cx c) UFits) (fn : Fn) {vs : List Val}
    (hvs : ∀ v ∈ vs, Fits v) (p : Panic) :
    Hoare (SE (.panic p)) (do
        let us ← lentUnits cx.prog (fn.params.zip vs)
        throw (.panic (← releaseUnwind (relStepOf cx c) p us)) : M α) Q SE := by
  refine Hoare.pre (P := fun s => SF s ∧ p.PFits) ?_ fun _ h => h
  refine Hoare.bind' (Hoare.keep (lentUnits_h fun q hq => hvs _ (List.of_mem_zip hq).2)) fun us => ?_
  refine Hoare.pre (P := fun s => (SF s ∧ p.PFits) ∧ ∀ u ∈ us, UFits u) ?_
    fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  refine Hoare.assume fun hus => ?_
  exact Hoare.bind' (releaseUnwind_hG hst hus) fun _ => Hoare.throw' fun _ h => h

/-! ## Runs -/

/-- Everything a run of fuel `n` does keeps values fitting. -/
structure FitsAt (cx : Ctx) (n : Nat) : Prop where
  expr : ∀ e, Hoare SF (evalExpr cx n e) (fun v s => SF s ∧ Fits v) SE
  args : ∀ es, Hoare SF (evalArgs cx n es) (fun vs s => SF s ∧ ∀ v ∈ vs, Fits v) SE
  fields : ∀ fs, Hoare SF (evalFields cx n fs) (fun fvs s => SF s ∧ ∀ p ∈ fvs, Fits p.2) SE
  callArgs : ∀ as, Hoare SF (evalCallArgs cx n as) (fun vs s => SF s ∧ ∀ v ∈ vs, Fits v) SE
  call : ∀ fn vs, (∀ v ∈ vs, Fits v) → Hoare SF (callFn cx n fn vs)
    (fun r s => SF s ∧ (∀ v, r.1 = some v → Fits v) ∧ ∀ v ∈ r.2, Fits v) SE
  block : ∀ b, Hoare SF (execBlock cx n b) (fun _ => SF) SE
  loop : ∀ c invs body, Hoare SF (execWhile cx n c invs body) (fun _ => SF) SE
  stmt : ∀ st, Hoare SF (execStmt cx n st) (fun _ => SF) SE
  rel : ∀ fn vs, (∀ v ∈ vs, Fits v) → Hoare SF (callRelease cx n fn vs)
    (fun q s => SF s ∧ ∀ p, q = some p → p.PFits) SE

theorem fuel_h {α : Type} {Q : α → St → Prop} : Hoare SF (throw .fuel : M α) Q SE :=
  Hoare.throw' fun _ h => ⟨h, trivial⟩

theorem fitsAt_zero (cx : Ctx) : FitsAt cx 0 where
  expr _ := by rw [evalExpr]; exact fuel_h
  args _ := by rw [evalArgs]; exact fuel_h
  fields _ := by rw [evalFields]; exact fuel_h
  callArgs _ := by rw [evalCallArgs]; exact fuel_h
  call _ _ _ := by rw [callFn]; exact fuel_h
  block _ := by rw [execBlock]; exact fuel_h
  loop _ _ _ := by rw [execWhile]; exact fuel_h
  stmt _ := by rw [execStmt]; exact fuel_h
  rel _ _ _ := by rw [callRelease]; exact fuel_h

section succ
variable {cx : Ctx} {n : Nat} (ih : FitsAt cx n)
include ih

theorem args_succ : ∀ es, Hoare SF (evalArgs cx (n + 1) es) (fun vs s => SF s ∧ ∀ v ∈ vs, Fits v) SE
  | [] => by simp only [evalArgs]; exact Hoare.pure' fun _ h => ⟨h, fun _ hv => by cases hv⟩
  | a :: as => by
      rw [evalArgs]
      refine Hoare.bind' (ih.expr a) fun v => ?_
      refine Hoare.bind' (Hoare.keep (R := Fits v) (ih.args as)) fun vs => ?_
      exact Hoare.pure' fun _ ⟨⟨hs, hvs⟩, hv⟩ => ⟨hs, fun w hw => by
        cases hw with
        | head => exact hv
        | tail _ hw => exact hvs w hw⟩

theorem fields_succ : ∀ fs, Hoare SF (evalFields cx (n + 1) fs) (fun fvs s => SF s ∧ ∀ p ∈ fvs, Fits p.2) SE
  | [] => by simp only [evalFields]; exact Hoare.pure' fun _ h => ⟨h, fun _ hv => by cases hv⟩
  | (f, e) :: fs => by
      rw [evalFields]
      refine Hoare.bind' (ih.expr e) fun v => ?_
      refine Hoare.bind' (Hoare.keep (R := Fits v) (ih.fields fs)) fun fvs => ?_
      exact Hoare.pure' fun _ ⟨⟨hs, hvs⟩, hv⟩ => ⟨hs, fun w hw => by
        cases hw with
        | head => exact hv
        | tail _ hw => exact hvs w hw⟩

theorem callArgs_succ : ∀ as, Hoare SF (evalCallArgs cx (n + 1) as) (fun vs s => SF s ∧ ∀ v ∈ vs, Fits v) SE
  | [] => by simp only [evalCallArgs]; exact Hoare.pure' fun _ h => ⟨h, fun _ hv => by cases hv⟩
  | a :: as => by
      simp only [evalCallArgs]
      have rest : ∀ v, Hoare (fun s => SF s ∧ Fits v)
          (do let r ← evalCallArgs cx n as; pure (v :: r)) (fun vs s => SF s ∧ ∀ v ∈ vs, Fits v) SE :=
        fun v => by
          refine Hoare.bind' (Hoare.keep (R := Fits v) (ih.callArgs as)) fun vs => ?_
          exact Hoare.pure' fun _ ⟨⟨hs, hvs⟩, hv⟩ => ⟨hs, fun w hw => by
            cases hw with
            | head => exact hv
            | tail _ hw => exact hvs w hw⟩
      cases a with
      | value e => exact Hoare.bind' (ih.expr e) rest
      | loan x => exact Hoare.bind' readVar_h rest

omit ih in
/-- A primitive application that is not a two-operand `and` / `or` evaluates its
operands, then applies the primitive. -/
theorem evalExpr_prim_gen {cx : Ctx} {n : Nat} {op : Prim} {args : List Expr}
    (h : ¬((op = .and ∨ op = .or) ∧ args.length = 2)) :
    evalExpr cx (n + 1) (.prim op args) = (do evalPrim op (← evalArgs cx n args)) := by
  by_cases hop : op = .and ∨ op = .or
  · rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · rcases hop with rfl | rfl <;> rfl
    · rcases hop with rfl | rfl <;> rfl
    · exact absurd ⟨hop, rfl⟩ h
    · rcases hop with rfl | rfl <;> rfl
  · exact evalExpr_prim (fun e => hop (.inl e)) (fun e => hop (.inr e))

theorem expr_succ (ho : OracleFits cx) :
    ∀ e, Hoare SF (evalExpr cx (n + 1) e) (fun v s => SF s ∧ Fits v) SE := by
  intro e
  cases e with
  | val v =>
      have : evalExpr cx (n + 1) (.val v) =
          (if v.fitsB = true then (pure v : M Val) else raise .allocationFailure) := by rw [evalExpr]
      rw [this]
      split
      · exact Hoare.pure' fun _ h => ⟨h, fitsB_fits ‹_›⟩
      · exact Hoare.raise' fun _ h => ⟨h, trivial⟩
  | var x => rw [evalExpr]; exact readVar_h
  | prim op args =>
      by_cases hab : (op = .and ∨ op = .or) ∧ args.length = 2
      · obtain ⟨hop, hl⟩ := hab
        match args, hl with
        | [a, b], _ =>
          rcases hop with rfl | rfl <;> (rw [evalExpr]) <;>
            refine Hoare.bind' (ih.expr a) fun v => Hoare.pre ?_ fun _ h => h.1 <;>
            split <;> first
              | exact Hoare.pure' fun _ h => ⟨h, .bool _⟩
              | exact ih.expr b
              | exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
      · rw [evalExpr_prim_gen hab]
        exact Hoare.bind' (ih.args args) fun vs => Hoare.assume fun hv => evalPrim_h hv
  | record name fs =>
      rw [evalExpr]
      exact Hoare.bind' (ih.fields fs) fun fvs => Hoare.pure' fun _ h => ⟨h.1, .record _ _ h.2⟩
  | field r f =>
      rw [evalExpr]
      refine Hoare.bind' (ih.expr r) fun v => ?_
      split
      · rename_i fvs
        split
        · rename_i w hw
          exact Hoare.pure' fun _ ⟨hs, hv⟩ => ⟨hs, by
            cases hv with
            | record _ _ hp => exact hp _ (List.lookup_mem' hw)⟩
        · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
      · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
  | inject t p =>
      rw [evalExpr]
      exact Hoare.bind' (ih.expr p) fun v => Hoare.pure' fun _ h => ⟨h.1, .tagged _ _ h.2⟩
  | call f args =>
      rw [evalExpr]
      refine Hoare.bind' findFn_h fun fn => ?_
      have rest : Hoare SF (do
          let (r, _) ← callFn cx n fn (← evalArgs cx n args)
          match r with
          | some v => pure v
          | none => stuck s!"{f} returns no value") (fun v s => SF s ∧ Fits v) SE := by
        refine Hoare.bind' (ih.args args) fun vs => ?_
        refine Hoare.bind' (Hoare.assume fun hv => ih.call fn vs hv) fun rp => ?_
        obtain ⟨r, fin⟩ := rp
        cases r with
        | some w => exact Hoare.pure' fun _ h => ⟨h.1, h.2.1 _ rfl⟩
        | none => exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
      split
      · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
      · exact rest
  | callValue fe args i c =>
      rw [evalExpr]
      refine Hoare.bind' (ih.expr fe) fun v => ?_
      split
      · rename_i f env
        refine Hoare.bind' (Hoare.keep (R := Fits (.closure f env)) checkFx_h) fun _ => ?_
        refine Hoare.bind' (Hoare.keep (R := Fits (.closure f env)) findFn_h) fun fn => ?_
        refine Hoare.bind' (Hoare.keep (R := Fits (.closure f env)) (ih.args args)) fun vs => ?_
        refine Hoare.bind' (Hoare.pre (Hoare.assume fun (hv : Fits (.closure f env) ∧ ∀ v ∈ vs, Fits v) =>
          ih.call fn (env :: vs) fun w hw => by
            cases hw with
            | head => cases hv.1; assumption
            | tail _ hw => exact hv.2 w hw) fun _ ⟨⟨hs, hvs⟩, hc⟩ => ⟨hs, hc, hvs⟩) fun rp => ?_
        obtain ⟨r, fin⟩ := rp
        cases r with
        | some w => exact Hoare.pure' fun _ h => ⟨h.1, h.2.1 _ rfl⟩
        | none => exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
      · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
  | gateway g args =>
      rw [evalExpr]
      exact Hoare.bind' (ih.args args) fun vs => Hoare.pre (gatewayStep_h ho) fun _ h => h.1
  | «opaque» ty args w t o c sc i cv => rw [evalExpr_opaque]; exact Hoare.stuck' fun _ h => ⟨h, trivial⟩

theorem loop_succ : ∀ c invs body, Hoare SF (execWhile cx (n + 1) c invs body) (fun _ => SF) SE := by
  intro c invs body
  rw [execWhile]
  refine Hoare.bind' (Hoare.forIn' fun inv _ => ?_) fun _ => ?_
  · refine Hoare.bind' (ih.expr inv) fun v => Hoare.pre ?_ fun _ h => h.1
    split
    · exact Hoare.pure' fun _ h => h
    · exact Hoare.bind' (R := fun _ _ => False) (Hoare.raise' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
    · exact stuckThen_h fun _ h => h
  · refine Hoare.bind' (ih.expr c) fun v => Hoare.pre ?_ fun _ h => h.1
    split
    · exact Hoare.pure' fun _ h => h
    · refine Hoare.bind' (Hoare.attempt' (Q := fun r s => SF s ∧ match r with
          | .ok _ => True | .error e => SigFits e)
        (withScope_h (R := fun _ => True) (Hoare.post (ih.block body) fun _ _ h => ⟨h, trivial⟩))) fun r => ?_
      rcases r with e | u
      · cases e with
        | next => exact Hoare.pre (ih.loop c invs body) fun _ h => h.1
        | exit => exact Hoare.pure' fun _ h => h.1
        | _ => exact Hoare.throw' fun _ h => h
      · exact Hoare.pre (ih.loop c invs body) fun _ h => h.1
    · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩

theorem call_succ : ∀ fn vs, (∀ v ∈ vs, Fits v) → Hoare SF (callFn cx (n + 1) fn vs)
    (fun r s => SF s ∧ (∀ v, r.1 = some v → Fits v) ∧ ∀ v ∈ r.2, Fits v) SE := by
  intro fn vs hvs
  rw [callFn]
  split
  · exact stuckThen_h fun _ h => h
  -- `StackExhausted` releases the lent argument units (#811)
  refine Hoare.bind' (Hoare.stackMut' fun _ => ?_) fun _ => ?_
  · refine Hoare.pre (P := fun s => SF s ∧ (Panic.runtime .stackExhausted).PFits) ?_
      fun _ h => ⟨h.1, trivial⟩
    exact Hoare.bind' (releaseUnwind_hG (relStepOf_h ih.rel)
      (lentUnitsOf_fits EnvFits.nil fun q hq => hvs _ (List.of_mem_zip hq).2))
      fun _ => Hoare.throw' fun _ h => h
  -- the frame: `StackExhausted` (a signal that fits), or the body from the empty frame
  refine Hoare.frameCall' (fun s0 h0 _ => ?_) (fun _ h _ => ⟨h, trivial⟩)
  refine Hoare.conseq (P := SF) (E := SE)
    (Q := fun (r : Option Val × List Val) s => SF s ∧ (∀ v, r.1 = some v → Fits v) ∧ ∀ v ∈ r.2, Fits v)
    ?_ (fun _ h => by subst h; exact EnvFits.nil) (fun _ _ h => ⟨h0, h.2⟩) (fun _ _ h => ⟨h0, h.2⟩)
  refine Hoare.unwindMut' ?_ (unwindMut_panic_h (relStepOf_h ih.rel) fn hvs)
  refine Hoare.bind' (Hoare.pre bindParams_h fun _ h => ⟨h, hvs⟩) fun _ => ?_
  refine Hoare.bind' (Hoare.forIn' fun c _ => ?_) fun _ => ?_
  · refine Hoare.bind' (ih.expr c) fun v => Hoare.pre ?_ fun _ h => h.1
    split
    · exact Hoare.pure' fun _ h => h
    · exact Hoare.bind' (R := fun _ _ => False) (Hoare.raise' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
    · exact stuckThen_h fun _ h => h
  refine Hoare.bind' (Hoare.attempt' (Q := fun r s => SF s ∧ match r with
      | .ok _ => True | .error e => SigFits e)
    (Hoare.post (ih.block fn.body) fun _ _ h => ⟨h, trivial⟩)) fun rb => ?_
  dsimp only
  -- every arm binds `result` (a value that fits, if any) and runs the same rest
  cases rb with
  | error e =>
    cases e with
    | ret v =>
        refine Hoare.pre (P := fun s => SF s ∧ Fits v) ?_ fun _ h => h
        dsimp only
        split
        · refine Hoare.assume fun hv => Hoare.bind' (conform_h hv) fun v' => ?_
          refine Hoare.bind' (Hoare.keep (R := Fits v') (checkPos_h _ v')) fun _ => ?_
          refine Hoare.bind' (R := fun res s => SF s ∧ ∀ w, res = some w → Fits w)
            (Hoare.pure' fun _ h => ⟨h.1, fun w hw => by cases hw; exact h.2⟩) fun res => ?_
          refine Hoare.withFact fun hres => Hoare.pre (P := SF) ?_ fun _ h => h.1
          split
          · rename_i v
            refine Hoare.bind' (declare_h (hres v rfl)) fun _ => ?_
            refine Hoare.bind' (Hoare.forIn' fun c _ => ?_) fun _ => ?_
            · refine Hoare.bind' (ih.expr c) fun v => Hoare.pre ?_ fun _ h => h.1
              split
              · exact Hoare.pure' fun _ h => h
              · exact Hoare.bind' (R := fun _ _ => False) (Hoare.raise' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
              · exact stuckThen_h fun _ h => h
            refine Hoare.bind' (Hoare.mapM' (I := SF) (R := Fits) fun p _ => readVar_h) fun finals => ?_
            exact Hoare.pure' fun _ ⟨hs, _, hf⟩ => ⟨hs, fun w hw => hres w hw, hf⟩
          · refine Hoare.bind' (Hoare.forIn' fun c _ => ?_) fun _ => ?_
            · refine Hoare.bind' (ih.expr c) fun v => Hoare.pre ?_ fun _ h => h.1
              split
              · exact Hoare.pure' fun _ h => h
              · exact Hoare.bind' (R := fun _ _ => False) (Hoare.raise' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
              · exact stuckThen_h fun _ h => h
            refine Hoare.bind' (Hoare.mapM' (I := SF) (R := Fits) fun p _ => readVar_h) fun finals => ?_
            exact Hoare.pure' fun _ ⟨hs, _, hf⟩ => ⟨hs, fun w hw => hres w hw, hf⟩
        · exact stuckThen_h fun _ h => h.1
    | exit | next => first | exact stuckThen_h fun _ h => h.1 | exact stuckThen_h fun _ h => h
    | _ => exact Hoare.throw' fun _ h => h
  | ok u =>
    refine Hoare.pre (P := SF) ?_ fun _ h => h.1
    dsimp only
    split
    · refine Hoare.bind' (R := fun res s => SF s ∧ ∀ w, res = some w → Fits w)
        (Hoare.pure' fun _ h => ⟨h, fun _ hw => by cases hw⟩) fun res => ?_
      refine Hoare.withFact fun hres => Hoare.pre (P := SF) ?_ fun _ h => h.1
      split
      · rename_i v
        refine Hoare.bind' (declare_h (hres v rfl)) fun _ => ?_
        refine Hoare.bind' (Hoare.forIn' fun c _ => ?_) fun _ => ?_
        · refine Hoare.bind' (ih.expr c) fun v => Hoare.pre ?_ fun _ h => h.1
          split
          · exact Hoare.pure' fun _ h => h
          · exact Hoare.bind' (R := fun _ _ => False) (Hoare.raise' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
          · exact stuckThen_h fun _ h => h
        refine Hoare.bind' (Hoare.mapM' (I := SF) (R := Fits) fun p _ => readVar_h) fun finals => ?_
        exact Hoare.pure' fun _ ⟨hs, _, hf⟩ => ⟨hs, fun w hw => hres w hw, hf⟩
      · refine Hoare.bind' (Hoare.forIn' fun c _ => ?_) fun _ => ?_
        · refine Hoare.bind' (ih.expr c) fun v => Hoare.pre ?_ fun _ h => h.1
          split
          · exact Hoare.pure' fun _ h => h
          · exact Hoare.bind' (R := fun _ _ => False) (Hoare.raise' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
          · exact stuckThen_h fun _ h => h
        refine Hoare.bind' (Hoare.mapM' (I := SF) (R := Fits) fun p _ => readVar_h) fun finals => ?_
        exact Hoare.pure' fun _ ⟨hs, _, hf⟩ => ⟨hs, fun w hw => hres w hw, hf⟩
    · exact stuckThen_h fun _ h => h

omit ih in
theorem liftExcept_h {α : Type} {r : Except Signal α} :
    Hoare (fun s => SF s ∧ match r with | .ok _ => True | .error e => SigFits e) (liftExcept r)
      (fun _ s => SF s ∧ True) SE := by
  cases r with
  | ok u => exact Hoare.pure' fun _ h => ⟨h.1, trivial⟩
  | error e => exact Hoare.throw' fun _ h => h

omit ih in
theorem liftExcept_h' {r : Except Signal Unit} :
    Hoare (fun s => SF s ∧ ∀ e, r = .error e → SigFits e) (liftExcept r) (fun _ s => SF s ∧ True) SE :=
  Hoare.pre Hoare.liftExcept' fun _ h => by
    rcases r with e | u
    · exact ⟨h.1, h.2 e rfl⟩
    · exact ⟨h.1, trivial⟩

omit ih in
theorem withExit_h {h : String} {r : Except Signal Unit} :
    Hoare (fun s => SF s ∧ ∀ e, r = .error e → SigFits e)
      (withExit (releaseId cx) Val.handles h r) (fun _ s => SF s ∧ True) SE := by
  rcases withExit_cases (releaseId cx) Val.handles h r with ⟨_, he⟩ | ⟨p, rfl, he⟩ | ⟨_, he⟩ <;> rw [he]
  · exact liftExcept_h'
  · unfold withUnwind
    refine Hoare.bind' (Hoare.keep (Hoare.post lookup_h fun _ _ h => h.1)) fun b => ?_
    refine Hoare.bind' (Hoare.pre releaseUnwind_h fun _ h => ⟨h.1, h.2 _ rfl⟩) fun p' => ?_
    exact Hoare.throw' fun _ h => h
  · unfold withNormal
    refine Hoare.bind' (Hoare.keep (Hoare.post lookup_h fun _ _ h => h.1)) fun b => ?_
    refine Hoare.bind' (Hoare.keep releaseAll_h) fun q => ?_
    refine Hoare.withFact fun hr => ?_
    cases q with
    | none => exact Hoare.pre liftExcept_h' fun _ h => ⟨h.1.1, hr⟩
    | some q =>
      dsimp only
      split
      · refine Hoare.bind' (Hoare.pre releaseUnwind_h fun _ h => ⟨h.1.1, h.1.2 _ rfl⟩) fun _ => ?_
        exact Hoare.throw' fun _ h => h
      · exact Hoare.throw' fun _ h => ⟨h.1.1, h.1.2 _ rfl⟩

omit ih in
theorem withExit_hG {step : α → M (Option Panic)} {UF : α → Prop} {units : Val → List α}
    (hst : StepFits step UF) (hu : ∀ v, Fits v → ∀ u ∈ units v, UF u) {h : String} {r : Except Signal Unit} :
    Hoare (fun s => SF s ∧ ∀ e, r = .error e → SigFits e)
      (withExit step units h r) (fun _ s => SF s ∧ True) SE := by
  have hb : ∀ b : Binding, (∀ v, b.val = some v → Fits v) → ∀ u ∈ (b.val.map units).getD [], UF u := by
    intro b hb u hu'
    cases hbv : b.val with
    | none => rw [hbv] at hu'; cases hu'
    | some w => rw [hbv] at hu'; exact hu w (hb w hbv) u hu'
  rcases withExit_cases step units h r with ⟨_, he⟩ | ⟨p, rfl, he⟩ | ⟨_, he⟩ <;> rw [he]
  · exact liftExcept_h'
  · unfold withUnwind
    refine Hoare.bind' (Hoare.keep lookup_h) fun b => ?_
    refine Hoare.pre (P := fun s => (SF s ∧ p.PFits) ∧ ∀ u ∈ (b.val.map units).getD [], UF u) ?_
      fun _ h => ⟨⟨h.1.1, h.2 _ rfl⟩, hb b h.1.2⟩
    refine Hoare.assume fun hus => ?_
    exact Hoare.bind' (releaseUnwind_hG hst hus) fun _ => Hoare.throw' fun _ h => h
  · unfold withNormal
    refine Hoare.bind' (Hoare.keep lookup_h) fun b => ?_
    refine Hoare.pre (P := fun s => (SF s ∧ ∀ e, r = .error e → SigFits e) ∧
      ∀ u ∈ (b.val.map units).getD [], UF u) ?_ fun _ h => ⟨⟨h.1.1, h.2⟩, hb b h.1.2⟩
    refine Hoare.assume fun hus => ?_
    refine Hoare.withFact fun hr => ?_
    refine Hoare.bind' (Hoare.keep (releaseAll_hG hst hus)) fun q => ?_
    cases q with
    | none => exact Hoare.pre liftExcept_h' fun _ h => ⟨h.1.1, hr⟩
    | some q =>
      dsimp only
      split
      · rename_i v _
        have hfv : Fits v := hr _ rfl
        refine Hoare.bind' (Hoare.pre (releaseUnwind_hG hst (hu v hfv)) fun _ h => ⟨h.1.1, h.1.2 _ rfl⟩)
          fun _ => ?_
        exact Hoare.throw' fun _ h => h
      · exact Hoare.throw' fun _ h => ⟨h.1.1, h.1.2 _ rfl⟩

theorem rel_succ : ∀ fn vs, (∀ v ∈ vs, Fits v) → Hoare SF (callRelease cx (n + 1) fn vs)
    (fun q s => SF s ∧ ∀ p, q = some p → p.PFits) SE := by
  intro fn vs hvs
  have hst : StepFits (relStepOf cx (callRelease cx n)) UFits := relStepOf_h ih.rel
  rw [callRelease]
  split
  · exact stuckThen_h fun _ h => h
  refine Hoare.bind' Hoare.get' fun st => ?_
  split
  · exact Hoare.map' (Hoare.conseq (releaseUnwind_hG hst (relUnitsList_fits hvs))
      (fun _ h => ⟨h.1, trivial⟩) (fun _ _ h => ⟨h.1, fun p hp => by cases hp; exact h.2⟩) (fun _ _ h => h))
  refine Hoare.frameCall' (fun s0 h0 _ => ?_) (fun _ h _ => ⟨h.1, trivial⟩)
  refine Hoare.conseq (P := SF) (E := SE)
    (Q := fun (q : Option Panic) s => SF s ∧ ∀ p, q = some p → p.PFits)
    ?_ (fun _ h => by subst h; exact EnvFits.nil) (fun _ _ h => ⟨h0.1, h.2⟩) (fun _ _ h => ⟨h0.1, h.2⟩)
  refine Hoare.bind' (Hoare.pre bindRelease_h fun _ h => ⟨h, hvs⟩) fun _ => ?_
  refine Hoare.bind' (Hoare.attempt' (Q := fun r s => SF s ∧ match r with
      | .ok _ => True | .error e => SigFits e)
    (Hoare.post (ih.block fn.body) fun _ _ h => ⟨h, trivial⟩)) fun rb => ?_
  cases rb with
  | ok u =>
    refine Hoare.pre (P := SF) ?_ fun _ h => h.1
    dsimp only
    refine Hoare.bind' (Hoare.forIn' fun q _ => ?_) fun _ => Hoare.pure' fun _ h => ⟨h, fun _ hp => by cases hp⟩
    refine Hoare.bind' (Hoare.post lookup_h fun _ _ h => h.1) fun b => ?_
    split
    · exact stuckThen_h fun _ h => h
    · exact Hoare.pure' fun _ h => h
  | error e =>
    cases e with
    | panic p =>
      dsimp only
      refine Hoare.bind' (Hoare.keep liveOwnedUnits_h) fun us => ?_
      refine Hoare.pre (P := fun s => (SF s ∧ p.PFits) ∧ ∀ u ∈ us, UFits u) ?_
        fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩
      refine Hoare.assume fun hus => ?_
      exact Hoare.map' (Hoare.post (releaseUnwind_hG hst hus) fun _ _ h => ⟨h.1, fun p hp => by cases hp; exact h.2⟩)
    | ret v => exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
    | exit => exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
    | next => exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
    | _ => exact Hoare.throw' fun _ h => h

omit ih in
theorem findSome_fits {arms : List (Pat × List Stmt)} {v pv : Val} {x : String} {body : List Stmt}
    (hv : Fits v)
    (h : arms.findSome? (fun (p, body) => (matchPat p v).map (·, body)) = some (some (x, pv), body)) :
    Fits pv := by
  obtain ⟨⟨p, b⟩, _, hp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
  obtain ⟨m, hm, rfl, -⟩ := hp
  exact matchPat_fits hv hm

omit ih in
theorem splitOwner_fits {t : Ty} {v : Val} {arm : (Ty × Val) ⊕ Option Val}
    (hv : Fits v) (h : splitOwner t v = some arm) :
    match arm with
    | .inl (_, w) => Fits w
    | .inr w => ∀ u, w = some u → Fits u := by
  unfold splitOwner at h
  cases hf : fallibleOwner t with
  | none => simp [hf] at h
  | some pair =>
      obtain ⟨a, e⟩ := pair
      simp only [hf, bind, Option.bind] at h
      split at h
      · cases h; cases hv; assumption
      · cases h; intro u hu; cases hu
      · cases h; cases hv with
        | tagged _ _ hp =>
          cases hp with
          | record _ _ hs => exact hs ("value", _) (.head _)
      · cases h; intro u hu; cases hu
        cases hv with
        | tagged _ _ hp =>
          cases hp with
          | record _ _ hs => exact hs ("error", _) (.head _)
      · cases h

theorem stmt_succ :
    ∀ st, Hoare SF (execStmt cx (n + 1) st) (fun _ => SF) SE := by
  intro st
  cases st with
  | decl x t e =>
      rw [execStmt]
      refine Hoare.bind' (ih.expr e) fun v0 => ?_
      refine Hoare.bind' (Hoare.assume fun hv => conform_h hv) fun v => ?_
      refine Hoare.bind' (Hoare.keep (R := Fits v) (checkPos_h t v)) fun _ => ?_
      exact Hoare.assume fun hv => declare_h hv
  | assign x e =>
      rw [execStmt]
      refine Hoare.bind' (Hoare.post lookup_h fun _ _ h => h.1) fun b => ?_
      dsimp only
      split
      · rename_i t _
        split
        · exact stuckThen_h fun _ h => h
        · refine Hoare.bind' (ih.expr e) fun v0 => ?_
          refine Hoare.bind' (Hoare.assume fun hv => conform_h hv) fun v => ?_
          refine Hoare.bind' (Hoare.keep (R := Fits v) (checkPos_h t v)) fun _ => ?_
          exact Hoare.assume fun hv => setVal_h fun w hw => by cases hw; exact hv
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | loanCall f args =>
      rw [execStmt]
      refine Hoare.bind' findFn_h fun fn => ?_
      refine Hoare.bind' checkModes_h fun _ => ?_
      refine Hoare.bind' (ih.callArgs args) fun vs => ?_
      dsimp only
      refine Hoare.bind' (Hoare.attempt' (Q := fun r s => SF s ∧ match r with
          | .ok p => ∀ v ∈ p.2, Fits v | .error e => SigFits e)
        (Hoare.assume fun hv => Hoare.post (ih.call fn vs hv) fun _ _ h => ⟨h.1, h.2.2⟩)) fun r => ?_
      cases r with
      | ok p =>
          obtain ⟨res, finals⟩ := p
          dsimp only
          refine Hoare.withFact fun hfin => ?_
          refine Hoare.bind' (Hoare.forIn' (I := fun s => SF s ∧ ∀ v ∈ finals, Fits v) fun xv hxv => ?_)
            fun _ => Hoare.pure' fun _ h => h.1
          have hw : Fits xv.2 := hfin xv.2 (List.of_mem_zip hxv).2
          refine Hoare.keep (R := ∀ v ∈ finals, Fits v) ?_
          refine Hoare.bind' (Hoare.post lookup_h fun _ _ h => h.1) fun b => ?_
          split
          · refine Hoare.bind' (conform_h hw) fun w' => ?_
            refine Hoare.bind' (Hoare.assume fun hw' => setVal_h fun u hu => by cases hu; exact hw') fun _ => ?_
            exact Hoare.pure' fun _ h => h
          · exact stuckThen_h fun _ h => h
      | error e =>
          dsimp only
          cases e with
          | panic p =>
              refine Hoare.withFact fun hp => ?_
              refine Hoare.bind' (Hoare.keep (R := SigFits (.panic p))
                (Hoare.forIn' fun x _ => Hoare.bind' (setVal_h fun _ h => by cases h) fun _ => Hoare.pure' fun _ h => h)) fun _ => ?_
              exact Hoare.throw' fun _ h => ⟨h.1, h.2⟩
          | _ => exact Hoare.throw' fun _ h => h
  | cond c t f =>
      rw [execStmt]
      refine Hoare.bind' (ih.expr c) fun v => Hoare.pre ?_ fun _ h => h.1
      split
      · exact Hoare.post (withScope_h (R := fun _ => True) (Hoare.post (ih.block t) fun _ _ h => ⟨h, trivial⟩)) fun _ _ h => h.1
      · exact Hoare.post (withScope_h (R := fun _ => True) (Hoare.post (ih.block f) fun _ _ h => ⟨h, trivial⟩)) fun _ _ h => h.1
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | case scr arms =>
      rw [execStmt]
      refine Hoare.bind' (ih.expr scr) fun v => ?_
      split
      · rename_i bound body hfs
        refine Hoare.withFact fun hv => Hoare.pre ?_ fun _ h => h.1
        refine Hoare.post (withScope_h (R := fun _ => True) ?_) fun _ _ h => h.1
        dsimp only
        split
        · rename_i x pv
          exact Hoare.bind' (declare_h (findSome_fits hv hfs)) fun _ =>
            Hoare.post (ih.block body) fun _ _ h => ⟨h, trivial⟩
        · exact Hoare.post (ih.block body) fun _ _ h => ⟨h, trivial⟩
      · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
  | «while» c invs body => rw [execStmt]; exact ih.loop c invs body
  | exit => rw [execStmt]; exact Hoare.throw' fun _ h => ⟨h, trivial⟩
  | next => rw [execStmt]; exact Hoare.throw' fun _ h => ⟨h, trivial⟩
  | ret e =>
      rw [execStmt]
      exact Hoare.bind' (ih.expr e) fun v => Hoare.throw' fun _ h => ⟨h.1, h.2⟩
  | panic e r site =>
      rw [execStmt]
      unfold payloadAt
      exact Hoare.bind' (ih.expr e) fun v => by
        rcases payloadSig_cases r v with hp | ⟨m, hp⟩ | ⟨_, hp⟩ <;> rw [hp]
        · exact Hoare.throw' fun _ h => ⟨h.1, by simpa [SigFits, Panic.PFits] using h.2⟩
        · exact Hoare.throw' fun _ h => ⟨h.1, trivial⟩
        · exact Hoare.throw' fun _ h => ⟨h.1, by simp [SigFits, Panic.PFits]⟩
  | raise g =>
      rw [execStmt]; unfold raise
      exact Hoare.throw' fun _ h => ⟨h, trivial⟩
  | «try» body handlers =>
      rw [execStmt]
      refine Hoare.bind' (Hoare.attempt' (Q := fun r s => SF s ∧ match r with
          | .ok _ => True | .error e => SigFits e)
        (withScope_h (R := fun _ => True) (Hoare.post (ih.block body) fun _ _ h => ⟨h, trivial⟩))) fun r => ?_
      cases r with
      | ok u => exact Hoare.pure' fun _ h => h.1
      | error e =>
          cases e with
          | panic p =>
              dsimp only
              split
              · rename_i c x hbody _
                refine Hoare.withFact fun hp => Hoare.pre ?_ fun _ h => h.1
                refine Hoare.post (withScope_h (R := fun _ => True) ?_) fun _ _ h => h.1
                exact Hoare.bind' (declare_h (handlerPayload_fits (c := c) hp)) fun _ =>
                  Hoare.post (ih.block hbody) fun _ _ h => ⟨h, trivial⟩
              · exact Hoare.throw' fun _ h => h
          | _ => exact Hoare.throw' fun _ h => h
  | «with» h t e body =>
      rw [execStmt]
      refine Hoare.bind' (ih.expr e) fun v0 => ?_
      refine Hoare.withFact fun hv0 => Hoare.pre ?_ fun _ h => h.1
      refine Hoare.bind' (conform_h hv0) fun v => ?_
      refine Hoare.withFact fun hv => Hoare.pre ?_ fun _ h => h.1
      refine Hoare.bind' moveAll_h fun _ => ?_
      · refine Hoare.post (withScope_h (R := fun _ => True) ?_) fun _ _ h => h.1
        refine Hoare.bind' (declare_h hv) fun _ => ?_
        refine Hoare.bind' (Hoare.attempt' (Q := fun r s => SF s ∧ match r with
            | .ok _ => True | .error e => SigFits e)
          (Hoare.post (ih.block body) fun _ _ h => ⟨h, trivial⟩)) fun r => ?_
        exact Hoare.pre (withExit_hG (relStepOf_h ih.rel) fun _ hv => relUnits_fits hv)
          fun _ h => ⟨h.1, fun e he => by subst he; exact h.2⟩
  | move dst src =>
      rw [execStmt]
      refine Hoare.bind' lookup_h fun b => ?_
      split
      · rename_i v hv
        refine Hoare.withFact fun hb => Hoare.pre ?_ fun _ h => h.1
        exact Hoare.bind' (declare_h (hb v hv)) fun _ => setVal_h fun _ h => by cases h
      · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
  | release h =>
      rw [execStmt]
      refine Hoare.bind' lookup_h fun b => ?_
      refine Hoare.withFact fun hb => Hoare.pre ?_ fun _ h => h.1
      split
      · rename_i w hw
        have releaseAll_h := releaseAll_hG (relStepOf_h (cx := cx) ih.rel) (relUnits_fits (p := cx.prog) (hb w hw))
        dsimp only
        split
        · exact Hoare.bind' releaseAll_h fun q => Hoare.withFact fun hq =>
            Hoare.bind' (Hoare.keep (setVal_h fun _ h => by cases h)) fun _ => by
              cases q with
              | none => exact Hoare.pure' fun _ h => h.1
              | some p => exact Hoare.throw' fun _ h => ⟨h.1, h.2 p rfl⟩
        · exact Hoare.bind' (Hoare.stuck' fun _ h => ⟨h, trivial⟩) fun _ => Hoare.bind' releaseAll_h fun q =>
            Hoare.withFact fun hq => Hoare.bind' (Hoare.keep (setVal_h fun _ h => by cases h)) fun _ => by
              cases q with
              | none => exact Hoare.pure' fun _ h => h.1
              | some p => exact Hoare.throw' fun _ h => ⟨h.1, h.2 p rfl⟩
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩

  | mapRelease m k =>
      rw [execStmt]
      refine Hoare.bind' (Hoare.post (ih.expr k) fun _ _ h => h.1) fun kv => ?_
      refine Hoare.bind' lookup_h fun b => ?_
      refine Hoare.withFact fun hb => Hoare.pre ?_ fun _ h => h.1
      split
      · rename_i es hes
        split
        · exact Hoare.pure' fun _ h => h
        · rename_i w rest hr
          obtain ⟨hw, hrest⟩ := removeEntry_fits (hb _ hes) hr
          refine Hoare.bind' (setVal_h fun _ h => by cases h; exact hrest) fun _ => ?_
          refine Hoare.bind' (releaseAll_hG (relStepOf_h (cx := cx) ih.rel)
            (relUnits_fits (p := cx.prog) hw)) fun q => ?_
          cases q with
          | none => exact Hoare.pure' fun _ h => h.1
          | some p => exact Hoare.throw' fun _ h => ⟨h.1, h.2 p rfl⟩
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | mapClear m =>
      rw [execStmt]
      refine Hoare.bind' lookup_h fun b => ?_
      refine Hoare.withFact fun hb => Hoare.pre ?_ fun _ h => h.1
      split
      · rename_i es hes
        refine Hoare.bind' (setVal_h fun _ h => by cases h; exact Fits.map [] (Nat.zero_le _) (by simp) (by simp)) fun _ => ?_
        refine Hoare.bind' (releaseAll_hG (relStepOf_h (cx := cx) ih.rel)
          (relUnits_fits (p := cx.prog) (hb _ hes))) fun q => ?_
        cases q with
        | none => exact Hoare.pure' fun _ h => h.1
        | some p => exact Hoare.throw' fun _ h => ⟨h.1, h.2 p rfl⟩
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | mapPut m k x =>
      rw [execStmt]
      refine Hoare.bind' (ih.expr k) fun k0 => Hoare.withFact fun hk0 => Hoare.pre ?_ fun _ h => h.1
      refine Hoare.bind' lookup_h fun b => ?_
      refine Hoare.withFact fun hb => Hoare.pre ?_ fun _ h => h.1
      split
      · rename_i es hes
        split
        rotate_left
        · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
        rename_i kt _ _
        refine Hoare.bind' (conform_h (t := kt) hk0) fun kv => ?_
        refine Hoare.withFact fun hkv => Hoare.pre ?_ fun _ h => h.1
        refine Hoare.bind' lookup_h fun bx => ?_
        refine Hoare.withFact fun hbx => Hoare.pre ?_ fun _ h => h.1
        split
        · rename_i v hv
          have hvf := hbx _ hv
          split
          · refine Hoare.bind' (evalPrim_h (op := .insert) (vs := [.map es, kv, v]) ?_) fun mv => ?_
            · intro w hw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl
              · exact hb _ hes
              · exact hkv
              · exact hvf
            refine Hoare.withFact fun hmv => Hoare.pre ?_ fun _ h => h.1
            exact Hoare.bind' (setVal_h fun _ h => by cases h) fun _ => setVal_h fun _ h => by cases h; exact hmv
          · rename_i w rest hr
            obtain ⟨hw, _⟩ := removeEntry_fits (hb _ hes) hr
            refine Hoare.bind' (setVal_h fun _ h => by cases h) fun _ => ?_
            refine Hoare.bind' (setVal_h fun _ h => by cases h; exact replaceEntry_fits (hb _ hes) hkv hvf) fun _ => ?_
            refine Hoare.bind' (releaseAll_hG (relStepOf_h (cx := cx) ih.rel)
              (relUnits_fits (p := cx.prog) hw)) fun q => ?_
            cases q with
            | none => exact Hoare.pure' fun _ h => h.1
            | some p => exact Hoare.throw' fun _ h => ⟨h.1, h.2 p rfl⟩
        · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | mapMerge a b f =>
      rw [execStmt]
      refine Hoare.bind' lookup_h fun ba => ?_
      split
      · refine Hoare.pre ?_ fun _ h => h.1
        refine Hoare.bind' lookup_h fun bb => ?_
        refine Hoare.withFact fun hbb => Hoare.pre ?_ fun _ h => h.1
        split
        · rename_i esb hesb
          refine Hoare.bind' findFn_h fun fn => ?_
          have tail : Hoare SF (do
              mergeAll a b (fun k va vb => do
                  let (r, _) ← callFn cx n fn [k, va, vb]
                  match r with
                  | some v => pure v
                  | none => stuck s!"{f} returns no value")
                (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) esb
              setVal b none) (fun _ => SF) SE := by
            refine Hoare.bind' (mergeAll_h (fun k va vb hk hva hvb => ?_) (relStepOf_h (cx := cx) ih.rel)
              (fun _ hv => relUnits_fits hv) esb (hbb _ hesb)) fun _ => setVal_h fun _ h => by cases h
            refine Hoare.bind' (ih.call fn [k, va, vb] ?_) fun rp => ?_
            · intro w hw
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl
              · exact hk
              · exact hva
              · exact hvb
            obtain ⟨r, fin⟩ := rp
            cases r with
            | some w => exact Hoare.pure' fun _ h => ⟨h.1, h.2.1 _ rfl⟩
            | none => exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
          dsimp only
          split
          · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ h => ⟨h, trivial⟩) fun _ _ h => h.elim
          · exact tail
        · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
      · exact Hoare.stuck' fun _ h => ⟨h.1, trivial⟩
  | withMatch src x success error failure =>
      rw [execStmt]
      refine Hoare.bind' lookup_h fun b => ?_
      refine Hoare.withFact fun hb => Hoare.pre ?_ fun _ h => h.1
      split
      · split
        · rename_i v hv
          split
          · rename_i arm hs
            have ha := splitOwner_fits (hb v hv) hs
            refine Hoare.bind' (setVal_h fun _ h => by cases h) fun _ => ?_
            cases arm with
            | inl payload =>
                obtain ⟨ty, w⟩ := payload
                refine Hoare.post (withScope_h (R := fun _ => True) ?_) fun _ _ h => h.1
                refine Hoare.bind' (declare_h ha) fun _ => ?_
                refine Hoare.bind' (Hoare.attempt' (Q := fun r s => SF s ∧ match r with
                    | .ok _ => True | .error e => SigFits e)
                  (Hoare.post (ih.block success) fun _ _ h => ⟨h, trivial⟩)) fun r => ?_
                exact Hoare.pre (withExit_hG (relStepOf_h ih.rel) fun _ hv => relUnits_fits hv)
                  fun _ h => ⟨h.1, fun e he => by subst he; exact h.2⟩
            | inr err =>
                refine Hoare.post (withScope_h (R := fun _ => True) ?_) fun _ _ h => h.1
                split
                · exact Hoare.bind' (declare_h (ha _ rfl)) fun _ =>
                    Hoare.post (ih.block failure) fun _ _ h => ⟨h, trivial⟩
                · exact Hoare.post (ih.block failure) fun _ _ h => ⟨h, trivial⟩
                · exact Hoare.bind' (Hoare.stuck' fun _ h => ⟨h, trivial⟩) fun _ =>
                    Hoare.post (ih.block failure) fun _ _ h => ⟨h, trivial⟩
          · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
        · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | mapTake x m k body =>
      rw [execStmt]
      refine Hoare.bind' (Hoare.post (ih.expr k) fun _ _ h => h.1) fun kv => ?_
      refine Hoare.bind' lookup_h fun b => ?_
      refine Hoare.withFact fun hb => Hoare.pre ?_ fun _ h => h.1
      have tail : ∀ (ty : Ty) v, Fits v → Hoare SF (withScope do
          declare x (some (.opt ty)) v
          let r ← attempt (execBlock cx n body)
          withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) x r) (fun _ => SF) SE := by
        intro ty v hw
        refine Hoare.post (withScope_h (R := fun _ => True) ?_) fun _ _ h => h.1
        refine Hoare.bind' (declare_h hw) fun _ => ?_
        refine Hoare.bind' (Hoare.attempt' (Q := fun r s => SF s ∧ match r with
            | .ok _ => True | .error e => SigFits e)
          (Hoare.post (ih.block body) fun _ _ h => ⟨h, trivial⟩)) fun r => ?_
        exact Hoare.pre (withExit_hG (relStepOf_h ih.rel) fun _ hv => relUnits_fits hv)
          fun _ h => ⟨h.1, fun e he => by subst he; exact h.2⟩
      split
      · rename_i es hes
        split
        · split
          · rename_i w rest hr
            obtain ⟨hw, hrest⟩ := removeEntry_fits (hb _ hes) hr
            refine Hoare.bind' (setVal_h fun _ h => by cases h; exact hrest) fun _ => ?_
            exact tail _ _ (.some _ hw)
          · exact tail _ _ .none
        · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
      · exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | «opaque» es as w => rw [execStmt]; exact Hoare.stuck' fun _ h => ⟨h, trivial⟩
  | opaqueBlock b => rw [execStmt]; exact Hoare.stuck' fun _ h => ⟨h, trivial⟩

theorem block_succ : ∀ b, Hoare SF (execBlock cx (n + 1) b) (fun _ => SF) SE
  | [] => by simp only [execBlock]; exact Hoare.pure' fun _ h => h
  | s :: ss => by
      rw [execBlock]
      exact Hoare.bind' (ih.stmt s) fun _ => ih.block ss

end succ

theorem fitsAt_succ {cx : Ctx} (ho : OracleFits cx) {n : Nat} (ih : FitsAt cx n) : FitsAt cx (n + 1) where
  expr := expr_succ ih ho
  args := args_succ ih
  fields := fields_succ ih
  callArgs := callArgs_succ ih
  call := call_succ ih
  block := block_succ ih
  loop := loop_succ ih
  stmt := stmt_succ ih
  rel := rel_succ ih

/-- **Every run keeps values fitting `MAX_LENGTH`.** -/
theorem fitsAt {cx : Ctx} (ho : OracleFits cx) : ∀ n, FitsAt cx n
  | 0 => fitsAt_zero cx
  | n + 1 => fitsAt_succ ho (fitsAt ho n)

/-- `RunFits` (the premise of `peval_sound`) holds whenever the gateways
return values that fit. -/
theorem runFits {cx : Ctx} (ho : OracleFits cx) : RunFits cx := by
  intro n e s v s' hf h
  have := (fitsAt ho n).expr e s hf
  rw [h] at this
  exact this.2

end Core
