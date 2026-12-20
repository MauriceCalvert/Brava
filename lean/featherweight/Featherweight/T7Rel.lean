/-
Featherweight Brava — T7 for release calls (LEAN-RELEASE-BODY).

`callRelease` runs a record's declared `release` function on the record's field values: a frame
binds each parameter to its argument (`bindRelease`), and the body runs there. The proof layer
analysed the body from the parameters' declared types (`proveFn`, `stRel`) and `Check` checked it
in the release frame's environment (`checkReleaseFn`, `releaseEnv`), so when the arguments are of
the parameter types (`UnitOK7`) the frame satisfies the statement invariant at entry and the body
raises no logic panic (`BlockOK`). A release call's answer is then the body's panic, or
`StackExhausted` with no headroom, a resource group; the releases during its unwind add only
suppressed panics (`releaseUnwind_postG`). `relOK_succ` is the release case of the T7 induction.

This file also holds what `checkReleaseFn` establishes (`RelFnOK`) and the release frame's
environment (`releaseEnv`), which the T1/T2 proof (`T1Rel`) uses as well.
-/
import Featherweight.CallProof

namespace Core

open Core.Proof

/-- Every declared `release` function of the program passed `checkReleaseFn`. -/
def RelChecked (p : Program) : Prop := ∀ fn ∈ p.fns, fn.releases.isSome → checkReleaseFn p fn = .ok ()

/-! ## What `checkReleaseFn` establishes -/

/-- The role a release function's parameter has in its body (`releaseEnv`). -/
def relRole (q : Param) : Role := if q.ty.hasHandle then .withOwner else .readOnly

theorem relRole_owner {q : Param} : relRole q = .withOwner ↔ q.ty.hasHandle = true := by
  unfold relRole; cases q.ty.hasHandle <;> simp

structure RelFnOK (p : Program) (fn : Fn) : Prop where
  names : (fn.params.map (·.name)).Nodup
  nores : ∀ q ∈ fn.params, q.name ≠ "result"
  result : fn.result = none
  params : ∀ q ∈ fn.params, q.isMutable = false ∧ q.ty.hasPosition = false ∧ relTyOk p q.ty = true
  noFn : ∀ q ∈ fn.params, q.ty.hasFn = false
  body : ∃ r, checkBlock { prog := p, fn := fn } (releaseEnv [] fn.params) fn.body = .ok r ∧
    ∀ Γ', r = some Γ' → ∀ q ∈ fn.params, q.ty.hasHandle = true →
      ∃ vi, Γ'.lookup q.name = some vi ∧ vi.dead = true

theorem checkReleaseFn_spec {p : Program} {fn : Fn} (h : checkReleaseFn p fn = .ok ()) : RelFnOK p fn := by
  unfold checkReleaseFn at h
  dsimp only at h
  have F : ∀ {α β : Type} (m : String) (k : α → C β) (b : β), (fail m >>= k : C β) ≠ .ok b := by
    intro α β m k b h; simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  split at h
  · exact (F _ _ _ h).elim
  rename_i hdup
  have hnodup := nodup_of_eraseDups_length _ (fn.params.map (·.name)) (Nat.le_refl _) (by
      revert hdup
      generalize (fn.params.map (·.name)).eraseDups.length = a
      generalize (fn.params.map (·.name)).length = b
      intro h; simpa using h)
  split at h
  · exact (F _ _ _ h).elim
  rename_i hres
  split at h
  rotate_left
  · exact (F _ _ _ h).elim
  rename_i hshape
  split at h
  rotate_left
  · exact (F _ _ _ h).elim
  rename_i hps
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hshape
  have hres' : ∀ x ∈ fn.params, ¬x.name = "result" := by simpa using hres
  rw [except_bind_eq_ok] at h
  obtain ⟨r, hcb, h⟩ := h
  refine ⟨hnodup, fun q hq => hres' q hq, hshape.1.1, fun q hq => ?_, fun q hq => ?_, ⟨r, hcb, fun Γ' hr q hq hh => ?_⟩⟩
  · have := List.all_eq_true.mp hps q hq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1.1.1, this.1.1.2, this.2⟩
  · have := List.all_eq_true.mp hps q hq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.2
  · subst hr
    dsimp only at h
    split at h
    rotate_left
    · simp [fail, throw, throwThe, MonadExceptOf.throw] at h
    rename_i hall
    have := List.all_eq_true.mp hall q hq
    simp only [hh, Bool.not_true, Bool.false_or, Option.any_eq_true] at this
    obtain ⟨vi, hl, hd⟩ := this
    exact ⟨vi, hl, hd⟩

/-! ## The release frame's environment -/

theorem positionOk_of_free {t : Ty} (h : t.hasPosition = false) : t.positionOk = true := by
  unfold Ty.positionOk
  split
  · simp [Ty.hasPosition] at h
  · simp [Ty.hasPosition] at h
  · simp [h]

theorem releaseEnv_cons (Γ0 : Env) (q : Param) (qs : List Param) :
    releaseEnv Γ0 (q :: qs) = releaseEnv ((q.name, ⟨q.ty, relRole q, false⟩) :: Γ0) qs := rfl

theorem releaseEnv_lookup_out : ∀ (qs : List Param) (Γ0 : Env) {x : String}, x ∉ qs.map (·.name) →
    (releaseEnv Γ0 qs).lookup x = Γ0.lookup x
  | [], _, _, _ => rfl
  | q :: qs, Γ0, x, hx => by
      simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [releaseEnv_cons, releaseEnv_lookup_out qs _ hx.2, lookup_cons_ne hx.1]

theorem releaseEnv_lookup : ∀ (qs : List Param) (Γ0 : Env), (qs.map (·.name)).Nodup → ∀ q ∈ qs,
    (releaseEnv Γ0 qs).lookup q.name = some ⟨q.ty, relRole q, false⟩
  | [], _, _, _, hq => by cases hq
  | q' :: qs, Γ0, hnd, q, hq => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rw [releaseEnv_cons]
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [releaseEnv_lookup_out qs _ hnd.1]; simp
      · exact releaseEnv_lookup qs _ hnd.2 q hq


/-- One step of `bindRelease`. -/
def brBody (x : Param × Val) (_ : PUnit) : M (ForInStep PUnit) :=
  match x with
  | (p, v) => do
    declare p.name (some p.ty) v
    pure (ForInStep.yield PUnit.unit)

theorem bindRelease_eq (fn : Fn) (vs : List Val) :
    bindRelease fn vs = (do forIn (fn.params.zip vs) PUnit.unit brBody; pure ()) := by
  unfold bindRelease; rfl


/-! ## The release frame (T7) -/

/-- What `checkReleaseFn` and `proveFn` give every `release` function of the program. -/
def RelFnsOK (cx : Ctx) : Prop :=
  ∀ fn ∈ cx.prog.fns, fn.releases.isSome = true → checkReleaseFn cx.prog fn = .ok () ∧ RelProven cx.prog fn

/-- The analysis's state from `st0`, the parameters `ps` pushed in order (`stRel`). -/
def stRelGo (st0 : AState) (ps : List Param) : AState :=
  ps.foldl (fun st q => (q.name, q.ty, topOf q.ty) :: st) st0

theorem positionList_free {t : Ty} (h : t.hasPosition = false) : t.positionList? = none := by
  cases hp : t.positionList? with
  | none => rfl
  | some xs => rcases positionList_some hp with rfl | rfl <;> simp [Ty.hasPosition] at h

theorem nodup_shift {a : String} {l1 l2 : List String} (h : (a :: (l1 ++ l2)).Nodup) : (l1 ++ a :: l2).Nodup :=
  List.perm_middle.nodup_iff.mpr h

theorem nde_releaseEnv : ∀ (ps : List Param) (Γ0 : Env), (ps.map (·.name) ++ Γ0.map Prod.fst).Nodup →
    NDE (releaseEnv Γ0 ps)
  | [], Γ0, h => by simpa [releaseEnv, NDE] using h
  | q :: qs, Γ0, h => by
      rw [releaseEnv_cons]
      have h0 : (q.name :: (qs.map (·.name) ++ Γ0.map Prod.fst)).Nodup := by simpa using h
      exact nde_releaseEnv qs _ (by simpa only [List.map_cons] using nodup_shift h0)

/-- **Binding a release function's parameters establishes the invariant** of the release frame: the
analysis's state `stRel`, `Check`'s environment `releaseEnv`, and the bound arguments, of the
parameter types. -/
theorem br7 {pg : Program} :
    ∀ (ps : List Param) (vs : List Val) (st0 : AState) (Γ0 : Env) (e0 : List (String × Binding)),
    All2 (fun (q : Param) w => HasTy q.ty w ∧ Fits w) ps vs →
    (∀ q ∈ ps, q.ty.hasPosition = false ∧ q.ty.hasFn = false) →
    (ps.map (·.name) ++ Γ0.map Prod.fst).Nodup →
    SInv pg st0 Γ0 e0 →
    Hoare (fun s => s.env = e0) (forIn (ps.zip vs) PUnit.unit brBody)
      (fun _ s => SInv pg (stRelGo st0 ps) (releaseEnv Γ0 ps) s.env) (fun e _ => RelQuiet e)
  | [], _, st0, Γ0, e0, .nil, _, _, hS => by
      simp only [List.zip_nil_left, List.forIn_nil]
      exact Hoare.pure' fun s h => by rw [h]; exact hS
  | q :: qs, _, st0, Γ0, e0, .cons (b := v) (bs := vs) ⟨hhq, hfq⟩ hw, hq, hnd, hS => by
      have h0 : (q.name :: (qs.map (·.name) ++ Γ0.map Prod.fst)).Nodup := by simpa using hnd
      have hqΓ : q.name ∉ Γ0.map Prod.fst := fun h => (List.nodup_cons.mp h0).1 (List.mem_append_right _ h)
      have hqn : Γ0.lookup q.name = none := lookup_none_of_nodup hqΓ
      obtain ⟨hpos, hfn⟩ := hq q (.head _)
      rw [List.zip_cons_cons, List.forIn_cons]
      refine Hoare.bind' (R := fun r s1 => r = .yield PUnit.unit ∧
        SInv pg ((q.name, q.ty, topOf q.ty) :: st0) ((q.name, ⟨q.ty, relRole q, false⟩) :: Γ0) s1.env) ?_
        fun r => ?_
      · simp only [brBody]
        refine Hoare.bind' (R := fun _ s => SInv pg ((q.name, q.ty, topOf q.ty) :: st0)
          ((q.name, ⟨q.ty, relRole q, false⟩) :: Γ0) s.env) ?_ fun _ => Hoare.pure' fun s h => ⟨rfl, h⟩
        refine Hoare.intro fun s0 h0e => Hoare.conseq (declare_post (x := q.name) (ty := some q.ty) (v := v) s0)
          (fun _ h => h) (fun _ s hh => ?_) (fun e _ hh => ?_)
        · obtain ⟨hl, he⟩ := hh
          rw [he]; rw [h0e] at hl ⊢
          exact hS.push hqn hl (positionOk_of_free hpos) (topOf_conc hpos hhq hfq) hfq (.free hpos)
            (fun xs hxs => by rw [positionList_free hpos] at hxs; cases hxs)
            (fun xs _ hxs => by rw [positionList_free hpos] at hxs; cases hxs)
            (fun _ h => by cases h; rfl) (fun _ => hhq) (fun _ => rfl) (.free hfn)
        · obtain ⟨_, m, rfl⟩ := hh; exact .inr (.inl ⟨m, rfl⟩)
      refine Hoare.intro fun s1 ⟨hr, hS1⟩ => ?_
      subst hr
      dsimp only
      have ih := br7 qs vs _ _ s1.env hw (fun q' h => hq q' (.tail _ h))
        (by simpa only [List.map_cons] using nodup_shift h0) hS1
      exact Hoare.pre ih fun s h => by rw [h]

/-- **A release call raises no logic panic**, one fuel step up: its answer is its body's panic
(not a logic panic, by the body's soundness in the release frame) or `StackExhausted`, and the
releases during that panic's unwind keep its class. -/
theorem relOK_succ {cx : Ctx} {n : Nat} (hO : OracleTrusted cx) (hrf : RelFnsOK cx) (ihB : BlockOK cx n) :
    RelOK cx (n + 1) := by
  refine releaseId_t7 hO fun fn vs hU e0 => ?_
  obtain ⟨hmem, hrel, hall⟩ := hU
  obtain ⟨hchk, hprv⟩ := hrf fn hmem hrel
  have hC := checkReleaseFn_spec hchk
  have hlen : fn.params.length = vs.length := hall.length'
  rw [callRelease]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst e1
  by_cases hst : st.stack = 0
  · rw [if_pos hst]
    -- no headroom: `StackExhausted`, every unit of the arguments released during its unwind
    exact Hoare.map' (Hoare.conseq (releaseUnwind_postG (relStep_quiet cx n) e0 _ _)
      (fun s h => by subst h; exact h1)
      (fun p' _ h => ⟨h.1, fun p hp => by cases hp; rw [h.2]; decide⟩) (fun _ _ h => h))
  rw [if_neg hst]
  refine Hoare.frameCall' (fun s h _ => ?_) (fun s h hs => absurd (h ▸ hs) hst)
  subst h
  refine Hoare.conseq (Q := fun a _ => ∀ p, a = some p → p.cls ≠ .logic) (E := fun e _ => RelQuiet e) ?_
    (fun _ h => h) (fun _ _ h => ⟨h1, h⟩) (fun _ _ h => ⟨h1, h⟩)
  rw [bindRelease_eq]
  refine Hoare.bind' (R := fun _ s => SInv cx.prog (stRel fn) (releaseEnv [] fn.params) s.env)
    (Hoare.bind' (Hoare.conseq (br7 fn.params vs [] [] [] hall
      (fun q hq => ⟨(hC.params q hq).2.1, hC.noFn q hq⟩) (by simpa using hC.names) SInv.nil)
      (fun _ h => by subst h; rfl) (fun _ _ h => h) (fun _ _ h => h))
      fun _ => Hoare.pure' fun s h => h)
    fun _ => Hoare.intro fun sB hSB => ?_
  obtain ⟨f, hf⟩ := hprv
  obtain ⟨rb, hcb, _⟩ := hC.body
  have hB := ihB { prog := cx.prog, fn := fn } { prog := cx.prog, fn := fn } (.ofB (stRel fn)) (releaseEnv [] fn.params)
    sB fn.body f rb rfl rfl rfl hSB RelDom.fholds_nil (nde_releaseEnv fn.params [] (by simpa using hC.names)) hf hcb
  have hBH : Hoare (· = sB) (execBlock cx n fn.body)
      (fun a s => SPost cx.prog { prog := cx.prog, fn := fn } (.ofB (stRel fn)) (releaseEnv [] fn.params) sB.env
        fn.body f rb (.ok a, s))
      (fun e s => SPost cx.prog { prog := cx.prog, fn := fn } (.ofB (stRel fn)) (releaseEnv [] fn.params) sB.env
        fn.body f rb (.error e, s)) := by
    intro s hs
    subst hs
    revert hB
    generalize (ExceptT.run (execBlock cx n fn.body)).run s = p
    obtain ⟨r, s'⟩ := p
    cases r <;> exact id
  refine Hoare.bind' (Hoare.attempt' (Q := fun r s => SPost cx.prog { prog := cx.prog, fn := fn } (.ofB (stRel fn))
    (releaseEnv [] fn.params) sB.env fn.body f rb (r, s)) hBH) fun rb' => ?_
  cases rb' with
  | ok u =>
      dsimp only
      refine Hoare.pre (P := TT) ?_ (fun _ _ => trivial)
      refine Hoare.bind' (Hoare.forIn' (I := TT) fun q _ => ?_) fun _ => Hoare.pure' fun _ _ p hp => by cases hp
      refine Hoare.bind' lookup_rq fun b => ?_
      split
      · exact stuckThen_rq
      · exact Hoare.pure' fun _ h => h
  | error e =>
      cases e with
      | panic p =>
          dsimp only
          refine Hoare.intro fun sP hP => ?_
          have hn : p.cls ≠ .logic := hP.1
          refine Hoare.bind' (Hoare.pre liveOwnedUnits_rq fun _ _ => trivial) fun us => ?_
          refine Hoare.intro fun s2 _ => ?_
          exact Hoare.map' (Hoare.conseq (releaseUnwind_postG (relStep_quiet cx n) s2.env p us)
            (fun s h => by rw [h]) (fun _ _ h => fun p0 hp0 => by cases hp0; rw [h.2]; exact hn)
            (fun _ _ h => h.2))
      | ret v => exact stuck_rq
      | exit => exact stuck_rq
      | next => exact stuck_rq
      | fatal => exact Hoare.throw' fun _ _ => .inl rfl
      | stuck m => exact Hoare.throw' fun _ _ => .inr (.inl ⟨_, rfl⟩)
      | fuel => exact Hoare.throw' fun _ _ => .inr (.inr rfl)

/-- Release steps of fuel 0 are sound: a handle's step, or a call out of fuel. -/
theorem relOK_zero {cx : Ctx} (hO : OracleTrusted cx) : RelOK cx 0 := by
  refine releaseId_t7 hO fun fn vs _ e0 => ?_
  rw [callRelease]
  exact Hoare.throw' fun s h => ⟨h, .inr (.inr rfl)⟩

end Core
