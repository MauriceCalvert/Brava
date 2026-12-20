/-
Featherweight Brava — T1 and T2 for release calls (LEAN-RELEASE-BODY, README, "Release functions" D3, D6, D8).

`callRelease` runs a record's declared `release` function on the record's field values. Its frame
binds each parameter to its argument (`bindRelease`); a parameter whose type carries a handle is an
owner of the frame (`releaseEnv`, role `withOwner`), so `TInvN`'s owner accounting holds at entry with
the arguments' handles owned by the frame and the rest of the owner table outside it. The body is
checked (`checkReleaseFn`), so it is never stuck (`BlockOK1`); where it falls through every consumed
parameter is dead (the leak check), so the frame owns nothing; when it panics, the consumed
parameters still live are released during the unwind (`RelOK1` at the lower fuel). Either way the
call releases exactly its arguments' handles (`StepLive`), the analogue of `CPost1` for a call.
-/
import Featherweight.T1Call

namespace Core

open Core.Proof

/-! ## The release machinery at a fuel -/

/-- Release steps of fuel `n` (T1, T2): a unit fit for its step releases exactly its handles. -/
def RelOK1 (cx : Ctx) (n : Nat) : Prop :=
  StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n))

/-- The handles the consumed parameters hold, in parameter order. -/
def relOwned (env : List (String × Binding)) (qs : List Param) : List HandleId :=
  qs.flatMap fun q => ownerItem env (q.name, ⟨q.ty, relRole q, false⟩)

theorem ownedOf_releaseEnv (env : List (String × Binding)) : ∀ (qs : List Param) (Γ0 : Env),
    (ownedOf (releaseEnv Γ0 qs) env).Perm (relOwned env qs ++ ownedOf Γ0 env)
  | [], _ => by simp [releaseEnv, relOwned]
  | q :: qs, Γ0 => by
      rw [releaseEnv_cons]
      refine (ownedOf_releaseEnv env qs _).trans ?_
      unfold relOwned ownedOf
      rw [List.flatMap_cons, List.flatMap_cons]
      have := (List.perm_append_comm (l₁ := (qs.flatMap fun q => ownerItem env (q.name, ⟨q.ty, relRole q, false⟩)))
        (l₂ := ownerItem env (q.name, ⟨q.ty, relRole q, false⟩))).append_right (Γ0.flatMap (ownerItem env))
      simpa only [List.append_assoc] using this

/-- The owners of a point reached from the release frame are its parameters. -/
theorem ownedOf_ext_eq {K : Kills} {Γ Γ' : Env} {env : List (String × Binding)} (hext : Ext K Γ Γ')
    (hno : NoOwnerPushed Γ Γ') (hnd : NDE Γ') : ownedOf Γ' env = ownedOf Γ env := by
  obtain ⟨fr, m, rfl, a⟩ := hext
  rw [ownedOf_append]
  have hnames := a.rv_names
  have h1 : ownedOf fr env = [] := by
    refine ownedOf_nil_of fun x vi b hm hr _ => ?_
    exfalso
    have hl : (fr ++ m).lookup x = some vi := lookup_of_mem_nd hnd (List.mem_append_left _ hm)
    have hxm : x ∉ m.map Prod.fst := by
      intro hx
      unfold NDE at hnd
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 x (List.mem_map_of_mem (f := Prod.fst) hm) x hx rfl
    have hΓ : Γ.lookup x = none := lookup_none_of_nodup (by rw [← hnames]; exact hxm)
    exact hno x vi hl hΓ hr
  rw [h1, List.nil_append]
  exact ownedOf_same (a.imp fun _ _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩)

/-! ## Binding the parameters -/

/-- **Binding a release function's parameters keeps the invariant**: each consumed parameter owns
its argument's handles, which leave the outer part of the owner table. -/
theorem br1 {p : Program} {rest : List HandleId} :
    ∀ (ps : List Param) (vs : List Val) (Γ0 : Env) (s0 : St),
    All2 (fun (q : Param) v => WT p q.ty v ∧ (q.ty.hasHandle = true → Conformed q.ty v)) ps vs →
    TInvN p Γ0 s0 (Val.handlesList vs ++ rest) →
    (ps.map (·.name) ++ Γ0.map Prod.fst).Nodup →
    (∀ q ∈ ps, q.name ≠ "result" ∧ q.ty.hasPosition = false) →
    (∀ y w, Γ0.lookup y = some w → w.role ≠ .withOwner → w.ty.hasHandle = false ∧ w.dead = false) →
    Hoare (· = s0) (forIn (ps.zip vs) PUnit.unit brBody)
      (fun _ s => TInvN p (releaseEnv Γ0 ps) s rest ∧ s.live = s0.live) (fun _ _ => False)
  | [], _, Γ0, s0, .nil, hT, _, _, _ => by
      simp only [List.zip_nil_left, List.forIn_nil]
      exact Hoare.pure' fun s h => by subst h; exact ⟨by simpa [Val.handlesList, releaseEnv] using hT, rfl⟩
  | q :: qs, _, Γ0, s0, .cons (b := v) (bs := vs) ⟨hwq, hcq⟩ hw, hT, hnd, hq, hro => by
      simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnd
      obtain ⟨⟨hq1, hqΓ⟩, hnd'⟩ := hnd
      have hqn : Γ0.lookup q.name = none := lookup_none_of_nodup hqΓ
      have hqe := hT.envNone hqn
      obtain ⟨hres, hpos⟩ := hq q (.head _)
      have hvh : ownerItem ((q.name, (⟨some q.ty, some v⟩ : Binding)) :: s0.env)
          (q.name, ⟨q.ty, relRole q, false⟩) = v.handles := by
        unfold ownerItem
        cases hh : q.ty.hasHandle
        · simp only [relRole, hh, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
          exact (WT.handles_nil hwq hh).symm
        · simp [relRole, hh]
      have hnoh : relRole q ≠ .withOwner → v.handles = [] := fun h =>
        WT.handles_nil hwq (by cases hh : q.ty.hasHandle <;> simp_all [relRole])
      rw [List.zip_cons_cons, List.forIn_cons]
      refine Hoare.bind' (R := fun r s1 => r = .yield PUnit.unit ∧
        s1 = { s0 with env := (q.name, ⟨some q.ty, some v⟩) :: s0.env }) ?_ fun r => ?_
      · simp only [brBody]
        exact Hoare.bind' (declare_fresh hqe) fun _ => Hoare.pure' fun s h => ⟨rfl, h⟩
      refine Hoare.intro fun s1 ⟨hr, e1⟩ => ?_
      subst hr; subst e1
      dsimp only
      have hT1 : TInvN p ((q.name, ⟨q.ty, relRole q, false⟩) :: Γ0)
          { s0 with env := (q.name, ⟨some q.ty, some v⟩) :: s0.env } (Val.handlesList vs ++ rest) := by
        refine hT.push' (b := ⟨some q.ty, some v⟩) hqn hres rfl
          ⟨fun _ v' h => (by cases h; exact hwq), fun _ => rfl, fun _ v' h => (by cases h; exact .free hpos),
            fun _ => rfl, fun _ => rfl, fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩,
            fun hr v' h => (by cases h; exact hcq (relRole_owner.mp hr))⟩
          ⟨positionOk_of_free hpos, fun xs h => (by rw [positionList_none hpos] at h; cases h),
            fun h => (by cases hh : q.ty.hasHandle <;> simp [relRole, hh] at h),
            fun h => ⟨relRole_owner.mp h, hpos⟩,
            fun xs vl h => (by rw [positionList_none hpos] at h; cases h)⟩
          ?_ (fun hr _ v' hv' i hi => ?_) (fun y w c v' hl hr _ _ hc hv' i hi => ?_)
          (fun y w src c v' hl hr _ hc hv' => .inl fun i hi => ?_) hT.ownInv
          (fun _ h => by cases hh : q.ty.hasHandle <;> simp [relRole, hh] at h)
        · rw [ownedOf_push hqn, hvh]
          have := hT.own
          simp only [Val.handlesList] at this
          refine this.trans ?_
          have := (List.perm_append_comm (l₁ := ownedOf Γ0 s0.env) (l₂ := v.handles)).append_right
            (Val.handlesList vs ++ rest)
          simpa only [List.append_assoc] using this
        · cases hv'; rw [hnoh hr] at hi; cases hi
        · obtain ⟨hnh, hd⟩ := hro y w hl hr
          have hB := hT.bind y w c hl hc
          rw [WT.handles_nil (hB.wt (.inl hd) v' hv') hnh] at hi; cases hi
        · obtain ⟨hnh, hd⟩ := hro y w hl (by rw [hr]; intro h; cases h)
          have hB := hT.bind y w c hl hc
          rw [WT.handles_nil (hB.wt (.inl hd) v' hv') hnh] at hi; cases hi
      have ih := br1 qs vs _ _ hw hT1 (by
          simp only [List.map_cons]
          rw [List.nodup_append]
          refine ⟨(List.nodup_append.mp hnd').1, List.nodup_cons.mpr ⟨hqΓ, (List.nodup_append.mp hnd').2.1⟩, ?_⟩
          intro a ha b hb e
          subst e
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hq1 ha
          · exact (List.nodup_append.mp hnd').2.2 a ha a hb rfl)
        (fun q' hq' => hq q' (.tail _ hq'))
        (fun y w hl hr => by
          by_cases hy : y = q.name
          · subst hy; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
            subst hl
            exact ⟨by cases hh : q.ty.hasHandle <;> simp_all [relRole], rfl⟩
          · rw [lookup_cons_ne hy] at hl; exact hro y w hl hr)
      exact Hoare.post ih fun _ _ h => ⟨h.1, h.2⟩

/-! ## The consumed parameters still live -/

theorem liveOwnedUnits_ok {p : Program} {t : St} : ∀ (ps : List Param),
    (∀ q ∈ ps, ∃ b, t.env.lookup q.name = some b) →
    (∀ q ∈ ps, q.ty.hasHandle = true → ∀ b v, t.env.lookup q.name = some b → b.val = some v →
      ∀ u ∈ Val.relUnits p v, UnitOK p u) →
    Hoare (· = t) (liveOwnedUnits p ps)
      (fun us s => s = t ∧ (∀ u ∈ us, UnitOK p u) ∧ us.flatMap RelUnit.handles = relOwned t.env ps)
      (fun _ _ => False)
  | [], _, _ => by
      rw [liveOwnedUnits]; exact Hoare.pure' fun s h => ⟨h, fun _ h => (by simp at h), rfl⟩
  | q :: qs, hb, hu => by
      rw [liveOwnedUnits]
      obtain ⟨b, hbq⟩ := hb q (.head _)
      refine Hoare.bind' (lookup_live hbq) fun b' => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
      subst h1; subst e1
      dsimp only
      refine Hoare.bind' (liveOwnedUnits_ok qs (fun q' h => hb q' (.tail _ h)) (fun q' h => hu q' (.tail _ h)))
        fun us => Hoare.intro fun s2 ⟨h2, hU, hH⟩ => ?_
      subst h2
      refine Hoare.pure' fun s h => ⟨h, ?_, ?_⟩
      · intro u hu'
        rcases List.mem_append.mp hu' with hu' | hu'
        · split at hu'
          · rename_i hh
            obtain ⟨bt, bv⟩ := b'
            cases bv with
            | none => cases hu'
            | some v => exact hu q (.head _) hh _ v hbq rfl u hu'
          · cases hu'
        · exact hU u hu'
      · rw [List.flatMap_append, hH]
        unfold relOwned
        rw [List.flatMap_cons]
        congr 1
        unfold ownerItem
        obtain ⟨bt, bv⟩ := b'
        cases hh : q.ty.hasHandle <;> cases bv <;> simp [relRole, hh, hbq, relUnits_handles]

theorem relUnitsList_args {p : Program} : ∀ {ps : List Param} {vs : List Val},
    All2 (fun (q : Param) v => WT p q.ty v ∧ (q.ty.hasHandle = true → Conformed q.ty v)) ps vs → (∀ q ∈ ps, relTyOk p q.ty = true) →
    ∀ u ∈ Val.relUnitsList p vs, UnitOK p u
  | _, _, .nil, _, u, hu => by simp [Val.relUnitsList] at hu
  | q :: _, v :: _, .cons ⟨hw, hc⟩ hr, ht, u, hu => by
      rw [Val.relUnitsList, List.mem_append] at hu
      rcases hu with hu | hu
      · exact relUnits_ok v (ht q (.head _)) hw hc u hu
      · exact relUnitsList_args hr (fun q' h => ht q' (.tail _ h)) u hu

theorem exists_rest : ∀ {hs live : List HandleId}, hs.Nodup → (∀ i ∈ hs, i ∈ live) →
    ∃ rest, live.Perm (hs ++ rest)
  | [], live, _, _ => ⟨live, List.Perm.refl _⟩
  | i :: hs, live, hnd, hl => by
      have hi : i ∈ live := hl i (.head _)
      have hnd' := List.nodup_cons.mp hnd
      obtain ⟨r, hr⟩ := exists_rest (live := live.erase i) hnd'.2 fun j hj =>
        (List.mem_erase_of_ne (fun e => hnd'.1 (by subst e; exact hj))).mpr (hl j (.tail _ hj))
      exact ⟨r, (List.perm_cons_erase hi).trans (hr.cons i)⟩

/-! ## The release call -/

section rel
variable {cx : Ctx} {n : Nat}

/-- **A release call is never stuck, and releases exactly its arguments' handles** (T1, T2): the
body of a checked release function, run in its frame, either falls through with every consumed
parameter dead, or panics and the consumed parameters still live are released during the unwind;
with no stack headroom, `StackExhausted` releases every argument's units (R-15-CAT-8, R-15-WITH-20). -/
theorem callRelease_ok1 (hRC : RelChecked cx.prog) (ihB : BlockOK1 cx n) (ihR : RelOK1 cx n) :
    RelOK1 cx (n + 1) := by
  refine releaseId_stepLive fun fn vs hU s0 hnd hl ho => ?_
  obtain ⟨hmem, hrel, hall⟩ := hU
  have hC := checkReleaseFn_spec (hRC fn hmem hrel)
  have hlen : fn.params.length = vs.length := hall.length'
  obtain ⟨rest, hrest⟩ := exists_rest hnd hl
  rw [callRelease]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst h1; subst e1
  by_cases hst : st.stack = 0
  · rw [if_pos hst]
    -- no headroom: `StackExhausted`, every unit of the arguments released during its unwind
    refine Hoare.map' (Hoare.conseq (releaseUnwind_liveG ihR
      (relUnitsList_args hall fun q hq => (hC.params q hq).2.2) (by rw [relUnitsList_handles]; exact hnd)
      (by rw [relUnitsList_handles]; exact hl) ho) (fun _ h => h) (fun _ _ h => ?_) (fun _ _ h => h))
    rw [relUnitsList_handles] at h; exact h
  rw [if_neg hst]
  refine Hoare.frameCall' (fun s h _ => ?_) (fun s h hs => absurd (h ▸ hs) hst)
  subst h
  rw [bindRelease_eq]
  have hT0 : TInvN cx.prog [] { s with env := [], stack := s.stack - 1 } (Val.handlesList vs ++ rest) :=
    (TInvN.empty (s := { s with stack := s.stack - 1 }) ho).permL hrest
  refine Hoare.bind' (R := fun _ s => TInvN cx.prog (releaseEnv [] fn.params) s rest) (Hoare.bind' (Hoare.conseq (br1 fn.params vs [] _ hall hT0 (by simpa using hC.names)
    (fun q hq => ⟨hC.nores q hq, (hC.params q hq).2.1⟩) (fun _ _ h => by simp at h))
      (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h.elim))
      fun _ => Hoare.pure' fun s h => h.1)
    fun _ => Hoare.intro fun sB hTB => ?_
  obtain ⟨rb, hcb, hleak⟩ := hC.body
  have hres : ResIn { prog := cx.prog, fn := fn } (releaseEnv [] fn.params) :=
    ⟨fun t ht => by simp [hC.result] at ht, fun q hq => by rw [releaseEnv_lookup _ _ hC.names q hq]; rfl,
      fun q hq hm => by simp [(hC.params q hq).1] at hm, fun t ht => by simp [hC.result] at ht⟩
  have hB := ihB { prog := cx.prog, fn := fn } _ sB rest fn.body rb rfl hTB hres hcb
  -- the parameters, at any point the body reaches
  have hpar : ∀ (K : Kills) (Γ' : Env) (sT : St), TInvN cx.prog Γ' sT rest →
      Ext K (releaseEnv [] fn.params) Γ' → ∀ q ∈ fn.params, ∃ vi b, Γ'.lookup q.name = some vi ∧
        vi.ty = q.ty ∧ vi.role = relRole q ∧ sT.env.lookup q.name = some b ∧ BindOK cx.prog sT.env vi b := by
    intro K Γ' sT hT hext q hq
    obtain ⟨vi, hl, _, hty, hro, _⟩ := hext.lookup hT.nd (releaseEnv_lookup _ _ hC.names q hq)
    obtain ⟨b, hb⟩ := hT.inEnv hl
    exact ⟨vi, b, hl, hty, hro, hb, hT.bind _ vi b hl hb⟩
  -- the owner table at a point the body reaches: the consumed parameters' handles, then the rest
  have hperm : ∀ (K : Kills) (Γ' : Env) (sT : St), TInvN cx.prog Γ' sT rest →
      Ext K (releaseEnv [] fn.params) Γ' → NoOwnerPushed (releaseEnv [] fn.params) Γ' →
      sT.live.Perm (relOwned sT.env fn.params ++ rest) := by
    intro K Γ' sT hT hext hno
    have h1 := hT.own
    rw [ownedOf_ext_eq hext hno hT.nd] at h1
    have h2 := (ownedOf_releaseEnv sT.env fn.params []).append_right rest
    simpa [ownedOf] using h1.trans h2
  refine Hoare.bind' (Hoare.attempt' (Q := fun r s => TPost cx.prog { prog := cx.prog, fn := fn }
    (releaseEnv [] fn.params) rest fn.body rb (r, s)) (hoare_of_tpost hB)) fun r => Hoare.intro fun t ht => ?_
  rcases r with e | u
  rotate_left
  · -- the body fell through: every consumed parameter is dead (the leak check)
    cases u
    obtain ⟨Γ', hrb, hT', hext, hno⟩ := ht
    have hzero : relOwned t.env fn.params = [] := by
      unfold relOwned
      refine List.flatMap_eq_nil_iff.mpr fun q hq => ?_
      obtain ⟨vi, b, hl, _, hro, hb, hBq⟩ := hpar _ Γ' t hT' hext q hq
      unfold ownerItem
      cases hh : q.ty.hasHandle
      · simp [relRole, hh]
      · obtain ⟨vi', hl', hd'⟩ := hleak Γ' hrb q hq hh
        rw [hl] at hl'; cases hl'
        have := (hBq.owner (by rw [hro]; exact relRole_owner.mpr hh)).mp hd'
        obtain ⟨bt, bv⟩ := b
        simp only at this; subst this
        simp [relRole, hh, hb]
    have hlive : t.live.Perm rest := by
      have := hperm _ Γ' t hT' hext hno; rwa [hzero, List.nil_append] at this
    refine Hoare.bind' (R := fun _ s => s = t) (Hoare.forIn' fun q hq => ?_) fun _ =>
      Hoare.pure' fun s h => ?_
    · refine Hoare.intro fun s0' h0 => ?_
      subst h0
      obtain ⟨vi, b, hl, _, hro, hb, hBq⟩ := hpar _ Γ' s0' hT' hext q hq
      refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s ⟨h, e⟩ => ?_
      subst h; subst e
      have hc : (q.ty.hasHandle && b'.val.isSome) = false := by
        cases hh : q.ty.hasHandle
        · rfl
        · obtain ⟨vi', hl', hd'⟩ := hleak Γ' hrb q hq hh
          rw [hl] at hl'; cases hl'
          rw [(hBq.owner (by rw [hro]; exact relRole_owner.mpr hh)).mp hd']; rfl
      simp only [hc, Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact Hoare.pure' fun s h => h
    · subst h
      exact ⟨rfl, hrest.trans (hlive.symm.append_left _), fun _ => hT'.ownInv⟩
  cases e with
  | panic p =>
      obtain ⟨Γ', hT', hext, hno⟩ := ht
      refine Hoare.bind' (liveOwnedUnits_ok fn.params (fun q hq => ?_) (fun q hq hh b v hb hv => ?_)).anyE
        fun us => Hoare.intro fun s ⟨hs, hU, hH⟩ => ?_
      · obtain ⟨vi, b, _, _, _, hb, _⟩ := hpar _ Γ' t hT' hext q hq; exact ⟨b, hb⟩
      · obtain ⟨vi, b', _, hty, hro, hb', hBq⟩ := hpar _ Γ' t hT' hext q hq
        rw [hb] at hb'; cases hb'
        have hown : vi.role = .withOwner := by rw [hro]; exact relRole_owner.mpr hh
        have hd : vi.dead = false := by
          cases hdd : vi.dead
          · rfl
          · have := (hBq.owner hown).mp hdd; rw [hv] at this; cases this
        have hw := hBq.wt (.inl hd) v hv
        have hcf := hBq.conf hown v hv
        rw [hty] at hw hcf
        exact relUnits_ok v (hC.params q hq).2.2 hw fun _ => hcf
      subst hs
      have hp := hperm _ Γ' s hT' hext hno
      have hndu : (us.flatMap RelUnit.handles).Nodup := by
        rw [hH]; exact (List.nodup_append.mp (hp.nodup_iff.mp hT'.ownInv.nodup)).1
      have hlu : ∀ i ∈ us.flatMap RelUnit.handles, i ∈ s.live := fun i hi =>
        hp.mem_iff.mpr (List.mem_append_left _ (hH ▸ hi))
      refine Hoare.map' (Hoare.conseq (releaseUnwind_liveG ihR hU hndu hlu hT'.ownInv) (fun _ h => h)
        (fun _ s2 h => ?_) (fun _ _ h => h))
      obtain ⟨_, hp2, ho2⟩ := h
      rw [hH] at hp2
      have : s2.live.Perm rest := (List.perm_append_left_iff _).mp (hp2.symm.trans hp)
      exact ⟨rfl, hrest.trans (this.symm.append_left _), fun _ => ho2 hT'.ownInv⟩
  | ret v =>
      obtain ⟨t', _, _, _, hrt, _⟩ := ht
      simp [hC.result] at hrt
  | exit => exact absurd rfl ht.1
  | next => exact absurd rfl ht.1
  | fatal => exact Hoare.throw' fun _ _ => .inl rfl
  | fuel => exact Hoare.throw' fun _ _ => .inr rfl
  | stuck m => exact ht.elim

theorem relOK1_zero (cx : Ctx) : RelOK1 cx 0 :=
  releaseId_stepLive fun _ _ _ _ _ _ _ => by
    rw [callRelease]; exact Hoare.throw' fun _ _ => .inr rfl

end rel

end Core
