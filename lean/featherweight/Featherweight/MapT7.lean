/-
Featherweight Brava — the map release step raises no logic panic (towards T7):
`mapRelease m k` (HANDLE_CONTAINERS_PLAN D-B2, #713). The analysis checks the key and havocs the
map owner (`astmt`); the run evaluates the key, keeps the remaining entries in `m` and releases the
removed value (R-15-WITH-8, R-15-WITH-13). The release units of the removed value are among the
map's, which the invariant already covers (`relUnits_binding`).
-/
import Featherweight.StmtCases

namespace Core

open Core.Proof

/-- The joined result of two already-scoped branches only weakens their normal
continuation. Their abrupt completions keep their own states. -/
theorem spost_merge_match_left {pg : Program} {fc : PCx} {st : AFState} {Γ : Env}
    {env : List (String × Binding)} {b : List Stmt} {t f : Flow} {rt r : Option Env}
    {q : Except Signal Unit × St} (ht : FlowEq st.b t) (hf : FlowEq st.b f)
    (hj : ∀ g, rt = some g → ∃ gj, r = some gj ∧ Weaker g gj ∧ NDE gj ∧ Ext (Kof b) Γ gj)
    (h : SPost pg fc st Γ env b t rt q) : SPost pg fc st Γ env b (t.merge f) r q := by
  obtain ⟨q, s⟩ := q
  cases q with
  | ok _ =>
      obtain ⟨a, g, ha, hg, _, hp⟩ := h
      obtain ⟨gj, rfl, hw, hnd, he⟩ := hj g hg
      cases hff : f.fall with
      | none =>
          exact ⟨.ofB a.b, gj, by simp [Flow.merge, joinOptF, joinOpt, ha, hff], rfl,
            RelDom.fholds_nil, hp.1.weaken hw, hnd, he, hp.2.2.2⟩
      | some z =>
          have hs := (ht.1 a ha).trans (hf.1 z hff).symm
          have hshape := (AState.shape_join hs).trans (ht.1 a ha)
          have hlen : (a.b.join z.b).length = st.b.length := by
            simpa [AState.shape] using congrArg List.length hshape
          refine ⟨.ofB (a.b.join z.b), gj, by simp [Flow.merge, joinOptF, joinOpt, ha, hff], rfl,
            RelDom.fholds_nil, (hp.1.join_left hs).weaken hw, hnd, he,
            ⟨by simpa only [AFState.ofB, hlen] using Nat.le_refl st.b.length, by simp [kept, hlen, hshape], ?_, hp.2.2.2.2.2.2⟩⟩
          intro y hy
          simp [pushed, hlen] at hy
  | error e =>
      cases e with
      | next =>
          obtain ⟨a, ha, g, hF, hP⟩ := h
          exact ⟨a, List.mem_append_left _ ha, g, hF, hP⟩
      | exit =>
          obtain ⟨a, ha, g, hF, hP⟩ := h
          exact ⟨a, List.mem_append_left _ ha, g, hF, hP⟩
      | _ => exact h

theorem spost_merge_match_right {pg : Program} {fc : PCx} {st : AFState} {Γ : Env}
    {env : List (String × Binding)} {b : List Stmt} {t f : Flow} {rf r : Option Env}
    {q : Except Signal Unit × St} (ht : FlowEq st.b t) (hf : FlowEq st.b f)
    (hj : ∀ g, rf = some g → ∃ gj, r = some gj ∧ Weaker g gj ∧ NDE gj ∧ Ext (Kof b) Γ gj)
    (h : SPost pg fc st Γ env b f rf q) : SPost pg fc st Γ env b (t.merge f) r q := by
  obtain ⟨q, s⟩ := q
  cases q with
  | ok _ =>
      obtain ⟨a, g, ha, hg, _, hp⟩ := h
      obtain ⟨gj, rfl, hw, hnd, he⟩ := hj g hg
      cases htt : t.fall with
      | none =>
          exact ⟨.ofB a.b, gj, by simp [Flow.merge, joinOptF, joinOpt, htt, ha], rfl,
            RelDom.fholds_nil, hp.1.weaken hw, hnd, he, hp.2.2.2⟩
      | some z =>
          have hs := (ht.1 z htt).trans (hf.1 a ha).symm
          have hshape := (AState.shape_join hs).trans (ht.1 z htt)
          have hlen : (z.b.join a.b).length = st.b.length := by
            simpa [AState.shape] using congrArg List.length hshape
          refine ⟨.ofB (z.b.join a.b), gj, by simp [Flow.merge, joinOptF, joinOpt, htt, ha], rfl,
            RelDom.fholds_nil, (hp.1.join_right hs).weaken hw, hnd, he,
            ⟨by simpa only [AFState.ofB, hlen] using Nat.le_refl st.b.length, by simp [kept, hlen, hshape], ?_, hp.2.2.2.2.2.2⟩⟩
          intro y hy
          simp [pushed, hlen] at hy
  | error e =>
      cases e with
      | next =>
          obtain ⟨a, ha, g, hF, hP⟩ := h
          exact ⟨a, List.mem_append_right _ ha, g, hF, hP⟩
      | exit =>
          obtain ⟨a, ha, g, hF, hP⟩ := h
          exact ⟨a, List.mem_append_right _ ha, g, hF, hP⟩
      | _ => exact h

/-- The exact source shape for a successful consuming match. -/
theorem splitOwner_success_shape {t a : Ty} {v w : Val}
    (h : splitOwner t v = some (.inl (a, w))) :
    (t = .opt a ∧ v = .some w) ∨ ∃ nm e,
      t = .union nm [("Ok", .record "Ok" [("value", a)]),
        ("Err", .record "Err" [("error", e)])] ∧
      v = .tagged "Ok" (.record "Ok" [("value", w)]) := by
  unfold splitOwner at h
  cases hf : fallibleOwner t with
  | none => simp [hf] at h
  | some pair =>
      obtain ⟨b, e⟩ := pair
      simp only [hf, bind, Option.bind] at h
      split at h
      · cases h
        rcases fallibleOwner_shape hf with ⟨rfl, _⟩ | ⟨_, _, _, he⟩
        · exact .inl ⟨rfl, rfl⟩
        · cases he
      · cases h
      · cases h
        rcases fallibleOwner_shape hf with ⟨_, he⟩ | ⟨nm, et, hty, _⟩
        · cases he
        · exact .inr ⟨nm, et, hty, rfl⟩
      · cases h
      · cases h

/-- The exact source shape for an error payload. -/
theorem splitOwner_error_shape {t a e : Ty} {v w : Val}
    (ht : fallibleOwner t = some (a, some e)) (h : splitOwner t v = some (.inr (some w))) :
    ∃ nm, t = .union nm [("Ok", .record "Ok" [("value", a)]),
      ("Err", .record "Err" [("error", e)])] ∧ v = .tagged "Err" (.record "Err" [("error", w)]) := by
  obtain ⟨nm, e', rfl, he⟩ := (fallibleOwner_shape ht).resolve_left (fun h => by cases h.2)
  cases he
  unfold splitOwner at h
  simp only [fallibleOwner, bind, Option.bind] at h
  split at h <;> cases h
  exact ⟨nm, rfl, rfl⟩

theorem splitOwner_success_hasTy {t a : Ty} {v w : Val}
    (hv : HasTy t v) (h : splitOwner t v = some (.inl (a, w))) : HasTy a w := by
  rcases splitOwner_success_shape h with ⟨rfl, rfl⟩ | ⟨nm, e, rfl, rfl⟩
  · cases hv; assumption
  · cases hv with
    | union ht hv =>
        simp [List.lookup_cons] at ht
        cases ht
        cases hv with
        | record hf => cases hf; assumption

theorem splitOwner_error_hasTy {t a e : Ty} {v w : Val}
    (hv : HasTy t v) (ht : fallibleOwner t = some (a, some e))
    (h : splitOwner t v = some (.inr (some w))) : HasTy e w := by
  obtain ⟨nm, rfl, rfl⟩ := splitOwner_error_shape ht h
  cases hv with
  | union ht hv =>
      simp [List.lookup_cons] at ht
      cases ht
      cases hv with
      | record hf => cases hf; assumption

theorem CloTy.singleField {p : Program} {tag field : String} {t : Ty} {w : Val}
    (h : CloTy p (.record tag [(field, t)]) (.record tag [(field, w)])) : CloTy p t w := by
  cases h with
  | free h => exact .free (by simpa [Ty.hasFn, fieldsHaveFn] using h)
  | record h => exact h field t w (by simp [List.lookup_cons]) (by simp [List.lookup_cons])

theorem splitOwner_success_clo {p : Program} {t a : Ty} {v w : Val}
    (hv : CloTy p t v) (h : splitOwner t v = some (.inl (a, w))) : CloTy p a w := by
  rcases splitOwner_success_shape h with ⟨rfl, rfl⟩ | ⟨nm, e, rfl, rfl⟩
  · exact hv.opt_inv
  · exact (hv.union_inv _ (by simp [List.lookup_cons])).singleField

theorem splitOwner_error_clo {p : Program} {t a e : Ty} {v w : Val}
    (hv : CloTy p t v) (ht : fallibleOwner t = some (a, some e))
    (h : splitOwner t v = some (.inr (some w))) : CloTy p e w := by
  obtain ⟨nm, rfl, rfl⟩ := splitOwner_error_shape ht h
  exact (hv.union_inv _ (by simp [List.lookup_cons])).singleField

/-- A value's release units are among its map's. -/
theorem relUnitsPairs_mem {p : Program} : ∀ {es : List (Val × Val)} {kv : Val × Val}, kv ∈ es →
    ∀ u ∈ kv.2.relUnits p, u ∈ Val.relUnitsPairs p es
  | [], _, h, _, _ => by cases h
  | (k', v') :: es, kv, h, u, hu => by
      rw [Val.relUnitsPairs]
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_append_left _ (List.mem_append_right _ hu)
      · exact List.mem_append_right _ (relUnitsPairs_mem h u hu)

variable {pg : Program}

/-- **The invariant after a map step**: the map owner `m` rebound to entries drawn from its own,
with its abstract value havocked. -/
theorem SInv.mapRest {st : AState} {Γ : Env} {env0 : List (String × Binding)} {m : String}
    {vi : VarInfo} {b : Binding} {kt vt : Ty} {es rest : List (Val × Val)}
    (hs : SInv pg st Γ env0) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner)
    (hty : vi.ty = .map kt vt) (hb : env0.lookup m = some b) (hv : b.val = some (.map es))
    (hsub : ∀ kv ∈ rest, kv ∈ es) (hfit : Fits (.map rest)) :
    SInv pg (st.havoc [m]) Γ (updateEnv m (fun b => { b with val := some (.map rest) }) env0) := by
  have hbt : b.ty = some vi.ty := hs.r.plain m vi b hl (VarInfo.typedB_of_role (by rw [hr]; rfl)) hb
  have hok : vi.ty.positionOk = true := hs.r.posok m vi hl
  have hnp : vi.ty.hasPosition = false := by rw [hty] at hok ⊢; simpa [Ty.positionOk] using hok
  have Lm : (updateEnv m (fun b => { b with val := some (.map rest) }) env0).lookup m =
      some { b with val := some (.map rest) } := by rw [lookup_updateEnv]; simp [hb]
  have Ly : ∀ {y}, y ≠ m → (updateEnv m (fun b => { b with val := some (.map rest) }) env0).lookup y =
      env0.lookup y := fun hy => by rw [lookup_updateEnv]; simp [hy]
  refine hs.havocAt (updateEnv_vrel (A := [m]) (x := m) (f := fun b => { b with val := some (.map rest) })
    (fun _ => ⟨rfl, .inr (List.mem_singleton_self m)⟩) env0) (weaker_refl Γ)
    (EnvFits.update (fun w hw => by cases hw; exact hfit) hs.r.fits)
    (by unfold ND; rw [updateEnv_fst]; exact hs.r.nd) ?hty ?hval ?hplain ?hclo
  · intro y b' T w hb' ht hw hT
    by_cases hy : y = m
    · subst hy; rw [Lm] at hb'; cases hb'; cases hw
      rw [hbt] at ht; cases ht
      have h0 := hs.r.hasTy y b vi.ty _ hb hbt hv hok
      rw [hty] at h0 ⊢
      cases h0 with
      | map h1 h2 => exact .map (fun kv h => h1 kv (hsub kv h)) (fun kv h => h2 kv (hsub kv h))
    · rw [Ly hy] at hb'; exact hs.r.hasTy y b' T w hb' ht hw hT
  · intro y vi' b' w hl' hd hb' hw
    by_cases hy : y = m
    · subst hy; rw [hl] at hl'; cases hl'; exact .free hnp
    · rw [Ly hy] at hb'
      refine ValTy.relist (hs.r.posok y vi' hl') (fun xs _ c vs hc hcv => ?_) (hs.r.valty y vi' b' w hl' hd hb' hw)
      have hxm : xs ≠ m := by
        intro e; subst e; rw [hb] at hc; cases hc; rw [hv] at hcv; cases hcv
      exact ⟨c, vs, by rw [Ly hxm]; exact hc, hcv, rfl⟩
  · intro y hy vi' hl'
    simp at hy; subst hy; rw [hl] at hl'; cases hl'; exact VarInfo.typedB_of_role (by rw [hr]; rfl)
  · intro y vi' b' w hl' hb' hw
    by_cases hy : y = m
    · subst hy; rw [hl] at hl'; cases hl'; rw [Lm] at hb'; cases hb'; cases hw
      have h0 := hs.r.clo y vi b _ hl hb hv
      rw [hty] at h0 ⊢
      rcases CloTy.map_inv h0 with h1 | ⟨es', he, h1, h2⟩
      · obtain ⟨h1, h2⟩ := h1
        exact .free (by simp [Ty.hasFn, h1, h2])
      · injection he with he; subst he
        exact .map (fun kv h => h1 kv (hsub kv h)) (fun kv h => h2 kv (hsub kv h))
    · rw [Ly hy] at hb'; exact hs.r.clo y vi' b' w hl' hb' hw


theorem aligned_havoc {st : AState} {env env' : List (String × Binding)} (A : List String)
    (he : env'.map Prod.fst = env.map Prod.fst) : Aligned st env (st.havoc A) env' :=
  aligned_same (by simp [AState.havoc]) (AState.shape_havoc st A) he

/-- **T7 for `mapRelease m k`**: the key's obligations are discharged by the analysis; removing an
entry and releasing it raises no logic panic, and the map owner's abstract value is havocked. -/
theorem stmt_mapRelease {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St}
    {m : String} {k : Expr} {fl : Flow} {r : Option Env} (ihE : ExprOK cx n) (ihR : RelOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.mapRelease m k) = .ok fl) (hc : checkMapRelease fcC Γ m k = .ok r) :
    SPost cx.prog fcP st Γ s.env [.mapRelease m k] fl r
      ((ExceptT.run (execStmt cx (n + 1) (.mapRelease m k))).run s) := by
  obtain ⟨vi, kt, vt, hl, hd, hty, hlent, hr, hrel, hkt, hk, rfl⟩ := checkMapRelease_ok hc
  rw [hC] at hrel
  simp only [astmt, except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨a, hae, rfl⟩ := ha
  have : execStmt cx (n + 1) (.mapRelease m k) = (do
      let kv ← evalExpr cx n k
      let b ← lookup m
      let some (.map es) := b.val | stuck s!"mapRelease of {m}, which is not a live map"
      match removeEntry kv es with
      | none => pure ()
      | some (w, rest) =>
          setVal m (some (.map rest))
          let q ← releaseAll (relStepOf cx (callRelease cx n)) (w.relUnits cx.prog)
          if let some p := q then throw (.panic p)) := by rw [execStmt]; rfl
  rw [this]
  have hE := ihE (fcP.withF st.f) fcC st.b Γ s k a kt false hP hC hs.einv hfh hae (.inr hk)
  refine run_bind_cases (fun kv s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd
  rw [h1] at hE
  have he1 : s1.env = s.env := hE.1
  have hs1 : SInv cx.prog st.b Γ s1.env := he1 ▸ hs
  refine run_bind_cases (fun b s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · have hlk := lookup_post (x := m) s1 s1 rfl
    rw [h2] at hlk; obtain ⟨rfl, _, rfl⟩ := hlk; exact spost_quiet trivial he1 hs.r hnd
  have hlk := lookup_post (x := m) s1 s1 rfl
  rw [h2] at hlk
  obtain ⟨rfl, hb⟩ := hlk
  split
  rotate_left
  · simp only [stuck, run_throw]; exact spost_quiet trivial he1 hs.r hnd
  rename_i es hv
  have hfit : Fits (.map es) := hs1.r.fits _ (List.lookup_mem' hb) _ hv
  split
  · -- an absent key: nothing changes but the havocked owner
    rename_i hre
    simp only [run_pure]
    have hS : SInv cx.prog (st.b.havoc [m]) Γ s2.env :=
      hs1.havocAt (All2.refl' (fun _ => ⟨rfl, rfl, .inl rfl⟩) _) (weaker_refl Γ) hs1.r.fits hs1.r.nd
        hs1.r.hasTy hs1.r.valty (fun y hy vi' hl' => by
          simp at hy; subst hy; rw [hl] at hl'; cases hl'; exact VarInfo.typedB_of_role (by rw [hr]; rfl))
        hs1.r.clo
    exact ⟨_, Γ, rfl, rfl, RelDom.fholds_nil, hS, hnd, Ext.refl _ Γ, aligned_havoc [m] (by rw [he1])⟩
  · rename_i w rest hre
    obtain ⟨⟨kv0, hkv0, hw0⟩, _, hsub⟩ := removeEntry_spec hre
    have hfr := (removeEntry_fits hfit hre).2
    have hbt : b.ty = some vi.ty := hs1.r.plain m vi b hl (VarInfo.typedB_of_role (by rw [hr]; rfl)) hb
    have hU0 := relUnits_binding (pre := []) hs1.r hb hbt hv (hs1.r.posok m vi hl) hrel
    have hU : ∀ u ∈ w.relUnits cx.prog, UnitOK7 cx.prog u := fun u hu =>
      hU0 u (by rw [Val.relUnits]; exact relUnitsPairs_mem hkv0 u (hw0 ▸ hu))
    refine run_bind_cases (fun u s3 h3 => ?_) (fun e3 s3 h3 => ?_)
    rotate_left
    · have := setVal_post (x := m) (o := some (.map rest)) s2 s2 rfl; rw [h3] at this; exact this.elim
    have he3 := setVal_post (x := m) (o := some (.map rest)) s2 s2 rfl
    rw [h3] at he3
    have hS3 : SInv cx.prog (st.b.havoc [m]) Γ s3.env := by
      rw [he3]; exact hs1.mapRest hl hr hty hb hv hsub hfr
    refine run_bind_cases (fun q s4 h4 => ?_) (fun e4 s4 h4 => ?_)
    rotate_left
    · have := releaseAll_postG ihR (relStep_quiet cx n) s3.env _ hU s3 rfl
      rw [h4] at this; obtain ⟨he, hf⟩ := this
      have hal : Aligned st.b s.env (st.b.havoc [m]) s4.env :=
        aligned_havoc [m] (by rw [he, he3, updateEnv_fst, he1])
      exact spost_quiet' (by rcases hf with rfl | ⟨_, rfl⟩ | rfl <;> trivial) (he ▸ hS3.r) hnd (Ext.refl _ Γ)
        hal.2.2.2.1 hal.2.2.2.2
    have hq := releaseAll_postG ihR (relStep_quiet cx n) s3.env _ hU s3 rfl
    rw [h4] at hq
    obtain ⟨he4, hqc⟩ := hq
    have hS4 : SInv cx.prog (st.b.havoc [m]) Γ s4.env := he4 ▸ hS3
    have hal : Aligned st.b s.env (st.b.havoc [m]) s4.env :=
      aligned_havoc [m] (by rw [he4, he3, updateEnv_fst, he1])
    cases q with
    | none => exact ⟨_, Γ, rfl, rfl, RelDom.fholds_nil, hS4, hnd, Ext.refl _ Γ, hal⟩
    | some p =>
        exact spost_quiet' (e := .panic p) (hqc p rfl) hS4.r hnd (Ext.refl _ Γ) hal.2.2.2.1 hal.2.2.2.2

/-- **T7 for `mapClear m`** (R-15-WITH-28, #811): emptying a map owner and releasing what it held
raises no logic panic, and the map owner's abstract value is havocked. -/
theorem stmt_mapClear {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St}
    {m : String} {fl : Flow} {r : Option Env} (ihR : RelOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.mapClear m) = .ok fl) (hc : checkMapClear fcC Γ m = .ok r) :
    SPost cx.prog fcP st Γ s.env [.mapClear m] fl r
      ((ExceptT.run (execStmt cx (n + 1) (.mapClear m))).run s) := by
  obtain ⟨vi, kt, vt, hl, hd, hty, hlent, hr, hrel, hkt, rfl⟩ := checkMapClear_ok hc
  rw [hC] at hrel
  simp only [astmt, except_pure_eq_ok] at ha
  subst ha
  have : execStmt cx (n + 1) (.mapClear m) = (do
      let b ← lookup m
      let some (.map es) := b.val | stuck s!"mapClear of {m}, which is not a live map"
      setVal m (some (.map []))
      let q ← releaseAll (relStepOf cx (callRelease cx n)) ((Val.map es).relUnits cx.prog)
      if let some p := q then throw (.panic p)) := by rw [execStmt]; rfl
  rw [this]
  refine run_bind_cases (fun b s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · have hlk := lookup_post (x := m) s s rfl
    rw [h2] at hlk; obtain ⟨rfl, _, rfl⟩ := hlk; exact spost_quiet trivial rfl hs.r hnd
  have hlk := lookup_post (x := m) s s rfl
  rw [h2] at hlk
  obtain ⟨rfl, hb⟩ := hlk
  split
  rotate_left
  · simp only [stuck, run_throw]; exact spost_quiet trivial rfl hs.r hnd
  rename_i es hv
  have hfit : Fits (.map es) := hs.r.fits _ (List.lookup_mem' hb) _ hv
  have hsub : ∀ kv ∈ ([] : List (Val × Val)), kv ∈ es := fun kv h => by simp at h
  have hfr : Fits (.map ([] : List (Val × Val))) := Fits.map [] (Nat.zero_le _) (by simp) (by simp)
  have hbt : b.ty = some vi.ty := hs.r.plain m vi b hl (VarInfo.typedB_of_role (by rw [hr]; rfl)) hb
  have hU : ∀ u ∈ (Val.map es).relUnits cx.prog, UnitOK7 cx.prog u :=
    relUnits_binding (pre := []) hs.r hb hbt hv (hs.r.posok m vi hl) hrel
  refine run_bind_cases (fun u s3 h3 => ?_) (fun e3 s3 h3 => ?_)
  rotate_left
  · have := setVal_post (x := m) (o := some (.map [])) s2 s2 rfl; rw [h3] at this; exact this.elim
  have he3 := setVal_post (x := m) (o := some (.map [])) s2 s2 rfl
  rw [h3] at he3
  have hS3 : SInv cx.prog (st.b.havoc [m]) Γ s3.env := by
    rw [he3]; exact hs.mapRest hl hr hty hb hv hsub hfr
  refine run_bind_cases (fun q s4 h4 => ?_) (fun e4 s4 h4 => ?_)
  rotate_left
  · have := releaseAll_postG ihR (relStep_quiet cx n) s3.env _ hU s3 rfl
    rw [h4] at this; obtain ⟨he, hf⟩ := this
    have hal : Aligned st.b s2.env (st.b.havoc [m]) s4.env :=
      aligned_havoc [m] (by rw [he, he3, updateEnv_fst])
    exact spost_quiet' (by rcases hf with rfl | ⟨_, rfl⟩ | rfl <;> trivial) (he ▸ hS3.r) hnd (Ext.refl _ Γ)
      hal.2.2.2.1 hal.2.2.2.2
  have hq := releaseAll_postG ihR (relStep_quiet cx n) s3.env _ hU s3 rfl
  rw [h4] at hq
  obtain ⟨he4, hqc⟩ := hq
  have hS4 : SInv cx.prog (st.b.havoc [m]) Γ s4.env := he4 ▸ hS3
  have hal : Aligned st.b s2.env (st.b.havoc [m]) s4.env :=
    aligned_havoc [m] (by rw [he4, he3, updateEnv_fst])
  cases q with
  | none => exact ⟨_, Γ, rfl, rfl, RelDom.fholds_nil, hS4, hnd, Ext.refl _ Γ, hal⟩
  | some p =>
      exact spost_quiet' (e := .panic p) (hqc p rfl) hS4.r hnd (Ext.refl _ Γ) hal.2.2.2.1 hal.2.2.2.2

/-- Alignment with a havocked entry state is alignment with the state itself (havoc keeps the shape). -/
theorem aligned_havoc_pre {st st' : AState} {A : List String} {env env' : List (String × Binding)}
    (h : Aligned (st.havoc A) env st' env') : Aligned st env st' env' := by
  have hl : (st.havoc A).length = st.length := by simp [AState.havoc]
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨hl ▸ h1, ?_, ?_, h4, h5⟩
  · unfold kept at h2 ⊢; rw [hl, AState.shape_havoc] at h2; exact h2
  · unfold pushed at h3 ⊢; rw [hl] at h3; exact h3

theorem AtPoint.havoc_pre {st st' : AState} {A : List String} {Γ Γ' : Env} {env env' : List (String × Binding)}
    {b : List Stmt} (h : AtPoint pg (st.havoc A) Γ env b st' Γ' env') : AtPoint pg st Γ env b st' Γ' env' :=
  ⟨h.1, h.2.1, h.2.2.1, aligned_havoc_pre h.2.2.2⟩

/-- A completion guarantee relative to a havocked entry state holds relative to the state itself. -/
theorem spost_havoc_pre {fc : PCx} {st : AFState} {A : List String} {Γ : Env} {env : List (String × Binding)}
    {b : List Stmt} {fl : Flow} {r : Option Env} :
    ∀ {o : Except Signal Unit × St}, SPost pg fc (.ofB (st.b.havoc A)) Γ env b fl r o → SPost pg fc st Γ env b fl r o
  | (.ok _, _), h => by obtain ⟨st', Γ', h1, h2, hf, ha⟩ := h; exact ⟨st', Γ', h1, h2, hf, ha.havoc_pre⟩
  | (.error e, _), h => by
      cases e with
      | next => obtain ⟨st', hm, Γ', hf, ha⟩ := h; exact ⟨st', hm, Γ', hf, ha.havoc_pre⟩
      | exit => obtain ⟨st', hm, Γ', hf, ha⟩ := h; exact ⟨st', hm, Γ', hf, ha.havoc_pre⟩
      | ret v =>
          obtain ⟨st', Γ', envr, pre, a, a', t, ha, rest⟩ := h
          exact ⟨st', Γ', envr, pre, a, a', t, ha.havoc_pre, rest⟩
      | panic p => exact h
      | fatal | stuck _ | fuel => trivial

private theorem matchNoPosition {t : Ty} (hpos : t.hasPosition = false) (xs : String)
    (hxs : t.positionList? = some xs) : False := by
  rcases positionList_some hxs with h | h <;> rw [h] at hpos <;> cases hpos

/-- Consuming a fallible wrapper moves a value already bound to its type. The analysis
checks the two scoped continuations from that type and joins them on exit. -/
theorem stmt_withMatch {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St}
    {src x : String} {success failure : List Stmt} {error : Option String} {fl : Flow} {r : Option Env}
    (ihR : RelOK cx n) (ihB : BlockOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog)
    (hfn : fcC.fn = fcP.fn) (hs : SInv cx.prog st.b Γ s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.withMatch src x success error failure) = .ok fl)
    (hc : checkStmt fcC Γ (.withMatch src x success error failure) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.withMatch src x success error failure] fl r
      ((ExceptT.run (execStmt cx (n + 1) (.withMatch src x success error failure))).run s) := by
  obtain ⟨a, et, rs, rf, hh, hcs, hcf, hj⟩ := checkWithMatch_ok hc
  obtain ⟨vi, hl, hd, hr, _, hxf, hty, _, hrel, hpos, he⟩ := checkWithMatchHead_ok hh
  rw [hC] at hrel
  have htA : st.b.tyOf src = some vi.ty := by
    cases hlk : st.b.lookup src with
    | none =>
        have : st.b.tyOf src = none := by simp [AState.tyOf, hlk]
        simp [astmt, this, unproven, throw, throwThe, MonadExceptOf.throw] at ha
    | some p =>
        obtain ⟨t, av⟩ := p
        have ht := hs.agree src vi t av hl hd hlk
        simp [AState.tyOf, hlk, ht]
  simp only [astmt, htA, hty, except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨ft, ht, ff, hf, rfl⟩ := ha
  let S := Stmt.withMatch src x success error failure
  let Γm := markDead Γ [src]
  have hΓm : Γm = Γ.modify src (fun vi => { vi with dead := true }) := by
    unfold Γm markDead Env.modify
    congr 1
    funext p
    obtain ⟨y, v⟩ := p
    simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  have hm : Ext (Kof [S]) Γ Γm := ext_markOwners (Ext.refl _ Γ) hnd fun y hy => by
    simp only [List.mem_singleton] at hy; subst y
    exact ⟨⟨vi, hl, hr⟩, by simp [Kof, S, ownersTouched, flattenBlock, Stmt.flatten]⟩
  have hn : NDE Γm := hnd.markDead [src]
  have hx := markDead_lookup_none (L := [src]) (fresh_ok hxf)
  let errState := match error, et with
    | some name, some e => (name, e, topOf e) :: st.b
    | _, _ => st.b
  have hKs : KSub success (Kof [S]) := KSub.of_flat
    (fun _ h => by simp [S, flattenBlock, Stmt.flatten, h]) (KSub.self _)
  have hKf : KSub failure (Kof [S]) := KSub.of_flat
    (fun _ h => by simp [S, flattenBlock, Stmt.flatten, h]) (KSub.self _)
  have hfe : Ext (Kof [S]) Γm (withMatchErrorEnv Γm error et) ∧
      NDE (withMatchErrorEnv Γm error et) := by
    cases error <;> cases et <;> simp only [withMatchErrorEnv]
    · exact ⟨Ext.refl _ _, hn⟩
    · cases he
    · cases he
    · exact ⟨Ext.cons _ (Ext.refl _ _), hn.cons_fresh (markDead_lookup_none (fresh_ok he.1))⟩
  have hExt : ∀ g, r = some g → Ext (Kof [S]) Γ g ∧ NDE g := fun g hg =>
    check_ext (KSub.self _) hnd (hg ▸ hc)
  have hrs : ∀ g, rs.map (restrict Γm) = some g → All2 (RV (Kof [S])) Γm g := by
    intro g hg
    cases rs with
    | none => cases hg
    | some q =>
      cases hg
      exact ext_restrict (checkBlock_ext hKs (hn.cons_fresh hx) hcs).1.uncons
  have hrf : ∀ g, rf.map (restrict Γm) = some g → All2 (RV (Kof [S])) Γm g := by
    intro g hg
    cases rf with
    | none => cases hg
    | some q =>
      cases hg
      exact ext_restrict (hfe.1.trans (checkBlock_ext hKf hfe.2 hcf).1)
  have hft := (FlowOK.trans (SExt.cons _ _) ((flow_ok_all fcP).2.2.1 _ _ _ ht)).outer
  have hff0 : FlowOK errState ff := (flow_ok_all fcP).2.2.1 (.ofB errState) _ _ hf
  have hff : FlowEq st.b (ff.outer st.b.length) := by
    cases error <;> cases et
    all_goals first
      | exact hff0.outer
      | exact (FlowOK.trans (SExt.cons _ _) hff0).outer
  have joinT : ∀ g, rs.map (restrict Γm) = some g → ∃ gj, r = some gj ∧ Weaker g gj ∧
      NDE gj ∧ Ext (Kof [S]) Γ gj := fun g hg => by
    obtain ⟨j, hr, hw⟩ := join_left_weaker (hg ▸ hj) (hrs g hg) hrf
    exact ⟨j, hr, hw, (hExt j hr).2, (hExt j hr).1⟩
  have joinF : ∀ g, rf.map (restrict Γm) = some g → ∃ gj, r = some gj ∧ Weaker g gj ∧
      NDE gj ∧ Ext (Kof [S]) Γ gj := fun g hg => by
    obtain ⟨j, hr, hw⟩ := join_right_weaker (hg ▸ hj) hrs (hrf g hg)
    exact ⟨j, hr, hw, (hExt j hr).2, (hExt j hr).1⟩
  rw [execStmt]
  refine run_bind_cases (fun b sb hlk => ?_) (fun e sb hlk => ?_)
  rotate_left
  · have h := lookup_post (x := src) s s rfl
    rw [hlk] at h
    obtain ⟨rfl, _, rfl⟩ := h
    trivial
  have h := lookup_post (x := src) s s rfl
  rw [hlk] at h
  obtain ⟨heq, hb⟩ := h
  subst sb
  have hbt := hs.r.plain src vi b hl (VarInfo.typedB_of_role (by rw [hr]; rfl)) hb
  simp only [hbt]
  split
  rotate_left
  · trivial
  rename_i v hv
  have hV := hs.r.hasTy src b vi.ty v hb hbt hv (hs.r.posok src vi hl)
  have hCl := hs.r.clo src vi b v hl hb hv
  have hFit := hs.r.fits _ (List.lookup_mem' hb) _ hv
  split
  rotate_left
  · trivial
  rename_i arm hsplit
  refine run_bind_cases (fun u sm hmv => ?_) (fun e sm hmv => ?_)
  rotate_left
  · have h := setVal_post (x := src) (o := none) s s rfl
    rw [hmv] at h
    exact h.elim
  have hmv' := setVal_post (x := src) (o := none) s s rfl
  rw [hmv] at hmv'
  have hsm : SInv cx.prog st.b Γm sm.env := by
    rw [hmv', hΓm]
    exact hs.kill hl hr hb
  have hnames : sm.env.map Prod.fst = s.env.map Prod.fst := by rw [hmv', updateEnv_fst]
  have hlen : sm.env.length = s.env.length := by simpa using congrArg List.length hnames
  have hAlign : Aligned st.b s.env st.b sm.env := aligned_same rfl rfl hnames
  cases arm with
  | inl payload =>
    obtain ⟨ty, w⟩ := payload
    have hta : ty = a := by
      rcases splitOwner_success_shape hsplit with ⟨heq, _⟩ | ⟨nm, e, heq, _⟩
      · rw [heq] at hty; simp [fallibleOwner] at hty; exact hty.1
      · rw [heq] at hty; simp [fallibleOwner] at hty; exact hty.1
    subst ty
    have hW := splitOwner_success_hasTy hV hsplit
    have hClo := splitOwner_success_clo hCl hsplit
    have hF := splitOwner_fits hFit hsplit
    have hA := with_tail7 (S := S) (st := st) (Γm := Γm) (h := x) (t := a) (v := w)
      ihR ihB hP hC hfn hs hn hx hm hKs (fun g => restrict_markDead Γ g [src])
      (positionOk_sub hpos) hrel hAlign hlen
      (fun hn' => hsm.push hx hn' (positionOk_sub hpos) (topOf_conc_any hW hF) hF (.free hpos)
        (fun xs h => (matchNoPosition hpos xs h).elim)
        (fun xs _ h => (matchNoPosition hpos xs h).elim)
        (fun _ h => by cases h; rfl) (fun _ => hW) (fun _ => rfl) hClo)
      ht hcs
    exact spost_merge_match_left hft hff joinT hA
  | inr w =>
    have finish : ∀ sb' q sf, SInv cx.prog errState (withMatchErrorEnv Γm error et) sb'.env →
        Aligned st.b s.env errState sb'.env →
        (ExceptT.run (execBlock cx n failure)).run sb' = (q, sf) →
        SPost cx.prog fcP st Γ s.env [S] ((ft.outer st.b.length).merge (ff.outer st.b.length)) r
          (q, { sf with env := kept sm.env sf.env }) := by
      intro sb' q sf hsv hal hrun
      have hB := ihB fcP fcC (.ofB errState) _ sb' failure ff rf hP hC hfn hsv RelDom.fholds_nil hfe.2 hf hcf
      rw [hrun] at hB
      have hp := spost_scopeK (fl' := ff.outer st.b.length) (r' := rf.map (restrict Γm))
        hs hal (hm.trans hfe.1) hKf ?_ ?_ ?_ hB
      · rw [kept_len_eq hlen]
        exact spost_merge_match_right hft hff joinF hp
      · intro z g hz hg _ _ _ hAt
        exact ⟨.ofB (kept st.b z.b), restrict Γm g, by simp [Flow.outer, hz, AFState.outer, AState.outer, kept],
          by simp [hg], RelDom.fholds_nil, by simpa only [Γm, restrict_markDead, AFState.ofB_b] using hAt⟩
      · intro z hz
        exact ⟨.ofB (kept st.b z.b), kept_mem_outer hz, rfl, fun _ h => by simp at h⟩
      · intro z hz
        exact ⟨.ofB (kept st.b z.b), kept_mem_outer hz, rfl, fun _ h => by simp at h⟩
    rw [withScope_run]
    cases error with
    | none =>
      cases et with
      | some _ => cases he
      | none =>
        cases w with
        | some _ => trivial
        | none =>
          generalize hrun : (ExceptT.run (execBlock cx n failure)).run sm = result
          obtain ⟨q, sf⟩ := result
          exact finish sm q sf hsm hAlign hrun
    | some name =>
      cases et with
      | none => cases he
      | some e =>
        cases w with
        | none => trivial
        | some w =>
          have hw := splitOwner_error_hasTy hV hty hsplit
          have hcl := splitOwner_error_clo hCl hty hsplit
          have hfit := splitOwner_fits hFit hsplit w rfl
          have hfresh := markDead_lookup_none (L := [src]) (fresh_ok he.1)
          have hpos := he.2.2
          refine run_bind_cases (P := fun p => SPost cx.prog fcP st Γ s.env [S] _ _
            (p.1, { p.2 with env := kept sm.env p.2.env })) (fun u sb' h0 => ?_) (fun e sb' h0 => ?_)
          rotate_left
          · have h := declare_post (x := name) (ty := none) (v := w) sm sm rfl
            change (ExceptT.run (declare name none w)).run sm = (.error e, sb') at h0
            rw [h0] at h
            obtain ⟨rfl, _, rfl⟩ := h
            trivial
          have hd' := declare_post (x := name) (ty := none) (v := w) sm sm rfl
          change (ExceptT.run (declare name none w)).run sm = (.ok u, sb') at h0
          rw [h0] at hd'
          obtain ⟨hfr, henv⟩ := hd'
          have hPush := hsm.push (role := .readOnly) (d := false) (bty := none) hfresh hfr
            (positionOk_sub hpos) (topOf_conc_any hw hfit) hfit (.free hpos)
            (fun xs h => (matchNoPosition hpos xs h).elim)
            (fun xs _ h => (matchNoPosition hpos xs h).elim)
            (fun _ h => by cases h) (fun h => by cases h) (fun h => by cases h) hcl
          have ha' : Aligned st.b s.env errState sb'.env := by
            rw [henv]
            exact hAlign.trans (aligned_cons _ _ rfl)
          have hsv : SInv cx.prog errState (withMatchErrorEnv Γm (some name) (some e)) sb'.env := by
            rw [henv]
            exact hPush
          generalize hrun : (ExceptT.run (execBlock cx n failure)).run sb' = result
          obtain ⟨q, sf⟩ := result
          exact finish _ q sf hsv ha' hrun

/-- **T7 for `mapTake x m k body`** (`with x: @V = take(mutable m, k)`, R-17-MAP-10,
R-15-WITH-30): the key's obligations are discharged by the analysis; the entry (if any) leaves `m`,
whose abstract value is havocked, and the body runs with `x` bound to the taken value or `NONE`,
which the analysis knows only by its type; the tail is a `with` scope's (`with_tail7`). -/
theorem stmt_mapTake {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St}
    {x m : String} {k : Expr} {body : List Stmt} {fl : Flow} {r : Option Env} (ihE : ExprOK cx n)
    (ihR : RelOK cx n) (ihB : BlockOK cx n) (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog)
    (hfn : fcC.fn = fcP.fn) (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.mapTake x m k body) = .ok fl) (hc : checkStmt fcC Γ (.mapTake x m k body) = .ok r) :
    SPost cx.prog fcP st Γ s.env [.mapTake x m k body] fl r
      ((ExceptT.run (execStmt cx (n + 1) (.mapTake x m k body))).run s) := by
  obtain ⟨vt0, rb, hh, hrb, rfl⟩ := checkMapTake_ok hc
  obtain ⟨vi, kt, hx, _, hl, hd, hty, _, hr, _, _, _, hrelO, hnp, hk⟩ := checkMapTakeHead_ok hh
  rw [hC] at hrelO
  simp only [astmt, except_bind_eq_ok] at ha
  obtain ⟨a, hae, ha⟩ := ha
  split at ha
  rotate_left
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at ha
  rename_i kt' vt' hstm
  simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨fb, hfb, rfl⟩ := ha
  have hvt : vt' = vt0 := by
    unfold AState.tyOf at hstm
    cases hsl : st.b.lookup m with
    | none => rw [hsl] at hstm; cases hstm
    | some p =>
        obtain ⟨t', a'⟩ := p
        rw [hsl] at hstm
        simp only [Option.map_some, Option.some.injEq] at hstm
        subst hstm
        have := hs.agree m vi _ _ hl hd hsl
        rw [hty] at this; cases this; rfl
  subst hvt
  have hKb : KSub body (Kof [.mapTake x m k body]) :=
    KSub.of_flat (fun _ h => by simp [flattenBlock, Stmt.flatten, h]) (KSub.self _)
  have hlenH : (st.b.havoc [m]).length = st.b.length := by simp [AState.havoc]
  have hH : ∀ {env}, SInv cx.prog st.b Γ env → SInv cx.prog (st.b.havoc [m]) Γ env := fun h =>
    h.havocAt (All2.refl' (fun _ => ⟨rfl, rfl, .inl rfl⟩) _) (weaker_refl Γ) h.r.fits h.r.nd h.r.hasTy
      h.r.valty (fun y hy vi' hl' => by
        simp at hy; subst hy; rw [hl] at hl'; cases hl'; exact VarInfo.typedB_of_role (by rw [hr]; rfl))
      h.r.clo
  have hok : (Ty.opt vt').positionOk = true := positionOk_sub hnp
  have hnpl : ∀ xs, (Ty.opt vt').positionList? = some xs → False := fun xs hxs => by
    rcases positionList_some hxs with h | h <;> cases h <;> simp [Ty.hasPosition] at hnp
  have : execStmt cx (n + 1) (.mapTake x m k body) = (do
      let kv ← evalExpr cx n k
      let b ← lookup m
      let some (.map es) := b.val | stuck s!"mapTake of {m}, which is not a live map"
      let some (.map _ vt) := b.ty | stuck s!"mapTake of {m}, which is not map-typed"
      match removeEntry kv es with
      | some (w, rest) => do
          setVal m (some (.map rest))
          withScope do
            declare x (some (.opt vt)) (.some w)
            let r ← attempt (execBlock cx n body)
            withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) x r
      | none =>
          withScope do
            declare x (some (.opt vt)) .none
            let r ← attempt (execBlock cx n body)
            withExit (relStepOf cx (callRelease cx n)) (Val.relUnits cx.prog) x r) := by rw [execStmt]; rfl
  rw [this]
  have hE := ihE (fcP.withF st.f) fcC st.b Γ s k a kt false hP hC hs.einv hfh hae (.inr hk)
  refine run_bind_cases (fun kv s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd
  rw [h1] at hE
  have he1 : s1.env = s.env := hE.1
  have hs1 : SInv cx.prog st.b Γ s1.env := he1 ▸ hs
  refine run_bind_cases (fun b s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · have hlk := lookup_post (x := m) s1 s1 rfl
    rw [h2] at hlk; obtain ⟨rfl, _, rfl⟩ := hlk; exact spost_quiet trivial he1 hs.r hnd
  have hlk := lookup_post (x := m) s1 s1 rfl
  rw [h2] at hlk
  obtain ⟨rfl, hb⟩ := hlk
  have hbt : b.ty = some vi.ty := hs1.r.plain m vi b hl (VarInfo.typedB_of_role (by rw [hr]; rfl)) hb
  split
  rotate_left
  · simp only [stuck, run_throw]; exact spost_quiet trivial he1 hs.r hnd
  rename_i es hv
  have hbt' : b.ty = some (.map kt vt') := by rw [hbt, hty]
  simp only [hbt']
  have hfit : Fits (.map es) := hs1.r.fits _ (List.lookup_mem' hb) _ hv
  have h0 := hs1.r.hasTy m b vi.ty _ hb hbt hv (hs1.r.posok m vi hl)
  rw [hty] at h0
  have hcl0 := hs1.r.clo m vi b _ hl hb hv
  rw [hty] at hcl0
  cases hre : removeEntry kv es with
  | none =>
      dsimp only
      have hT := with_tail7 (st := .ofB (st.b.havoc [m])) (S := .mapTake x m k body) (Γm := Γ) (h := x) (t := .opt vt') (v := .none)
        ihR ihB hP hC hfn (hH hs) hnd hx (Ext.refl _ Γ) hKb (fun _ => rfl) hok hrelO
        (aligned_same rfl rfl (by rw [he1])) (by rw [he1])
        (fun hhe => (hH hs1).push hx hhe hok (topOf_conc_any (.none _) .none) .none (.free hnp)
          (fun xs hxs => (hnpl xs hxs).elim) (fun xs _ hxs => (hnpl xs hxs).elim) (fun _ h => by cases h; rfl)
          (fun _ => .none _) (fun _ => rfl) (.none _))
        hfb hrb
      rw [show (AFState.ofB (st.b.havoc [m])).b.length = st.b.length from hlenH] at hT
      exact spost_havoc_pre hT
  | some pr =>
      obtain ⟨w, rest⟩ := pr
      dsimp only
      obtain ⟨⟨kv0, hkv0, hw0⟩, _, hsub⟩ := removeEntry_spec hre
      have hfr := removeEntry_fits hfit hre
      have hwT : HasTy vt' w := by cases h0 with | map h1 h2 => exact hw0 ▸ h2 kv0 hkv0
      have hwC : CloTy cx.prog (.opt vt') (.some w) := by
        rcases CloTy.map_inv hcl0 with h1 | ⟨es', he, h1, h2⟩
        · obtain ⟨_, h2⟩ := h1
          exact .free (by simp [Ty.hasFn, h2])
        · injection he with he; subst he
          exact .some (hw0 ▸ h2 kv0 hkv0)
      refine run_bind_cases (fun u s3 h3 => ?_) (fun e3 s3 h3 => ?_)
      rotate_left
      · have := setVal_post (x := m) (o := some (.map rest)) s2 s2 rfl; rw [h3] at this; exact this.elim
      have he3 := setVal_post (x := m) (o := some (.map rest)) s2 s2 rfl
      rw [h3] at he3
      have hS3 : SInv cx.prog (st.b.havoc [m]) Γ s3.env := by
        rw [he3]; exact hs1.mapRest hl hr hty hb hv hsub hfr.2
      have hn3 : s3.env.map Prod.fst = s.env.map Prod.fst := by rw [he3, updateEnv_fst, he1]
      have hT := with_tail7 (st := .ofB (st.b.havoc [m])) (S := .mapTake x m k body) (Γm := Γ) (h := x) (t := .opt vt') (v := .some w)
        ihR ihB hP hC hfn (hH hs) hnd hx (Ext.refl _ Γ) hKb (fun _ => rfl) hok hrelO
        (aligned_same rfl rfl hn3) (by simpa using congrArg List.length hn3)
        (fun hhe => hS3.push hx hhe hok (topOf_conc_any (.some hwT) (.some _ hfr.1)) (.some _ hfr.1) (.free hnp)
          (fun xs hxs => (hnpl xs hxs).elim) (fun xs _ hxs => (hnpl xs hxs).elim) (fun _ h => by cases h; rfl)
          (fun _ => .some hwT) (fun _ => rfl) hwC)
        hfb hrb
      rw [show (AFState.ofB (st.b.havoc [m])).b.length = st.b.length from hlenH] at hT
      exact spost_havoc_pre hT

/-- **The invariant after a map put**: the map owner `m` rebound to entries each drawn from its own or
a new one of the map's types, with its abstract value havocked. -/
theorem SInv.mapNew {st : AState} {Γ : Env} {env0 : List (String × Binding)} {m : String}
    {vi : VarInfo} {b : Binding} {kt vt : Ty} {es fs : List (Val × Val)}
    (hs : SInv pg st Γ env0) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner)
    (hty : vi.ty = .map kt vt) (hb : env0.lookup m = some b) (hv : b.val = some (.map es))
    (hfs : ∀ e ∈ fs, e ∈ es ∨ (HasTy kt e.1 ∧ HasTy vt e.2 ∧ CloTy pg kt e.1 ∧ CloTy pg vt e.2))
    (hfit : Fits (.map fs)) :
    SInv pg (st.havoc [m]) Γ (updateEnv m (fun b => { b with val := some (.map fs) }) env0) := by
  have hbt : b.ty = some vi.ty := hs.r.plain m vi b hl (VarInfo.typedB_of_role (by rw [hr]; rfl)) hb
  have hok : vi.ty.positionOk = true := hs.r.posok m vi hl
  have hnp : vi.ty.hasPosition = false := by rw [hty] at hok ⊢; simpa [Ty.positionOk] using hok
  have Lm : (updateEnv m (fun b => { b with val := some (.map fs) }) env0).lookup m =
      some { b with val := some (.map fs) } := by rw [lookup_updateEnv]; simp [hb]
  have Ly : ∀ {y}, y ≠ m → (updateEnv m (fun b => { b with val := some (.map fs) }) env0).lookup y =
      env0.lookup y := fun hy => by rw [lookup_updateEnv]; simp [hy]
  refine hs.havocAt (updateEnv_vrel (A := [m]) (x := m) (f := fun b => { b with val := some (.map fs) })
    (fun _ => ⟨rfl, .inr (List.mem_singleton_self m)⟩) env0) (weaker_refl Γ)
    (EnvFits.update (fun w hw => by cases hw; exact hfit) hs.r.fits)
    (by unfold ND; rw [updateEnv_fst]; exact hs.r.nd) ?hty ?hval ?hplain ?hclo
  · intro y b' T w hb' ht hw hT
    by_cases hy : y = m
    · subst hy; rw [Lm] at hb'; cases hb'; cases hw
      rw [hbt] at ht; cases ht
      have h0 := hs.r.hasTy y b vi.ty _ hb hbt hv hok
      rw [hty] at h0 ⊢
      cases h0 with
      | map h1 h2 =>
          exact .map (fun kv h => (hfs kv h).elim (h1 kv) (·.1)) (fun kv h => (hfs kv h).elim (h2 kv) (·.2.1))
    · rw [Ly hy] at hb'; exact hs.r.hasTy y b' T w hb' ht hw hT
  · intro y vi' b' w hl' hd hb' hw
    by_cases hy : y = m
    · subst hy; rw [hl] at hl'; cases hl'; exact .free hnp
    · rw [Ly hy] at hb'
      refine ValTy.relist (hs.r.posok y vi' hl') (fun xs _ c vs hc hcv => ?_) (hs.r.valty y vi' b' w hl' hd hb' hw)
      have hxm : xs ≠ m := by
        intro e; subst e; rw [hb] at hc; cases hc; rw [hv] at hcv; cases hcv
      exact ⟨c, vs, by rw [Ly hxm]; exact hc, hcv, rfl⟩
  · intro y hy vi' hl'
    simp at hy; subst hy; rw [hl] at hl'; cases hl'; exact VarInfo.typedB_of_role (by rw [hr]; rfl)
  · intro y vi' b' w hl' hb' hw
    by_cases hy : y = m
    · subst hy; rw [hl] at hl'; cases hl'; rw [Lm] at hb'; cases hb'; cases hw
      have h0 := hs.r.clo y vi b _ hl hb hv
      rw [hty] at h0 ⊢
      rcases CloTy.map_inv h0 with h1 | ⟨es', he, h1, h2⟩
      · obtain ⟨h1, h2⟩ := h1
        exact .free (by simp [Ty.hasFn, h1, h2])
      · injection he with he; subst he
        exact .map (fun kv h => (hfs kv h).elim (h1 kv) (·.2.2.1)) (fun kv h => (hfs kv h).elim (h2 kv) (·.2.2.2))
    · rw [Ly hy] at hb'; exact hs.r.clo y vi' b' w hl' hb' hw

/-- **T7 for `mapPut m k x`** (`put(m, k, x)`, R-17-MAP-2, R-15-WITH-4): the key's obligations, and its
binding to the key type, are discharged by the analysis; `x` is moved out and `m` takes the new entry
(inserted, or replacing a present key's value, which is released); the map owner's abstract value is
havocked. -/
theorem stmt_mapPut {cx : Ctx} {n : Nat} {fcP : PCx} {fcC : FnCx} {st : AFState} {Γ : Env} {s : St}
    {m : String} {k : Expr} {x : String} {fl : Flow} {r : Option Env} (ihE : ExprOK cx n) (ihR : RelOK cx n)
    (hP : fcP.prog = cx.prog) (hC : fcC.prog = cx.prog) (hs : SInv cx.prog st.b Γ s.env) (hfh : RelDom.FHolds cx.prog st.f s.env) (hnd : NDE Γ)
    (ha : astmt fcP st (.mapPut m k x) = .ok fl) (hc : checkMapPut fcC Γ m k x = .ok r) :
    SPost cx.prog fcP st Γ s.env [.mapPut m k x] fl r
      ((ExceptT.run (execStmt cx (n + 1) (.mapPut m k x))).run s) := by
  obtain ⟨vi, kt, vt, vx, hl, hd, hty, hlent, hr, hrel, hkt, hord, hlx, hdx, hxm, hlentx, hrx, hvt, hk, rfl⟩ :=
    checkMapPut_ok hc
  have hmx : m ≠ x := fun e => hxm e.symm
  rw [hC] at hrel
  have hc0 : checkStmt fcC Γ (.mapPut m k x) = .ok (some (Γ.modify x fun vi => { vi with dead := true })) := by
    rw [checkStmt]; exact hc
  obtain ⟨hext, hnd'⟩ := check_ext (KSub.self _) hnd hc0
  simp only [astmt, except_bind_eq_ok] at ha
  obtain ⟨a, hae, ha⟩ := ha
  split at ha
  rotate_left
  · simp [unproven, throw, throwThe, MonadExceptOf.throw] at ha
  rename_i kt' vt' hstm
  simp only [except_bind_eq_ok, except_pure_eq_ok] at ha
  obtain ⟨a', hbk, rfl⟩ := ha
  have hkt' : kt' = kt := by
    unfold AState.tyOf at hstm
    cases hsl : st.b.lookup m with
    | none => rw [hsl] at hstm; cases hstm
    | some p =>
        obtain ⟨t', a''⟩ := p
        rw [hsl] at hstm
        simp only [Option.map_some, Option.some.injEq] at hstm
        subst hstm
        have := hs.agree m vi _ _ hl hd hsl
        rw [hty] at this; cases this; rfl
  subst kt'
  have hok : vi.ty.positionOk = true := hs.r.posok m vi hl
  have hnp : vi.ty.hasPosition = false := by rw [hty] at hok ⊢; simpa [Ty.positionOk] using hok
  have hnpk : kt.hasPosition = false := by rw [hty] at hnp; simp [Ty.hasPosition] at hnp; exact hnp.1
  have hokk : kt.positionOk = true := positionOk_sub hnpk
  have hpb : ∀ w, PosBound kt w := fun w => by
    unfold PosBound; split <;> simp_all [Ty.hasPosition]
  have : execStmt cx (n + 1) (.mapPut m k x) = (do
      let k0 ← evalExpr cx n k
      let b ← lookup m
      let some (.map es) := b.val | stuck s!"mapPut into {m}, which is not a live map"
      let some (.map kt _) := b.ty | stuck s!"mapPut into {m}, which is not map-typed"
      let kv ← conform kt k0
      let bx ← lookup x
      let some v := bx.val | stuck s!"mapPut of dead binding {x}"
      match removeEntry kv es with
      | none =>
          let mv ← evalPrim .insert [.map es, kv, v]
          setVal x none
          setVal m (some mv)
      | some (w, _) =>
          setVal x none
          setVal m (some (.map (replaceEntry kv v es)))
          let q ← releaseAll (relStepOf cx (callRelease cx n)) (w.relUnits cx.prog)
          if let some p := q then throw (.panic p)) := by rw [execStmt]; rfl
  rw [this]
  have hE := ihE (fcP.withF st.f) fcC st.b Γ s k a kt false hP hC hs.einv hfh hae (.inr hk)
  refine run_bind_cases (fun k0 s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact spost_quiet hE.2 hE.1 hs.r hnd
  rw [h1] at hE
  obtain ⟨he1, hck, hfk, _, hclk⟩ := hE
  have hs1 : SInv cx.prog st.b Γ s1.env := he1 ▸ hs
  refine run_bind_cases (fun b s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · have hlk := lookup_post (x := m) s1 s1 rfl
    rw [h2] at hlk; obtain ⟨rfl, _, rfl⟩ := hlk; exact spost_quiet trivial he1 hs.r hnd
  have hlk := lookup_post (x := m) s1 s1 rfl
  rw [h2] at hlk
  obtain ⟨e2, hb⟩ := hlk
  subst s2
  have hbt : b.ty = some vi.ty := hs1.r.plain m vi b hl (VarInfo.typedB_of_role (by rw [hr]; rfl)) hb
  split
  rotate_left
  · simp only [stuck, run_throw]; exact spost_quiet trivial he1 hs.r hnd
  rename_i es hv
  have hbt' : b.ty = some (.map kt vt) := by rw [hbt, hty]
  simp only [hbt']
  have hfit : Fits (.map es) := hs1.r.fits _ (List.lookup_mem' hb) _ hv
  -- the key bound to the key type
  refine run_bind_cases (fun kv s3 h3 => ?_) (fun e3 s3 h3 => ?_)
  rotate_left
  · have hcf := conform_t7 (what := s!"put key into {m}") s1 hokk hck hfk hbk s1 rfl
    rw [h3] at hcf; obtain ⟨rfl, hnl⟩ := hcf; exact spost_quiet hnl he1 hs.r hnd
  have hcf := conform_t7 (what := s!"put key into {m}") s1 hokk hck hfk hbk s1 rfl
  rw [h3] at hcf
  obtain ⟨e3, hbp, hfkv⟩ := hcf
  subst s3
  have hkT : HasTy kt kv := (hbp (hpb kv)).2
  have hkC : CloTy cx.prog kt kv := conform_cloTy hclk h3
  refine run_bind_cases (fun bx s4 h4 => ?_) (fun e4 s4 h4 => ?_)
  rotate_left
  · have hlk := lookup_post (x := x) s1 s1 rfl
    rw [h4] at hlk; obtain ⟨rfl, _, rfl⟩ := hlk; exact spost_quiet trivial he1 hs.r hnd
  have hlk := lookup_post (x := x) s1 s1 rfl
  rw [h4] at hlk
  obtain ⟨e4, hbx⟩ := hlk
  subst s4
  split
  rotate_left
  · simp only [stuck, run_throw]; exact spost_quiet trivial he1 hs.r hnd
  rename_i v hvx
  have hbtx : bx.ty = some vx.ty := hs1.r.plain x vx bx hlx (VarInfo.typedB_of_role (by rw [hrx]; rfl)) hbx
  have hvT : HasTy vt v := hvt ▸ hs1.r.hasTy x bx vx.ty v hbx hbtx hvx (hs1.r.posok x vx hlx)
  have hvC : CloTy cx.prog vt v := hvt ▸ hs1.r.clo x vx bx v hlx hbx hvx
  have hfv : Fits v := hs1.r.fits _ (List.lookup_mem' hbx) _ hvx
  -- `x` moved out: dead in `Check`'s environment, its binding without a value
  have hK : SInv cx.prog st.b (Γ.modify x fun vi => { vi with dead := true })
      (updateEnv x (fun b => { b with val := none }) s1.env) := hs1.kill hlx hrx hbx
  have hlm' : (Γ.modify x fun vi => { vi with dead := true }).lookup m = some vi := by
    rw [lookup_modify, if_neg hmx, hl]
  have hb2 : (updateEnv x (fun b => { b with val := none }) s1.env).lookup m = some b := by
    rw [lookup_updateEnv, if_neg hmx]; exact hb
  have hal : ∀ env', env'.map Prod.fst = s.env.map Prod.fst → Aligned st.b s.env (st.b.havoc [m]) env' :=
    fun env' he => aligned_havoc [m] he
  cases hre : removeEntry kv es with
  | none =>
      dsimp only
      cases hins : insertEntry kv v es with
      | none =>
          refine run_bind_cases (fun mv s5 h5 => ?_) (fun e5 s5 h5 => ?_)
          · simp only [evalPrim, hins, stuck, run_throw] at h5; cases h5
          · simp only [evalPrim, hins, stuck, run_throw] at h5; cases h5
            exact spost_quiet (e := .stuck _) trivial he1 hs.r hnd
      | some es' =>
          simp only [evalPrim, hins, grown]
          split
          rotate_left
          · refine run_bind_cases (fun _ _ h => ?_) (fun e s' h => ?_)
            · simp only [raise, run_throw] at h; cases h
            · simp only [raise, run_throw] at h; cases h
              exact spost_quiet (by simp [NoLogic, Panic.cls, Catalogue.cls]) he1 hs.r hnd
          rename_i hlen
          simp only [pure_bind]
          refine run_bind_cases (fun u s5 h5 => ?_) (fun e5 s5 h5 => ?_)
          rotate_left
          · have := setVal_post (x := x) (o := none) s1 s1 rfl; rw [h5] at this; exact this.elim
          have he5 := setVal_post (x := x) (o := none) s1 s1 rfl
          rw [h5] at he5
          have hm6 := setVal_post (x := m) (o := some (.map es')) s5 s5 rfl
          revert hm6
          rcases (ExceptT.run (setVal m (some (.map es')))).run s5 with ⟨r6, s6⟩
          intro hm6
          cases r6 with
          | error e => exact hm6.elim
          | ok u =>
              have hfs : ∀ e ∈ es', e ∈ es ∨ (HasTy kt e.1 ∧ HasTy vt e.2 ∧ CloTy cx.prog kt e.1 ∧ CloTy cx.prog vt e.2) :=
                fun e he => by
                  rcases insertEntry_mem hins e he with rfl | h
                  · exact .inr ⟨hkT, hvT, hkC, hvC⟩
                  · exact .inl h
              have hfit' : Fits (.map es') := by
                obtain ⟨hl0, hk0, hv0⟩ := hfit.map_inv
                refine .map _ (by omega) (fun e he => ?_) (fun e he => ?_)
                · rcases insertEntry_mem hins e he with rfl | h
                  · exact hfkv
                  · exact hk0 e h
                · rcases insertEntry_mem hins e he with rfl | h
                  · exact hfv
                  · exact hv0 e h
              have hS : SInv cx.prog (st.b.havoc [m]) (Γ.modify x fun vi => { vi with dead := true }) s6.env := by
                rw [hm6, he5]; exact hK.mapNew hlm' hr hty hb2 hv hfs hfit'
              exact ⟨_, _, rfl, rfl, RelDom.fholds_nil, hS, hnd', hext,
                hal _ (by rw [hm6, he5, updateEnv_fst, updateEnv_fst, he1])⟩
  | some pr =>
      obtain ⟨w, rest⟩ := pr
      dsimp only
      obtain ⟨⟨kv0, hkv0, hw0⟩, _, _⟩ := removeEntry_spec hre
      have hU0 := relUnits_binding (pre := []) hs1.r hb hbt hv (hs1.r.posok m vi hl) hrel
      have hU : ∀ u ∈ w.relUnits cx.prog, UnitOK7 cx.prog u := fun u hu =>
        hU0 u (by rw [Val.relUnits]; exact relUnitsPairs_mem hkv0 u (hw0 ▸ hu))
      refine run_bind_cases (fun u s5 h5 => ?_) (fun e5 s5 h5 => ?_)
      rotate_left
      · have := setVal_post (x := x) (o := none) s1 s1 rfl; rw [h5] at this; exact this.elim
      have he5 := setVal_post (x := x) (o := none) s1 s1 rfl
      rw [h5] at he5
      refine run_bind_cases (fun u s6 h6 => ?_) (fun e6 s6 h6 => ?_)
      rotate_left
      · have := setVal_post (x := m) (o := some (.map (replaceEntry kv v es))) s5 s5 rfl
        rw [h6] at this; exact this.elim
      have he6 := setVal_post (x := m) (o := some (.map (replaceEntry kv v es))) s5 s5 rfl
      rw [h6] at he6
      have hfs : ∀ e ∈ replaceEntry kv v es,
          e ∈ es ∨ (HasTy kt e.1 ∧ HasTy vt e.2 ∧ CloTy cx.prog kt e.1 ∧ CloTy cx.prog vt e.2) := fun e he => by
        rcases (replaceEntry_spec (k := kv) (v := v) (es := es)).2 e he with h | rfl
        · exact .inl h
        · exact .inr ⟨hkT, hvT, hkC, hvC⟩
      have hS6 : SInv cx.prog (st.b.havoc [m]) (Γ.modify x fun vi => { vi with dead := true }) s6.env := by
        rw [he6, he5]; exact hK.mapNew hlm' hr hty hb2 hv hfs (replaceEntry_fits hfit hfkv hfv)
      have hn6 : s6.env.map Prod.fst = s.env.map Prod.fst := by rw [he6, he5, updateEnv_fst, updateEnv_fst, he1]
      refine run_bind_cases (fun q s7 h7 => ?_) (fun e7 s7 h7 => ?_)
      rotate_left
      · have := releaseAll_postG ihR (relStep_quiet cx n) s6.env _ hU s6 rfl
        rw [h7] at this; obtain ⟨he, hf⟩ := this
        have hal7 := hal s7.env (by rw [he, hn6])
        exact spost_quiet' (by rcases hf with rfl | ⟨_, rfl⟩ | rfl <;> trivial) (he ▸ hS6.r) hnd' hext
          hal7.2.2.2.1 hal7.2.2.2.2
      have hq := releaseAll_postG ihR (relStep_quiet cx n) s6.env _ hU s6 rfl
      rw [h7] at hq
      obtain ⟨he7, hqc⟩ := hq
      have hS7 : SInv cx.prog (st.b.havoc [m]) (Γ.modify x fun vi => { vi with dead := true }) s7.env := he7 ▸ hS6
      have hal7 := hal s7.env (by rw [he7, hn6])
      cases q with
      | none => exact ⟨_, _, rfl, rfl, RelDom.fholds_nil, hS7, hnd', hext, hal7⟩
      | some p =>
          exact spost_quiet' (e := .panic p) (hqc p rfl) hS7.r hnd' hext hal7.2.2.2.1 hal7.2.2.2.2

end Core
