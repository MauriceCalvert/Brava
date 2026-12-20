/-
Featherweight Brava — the map clear step (`Stmt.mapClear m`, R-15-WITH-28, #811).

`mapClear m` empties a map owner and releases every value it held: the split of `T1Map` with the
whole value as the removed one and no entry left. The lemmas below are `TInvB.mapSplit`,
`TInvN.mapSplit` and `TInvN.mapRelease` with that split (`rest = []`, `w = .map es`).
-/
import Featherweight.T1MapTake

namespace Core

open Core.Proof

/-- **The map split keeps the relaxed invariant**: the owner `m` keeps the remaining entries, and the
removed value's handles are counted outside the frame. -/
theorem TInvB.mapClearSplit {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {m : String} {vi : VarInfo}
    {b : Binding} {kt vt : Ty} {es : List (Val × Val)}
    (hT : TInvB p Γ s L) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner) (hty : vi.ty = .map kt vt)
    (hkt : kt.hasHandle = false) (hlent : Env.lentFrom Γ m = false)
    (hb : s.env.lookup m = some b) (hv : b.val = some (.map es))
    (he : s'.env = updateEnv m (fun b => { b with val := some (.map []) }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') : TInvB p Γ s' ((Val.map es).handles ++ L) := by
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  have hB := hT.bind m vi b hl hb
  have hd : vi.dead = false := by
    cases hdd : vi.dead
    · rfl
    · have := (hB.owner hr).mp hdd; rw [hv] at this; cases this
  have hsub : ∀ kv ∈ ([] : List (Val × Val)), kv ∈ es := fun kv h => by simp at h
  have hwt : WT p (.map kt vt) (.map es) := hty ▸ hB.wt (.inl hd) _ hv
  obtain ⟨es0, e0, hwk, hwv⟩ := WT.map_inv hwt
  cases e0
  have hkey : ∀ kv ∈ es, kv.1.handles = [] := fun kv hkv => WT.handles_nil (hwk kv hkv) hkt
  have hsx : ∀ {y vs}, Γ.lookup y = some vs → vs.role ≠ .withOwner → y ≠ m := fun hy hro e => by
    subst e; rw [hl] at hy; cases hy; exact hro hr
  refine ⟨hT.nd, hen.trans hT.names, hT.nores, ?bind, hT.wf, ?own, ?outer, ?borrow, hT.deep, ho⟩
  · intro y vi0 c' hy hc'
    by_cases hym : y = m
    · subst hym
      rw [hl] at hy; cases hy
      rw [he, lookup_update_self hb] at hc'; cases hc'
      have hvt : ValTy s.env (.map kt vt) (.map es) := hty ▸ hB.valty hd _ hv
      have hvt' : ValTy s'.env (.map kt vt) (.map es) :=
        ValTy.relist (by rw [← hty]; exact (hT.wf y vi hl).posok) (fun xs hxs => by simp [Ty.positionList?] at hxs) hvt
      have hvs := ValTy.map_inv hvt'
      refine ⟨fun _ v hv' => ?_, fun _ => rfl, fun _ v hv' => ?_, hB.typed, fun _ => rfl,
        fun _ => by simp [hd], fun _ v hv' => ?_⟩
      · simp only [Option.some.injEq] at hv'; subst hv'
        rw [hty]; exact .map (fun kv h => hwk kv (hsub kv h)) (fun kv h => hwv kv (hsub kv h))
      · simp only [Option.some.injEq] at hv'; subst hv'
        rw [hty]; exact .map (fun kv h => (hvs kv (hsub kv h)).1) (fun kv h => (hvs kv (hsub kv h)).2)
      · simp only [Option.some.injEq] at hv'; subst hv'
        rw [hty]; exact conformed_subMap (hty ▸ hB.conf hr _ hv) hsub
    · rw [he, lookup_update_ne hym] at hc'
      have hB' := hT.bind y vi0 c' hy hc'
      refine ⟨hB'.wt, hB'.live, fun hd' v hv' => ?_, hB'.typed, hB'.kept, hB'.owner, hB'.conf⟩
      refine ValTy.relist (hT.wf y vi0 hy).posok (fun z hz c vs hc hcv => ?_) (hB'.valty hd' v hv')
      have hzm : z ≠ m := by
        intro e; subst e
        exact (hT.wf y vi0 hy).posOwn z vi hz hl hr
      exact ⟨c, vs, by rw [he, lookup_update_ne hzm]; exact hc, hcv, rfl⟩
  · rw [hlive, he]
    refine hT.own.trans ?_
    have hp := ownedOf_mapSplit hb hv (by simp [Val.handles, Val.handlesPairs] : (Val.map es).handles.Perm ((Val.map es).handles ++ (Val.map ([] : List (Val × Val))).handles)) hT.nd hl hr
    refine (hp.append_right L).trans ?_
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right L
  · intro y vi0 c' v hy hro hno hd' hc' hv' i hi
    rw [he, lookup_update_ne (hsx hy hro)] at hc'
    exact List.mem_append_right _ (hT.outer y vi0 c' v hy hro hno hd' hc' hv' i hi)
  · intro y vi0 src c' v hy hro hd' hc' hv'
    have hym : y ≠ m := by
      intro e; subst e; rw [hl] at hy; cases hy; rw [hr] at hro; cases hro
    rw [he, lookup_update_ne hym] at hc'
    have hsrc : src ≠ m := by
      intro e; subst e
      rw [Env.lentFrom_dead hlent hy hro] at hd'; cases hd'
    exact (hT.borrow y vi0 src c' v hy hro hd' hc' hv').mono rfl (fun vs hls hrs => ⟨vs, hls, hrs⟩)
      (fun _ _ _ => by rw [he, lookup_update_ne hsrc]) fun _ h => List.mem_append_right _ h

theorem TInvN.mapClearSplit {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {m : String} {vi : VarInfo}
    {b : Binding} {kt vt : Ty} {es : List (Val × Val)}
    (hT : TInvN p Γ s L) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner) (hty : vi.ty = .map kt vt)
    (hkt : kt.hasHandle = false) (hlent : Env.lentFrom Γ m = false)
    (hb : s.env.lookup m = some b) (hv : b.val = some (.map es))
    (he : s'.env = updateEnv m (fun b => { b with val := some (.map []) }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') : TInvN p Γ s' ((Val.map es).handles ++ L) :=
  ⟨hT.toTInvB.mapClearSplit hl hr hty hkt hlent hb hv he hlive ho⟩

/-- **Releasing the removed value restores the frame**: after the split, a release of exactly the
removed value's handles leaves the invariant at `L`. -/
theorem TInvN.mapClearRelease {p : Program} {Γ : Env} {s s' s'' : St} {L : List HandleId} {m : String}
    {vi : VarInfo} {b : Binding} {kt vt : Ty} {es : List (Val × Val)}
    (hT : TInvN p Γ s L) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner) (hty : vi.ty = .map kt vt)
    (hkt : kt.hasHandle = false) (hlent : Env.lentFrom Γ m = false)
    (hb : s.env.lookup m = some b) (hv : b.val = some (.map es))
    (he : s'.env = updateEnv m (fun b => { b with val := some (.map []) }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') (he'' : s''.env = s'.env) (hl'' : s'.live.Perm ((Val.map es).handles ++ s''.live))
    (ho'' : OwnInv s'') : TInvN p Γ s'' L := by
  have h1 := hT.mapClearSplit hl hr hty hkt hlent hb hv he hlive ho
  have hsx : ∀ {y vs}, Γ.lookup y = some vs → vs.role ≠ .withOwner → y ≠ m := fun hy hro e => by
    subst e; rw [hl] at hy; cases hy; exact hro hr
  refine h1.dropOuters he'' hl'' ho'' ?_ ?_
  · intro y vi0 c' v hy hro hno hd' hc' hv' i hi
    rw [he, lookup_update_ne (hsx hy hro)] at hc'
    exact hT.outer y vi0 c' v hy hro hno hd' hc' hv' i hi
  · intro y vi0 src c' v hy hro hd' hc' hv'
    have hym : y ≠ m := by
      intro e; subst e; rw [hl] at hy; cases hy; rw [hr] at hro; cases hro
    rw [he, lookup_update_ne hym] at hc'
    have hsrc : src ≠ m := by
      intro e; subst e
      rw [Env.lentFrom_dead hlent hy hro] at hd'; cases hd'
    exact (hT.borrow y vi0 src c' v hy hro hd' hc' hv').mono rfl (fun vs hls hrs => ⟨vs, hls, hrs⟩)
      (fun _ _ _ => by rw [he, lookup_update_ne hsrc]) fun _ h => h


/-- **T1 for `mapClear m`**: empty the map owner, then release every value it held (R-15-WITH-28,
R-15-WITH-13); the frame and `Check`'s environment are unchanged. -/
theorem stmt1_mapClear {cx : Ctx} {n : Nat} {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId}
    {m : String} {r : Option Env}
    (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hc : checkMapClear fc Γ m = .ok r) :
    TPost cx.prog fc Γ L [.mapClear m] r ((ExceptT.run (execStmt cx (n + 1) (.mapClear m))).run s) := by
  obtain ⟨vi, kt, vt, hl, hd, hty, hlent, hr, hrel, hkt, rfl⟩ := checkMapClear_ok hc
  rw [hP] at hrel
  rw [execStmt]
  obtain ⟨b, hb⟩ := hs.inEnv hl
  have hB := hs.bind m vi b hl hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hB.live hd)
  have hwt := hB.wt (.inl hd) v hv
  have hU0 : ∀ u ∈ v.relUnits cx.prog, UnitOK cx.prog u :=
    relUnits_ok v hrel hwt (fun _ => hB.conf hr v hv)
  have hil : ∀ i ∈ v.handles, i ∈ s.live := hs.einv.hlive m vi b v hl hd hb hv
  have hnd := hs.owned_nodup hl hr hb hv
  rw [hty] at hwt
  obtain ⟨es, rfl, hwk, _⟩ := WT.map_inv hwt
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s2 ⟨h2, e2⟩ => ?_
  subst s2; subst b'
  simp only [hv]
  refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s3 h3 => ?_
  subst h3
  refine Hoare.bind' (Hoare.conseq (releaseAll_liveG (s0 := { s with env := updateEnv m (fun b => { b with val := some (.map []) }) s.env }) ihR hU0 (by rw [relUnits_handles]; exact hnd)
    (by rw [relUnits_handles]; exact hil) hs.ownInv) (fun _ h => h) (fun _ _ h => h)
    (fun e _ h => by rcases h with rfl | rfl <;> trivial)) fun q =>
    Hoare.intro fun s4 ⟨he4, hp4, ho4⟩ => ?_
  rw [relUnits_handles] at hp4
  have hs4 : TInvN cx.prog Γ s4 L :=
    hs.mapClearRelease (s' := { s with env := updateEnv m (fun b => { b with val := some (.map []) }) s.env })
      hl hr hty hkt hlent hb hv rfl rfl hs.ownInv he4 hp4 (ho4 hs.ownInv)
  cases q with
  | none => exact Hoare.pure' fun _ h => by subst h; exact ⟨Γ, rfl, AtP.refl hs4⟩
  | some p => exact Hoare.throw' fun _ h => by subst h; exact ⟨Γ, (AtP.refl hs4).toP⟩

end Core
