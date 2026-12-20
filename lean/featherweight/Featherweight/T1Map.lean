/-
Featherweight Brava — the map split (stage 2 of D-B2/#713 in `HANDLE_CONTAINERS_PLAN.md`;
R-15-WITH-8, R-15-WITH-13).

`Stmt.mapRelease m k` and `Stmt.mapTake x m k` remove the entry at key `k` of a map owner `m`.
The owner keeps the remaining entries; the handles of the removed value leave its ownership. The
lemmas here split an owner's handles into "the value at `k`" and "the rest" (`removeEntry_handles`,
`ownedOf_mapSplit`), and show the invariant survives the split with the removed value's handles
counted outside the frame (`TInvB.mapSplit`, `TInvN.mapSplit`): the next step releases them
(`mapRelease`, a `releaseAll` of exactly those handles) or hands them to a fresh owner
(`mapTake`). The key type carries no handle (a map's keys are compared, never owned), and nobody
borrows from `m` (`Env.lentFrom Γ m = false`, R-15-WITH-17): a borrower of `m` may alias the removed
value.
-/
import Featherweight.T1Unit

namespace Core

open Core.Proof

/-- **The handles of a map split at a removed entry**: the removed entry (key and value) and the
remaining entries, up to order. -/
theorem removeEntry_handles {k w : Val} : ∀ {es rest : List (Val × Val)}, removeEntry k es = some (w, rest) →
    ∃ kv ∈ es, kv.2 = w ∧ (Val.handlesPairs es).Perm (kv.1.handles ++ w.handles ++ Val.handlesPairs rest)
  | [], _, h => by simp [removeEntry] at h
  | (k', v') :: es, rest, h => by
      unfold removeEntry at h
      split at h
      · cases h; exact ⟨_, List.mem_cons_self .., rfl, by simp [Val.handlesPairs]⟩
      · cases hr : removeEntry k es with
        | none => rw [hr] at h; cases h
        | some p =>
            obtain ⟨w', r'⟩ := p
            rw [hr] at h; cases h
            obtain ⟨kv, hkv, e, hp⟩ := removeEntry_handles hr
            refine ⟨kv, List.mem_cons_of_mem _ hkv, e, ?_⟩
            simp only [Val.handlesPairs]
            refine (hp.append_left (k'.handles ++ v'.handles)).trans ?_
            rw [← List.append_assoc (k'.handles ++ v'.handles), ← List.append_assoc (kv.1.handles ++ w.handles)]
            exact List.perm_append_comm.append_right _
      · cases h

/-- With keys that hold no handle, the map's handles are the removed value's and the rest's. -/
theorem removeEntry_handles' {k w : Val} {es rest : List (Val × Val)} (h : removeEntry k es = some (w, rest))
    (hkey : ∀ kv ∈ es, kv.1.handles = []) :
    (Val.map es).handles.Perm (w.handles ++ (Val.map rest).handles) := by
  obtain ⟨kv, hkv, _, hp⟩ := removeEntry_handles h
  rw [hkey kv hkv] at hp
  simpa [Val.handles] using hp

/-- **A map owner keeping the rest of its entries** gives up exactly the removed value's handles. -/
theorem ownedOf_mapSplit {env : List (String × Binding)} {m : String} {v v' w : Val} {b : Binding}
    (hb : env.lookup m = some b) (hv : b.val = some v) (hp : v.handles.Perm (w.handles ++ v'.handles)) :
    ∀ {Γ : Env}, NDE Γ → ∀ {vi : VarInfo}, Γ.lookup m = some vi → vi.role = .withOwner →
      (ownedOf Γ env).Perm (w.handles ++ ownedOf Γ (updateEnv m (fun b => { b with val := some v' }) env))
  | [], _, _, hl, _ => by simp at hl
  | (y, a) :: Γ, hnd, vi, hl, hr => by
      rw [ownerItem_toList, ownerItem_toList]
      have hnd' : NDE Γ := (List.nodup_cons.mp hnd).2
      by_cases hy : m = y
      · subst hy
        simp at hl; subst hl
        have hnot : m ∉ Γ.map Prod.fst := (List.nodup_cons.mp hnd).1
        have hc : ownedOf Γ (updateEnv m (fun b => { b with val := some v' }) env) = ownedOf Γ env :=
          ownedOf_congr fun z hz => lookup_update_ne (fun e => hnot (e ▸ hz))
        rw [hc]
        obtain ⟨bt, bv⟩ := b
        simp only at hv; subst hv
        simp only [ownerItem, hr, ↓reduceIte, hb, lookup_update_self hb]
        rw [← List.append_assoc]
        exact hp.append_right _
      · rw [lookup_cons_ne hy] at hl
        have ih := ownedOf_mapSplit hb hv hp hnd' hl hr
        have hi : ownerItem (updateEnv m (fun b => { b with val := some v' }) env) (y, a) = ownerItem env (y, a) := by
          unfold ownerItem; simp only [lookup_update_ne (Ne.symm hy)]
        rw [hi]
        have e1 := List.Perm.append_left (ownerItem env (y, a)) ih
        rw [← List.append_assoc] at e1
        refine e1.trans ?_
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _

/-- A conformed map's sub-map (entries among its entries) is conformed. -/
theorem conformed_subMap {kt vt : Ty} {es rest : List (Val × Val)} (hc : Conformed (.map kt vt) (.map es))
    (hsub : ∀ kv ∈ rest, kv ∈ es) : Conformed (.map kt vt) (.map rest) := by
  have hst : ∀ kv : Val × Val, StPres ((fun kv => do pure ((← conform kt kv.1), (← conform vt kv.2))) kv :
      M (Val × Val)) := fun _ =>
    StPres.bind' (conform_st _ _) fun _ => StPres.bind' (conform_st _ _) fun _ => StPres.pure' _
  have hm : ∀ s, (ExceptT.run (es.mapM (fun kv => do pure ((← conform kt kv.1), (← conform vt kv.2))))).run s
      = (.ok es, s) := fun s => by
    have h1 := hc s
    simp only [conform] at h1
    exact run_ok_map_inv (g := Val.map) (fun _ e => by cases e; rfl) (StPres.mapM' hst _) h1
  have hel := mapM_conformed_inv hst hm
  intro s
  simp only [conform]
  rw [run_map_eq', mapM_conformed (fun kv hkv => hel kv (hsub kv hkv)) s]

/-- **The map split keeps the relaxed invariant**: the owner `m` keeps the remaining entries, and the
removed value's handles are counted outside the frame. -/
theorem TInvB.mapSplit {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {m : String} {vi : VarInfo}
    {b : Binding} {kt vt : Ty} {kv w : Val} {es rest : List (Val × Val)}
    (hT : TInvB p Γ s L) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner) (hty : vi.ty = .map kt vt)
    (hkt : kt.hasHandle = false) (hlent : Env.lentFrom Γ m = false)
    (hb : s.env.lookup m = some b) (hv : b.val = some (.map es)) (hre : removeEntry kv es = some (w, rest))
    (he : s'.env = updateEnv m (fun b => { b with val := some (.map rest) }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') : TInvB p Γ s' (w.handles ++ L) := by
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  have hB := hT.bind m vi b hl hb
  have hd : vi.dead = false := by
    cases hdd : vi.dead
    · rfl
    · have := (hB.owner hr).mp hdd; rw [hv] at this; cases this
  obtain ⟨_, hsub⟩ := (removeEntry_spec hre).2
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
    have hp := ownedOf_mapSplit hb hv (removeEntry_handles' hre hkey) hT.nd hl hr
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

theorem TInvN.mapSplit {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {m : String} {vi : VarInfo}
    {b : Binding} {kt vt : Ty} {kv w : Val} {es rest : List (Val × Val)}
    (hT : TInvN p Γ s L) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner) (hty : vi.ty = .map kt vt)
    (hkt : kt.hasHandle = false) (hlent : Env.lentFrom Γ m = false)
    (hb : s.env.lookup m = some b) (hv : b.val = some (.map es)) (hre : removeEntry kv es = some (w, rest))
    (he : s'.env = updateEnv m (fun b => { b with val := some (.map rest) }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') : TInvN p Γ s' (w.handles ++ L) :=
  ⟨hT.toTInvB.mapSplit hl hr hty hkt hlent hb hv hre he hlive ho⟩

/-- **Releasing the removed value restores the frame**: after the split, a release of exactly the
removed value's handles leaves the invariant at `L`. -/
theorem TInvN.mapRelease {p : Program} {Γ : Env} {s s' s'' : St} {L : List HandleId} {m : String}
    {vi : VarInfo} {b : Binding} {kt vt : Ty} {kv w : Val} {es rest : List (Val × Val)}
    (hT : TInvN p Γ s L) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner) (hty : vi.ty = .map kt vt)
    (hkt : kt.hasHandle = false) (hlent : Env.lentFrom Γ m = false)
    (hb : s.env.lookup m = some b) (hv : b.val = some (.map es)) (hre : removeEntry kv es = some (w, rest))
    (he : s'.env = updateEnv m (fun b => { b with val := some (.map rest) }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') (he'' : s''.env = s'.env) (hl'' : s'.live.Perm (w.handles ++ s''.live))
    (ho'' : OwnInv s'') : TInvN p Γ s'' L := by
  have h1 := hT.mapSplit hl hr hty hkt hlent hb hv hre he hlive ho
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

/-- **T1 for `mapRelease m k`**: evaluate the key, remove its entry (if any) and release the removed
value (R-15-WITH-8, R-15-WITH-13); the frame and `Check`'s environment are unchanged. -/
theorem stmt1_mapRelease {cx : Ctx} {n : Nat} {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId}
    {m : String} {k : Expr} {r : Option Env} (ihE : ExprOK1 cx n)
    (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hc : checkMapRelease fc Γ m k = .ok r) :
    TPost cx.prog fc Γ L [.mapRelease m k] r ((ExceptT.run (execStmt cx (n + 1) (.mapRelease m k))).run s) := by
  obtain ⟨vi, kt, vt, hl, hd, hty, hlent, hr, hrel, hkt, hk, rfl⟩ := checkMapRelease_ok hc
  rw [hP] at hrel
  rw [execStmt]
  have hE := ihE fc Γ s k kt false hP hs.einv (.inr hk)
  refine run_bind_cases (fun kv s1 h1 => ?_) (fun err s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact tpost_expr_err hs h1 hE
  rw [h1] at hE
  obtain ⟨_, _, _, hl1⟩ := hE
  have he1 := env_expr h1
  have hs1 : TInvN cx.prog Γ s1 L := hs.step he1 hl1 (step_expr (p := cx.prog) (Γ := Γ) h1 hs.einv hl1).own
  obtain ⟨b, hb⟩ := hs1.inEnv hl
  have hB := hs1.bind m vi b hl hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hB.live hd)
  have hwt := hB.wt (.inl hd) v hv
  have hU0 : ∀ u ∈ v.relUnits cx.prog, UnitOK cx.prog u :=
    relUnits_ok v hrel hwt (fun _ => hB.conf hr v hv)
  have hil : ∀ i ∈ v.handles, i ∈ s1.live := hs1.einv.hlive m vi b v hl hd hb hv
  have hnd := hs1.owned_nodup hl hr hb hv
  rw [hty] at hwt
  obtain ⟨es, rfl, hwk, _⟩ := WT.map_inv hwt
  have hkey : ∀ kv ∈ es, kv.1.handles = [] := fun kv hkv => WT.handles_nil (hwk kv hkv) hkt
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s2 ⟨h2, e2⟩ => ?_
  subst s2; subst b'
  simp only [hv]
  cases hre : removeEntry kv es with
  | none => exact Hoare.pure' fun _ h => by subst h; exact ⟨Γ, rfl, AtP.refl hs1⟩
  | some pr =>
      obtain ⟨w, rest⟩ := pr
      dsimp only
      have hp := removeEntry_handles' hre hkey
      have hndw : w.handles.Nodup := (List.nodup_append.mp (hp.nodup_iff.mp hnd)).1
      have hilw : ∀ i ∈ w.handles, i ∈ s1.live := fun i hi =>
        hil i (hp.mem_iff.mpr (List.mem_append_left _ hi))
      obtain ⟨⟨kv0, hkv0, hw0⟩, _⟩ := removeEntry_spec hre
      have hU : ∀ u ∈ w.relUnits cx.prog, UnitOK cx.prog u := fun u hu =>
        hU0 u (by rw [Val.relUnits]; exact relUnitsPairs_mem hkv0 u (hw0 ▸ hu))
      refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s3 h3 => ?_
      subst h3
      refine Hoare.bind' (Hoare.conseq (releaseAll_liveG (s0 := { s1 with env := updateEnv m (fun b => { b with val := some (.map rest) }) s1.env }) ihR hU (by rw [relUnits_handles]; exact hndw)
        (by rw [relUnits_handles]; exact hilw) hs1.ownInv) (fun _ h => h) (fun _ _ h => h)
        (fun e _ h => by rcases h with rfl | rfl <;> trivial)) fun q =>
        Hoare.intro fun s4 ⟨he4, hp4, ho4⟩ => ?_
      rw [relUnits_handles] at hp4
      have hs4 : TInvN cx.prog Γ s4 L :=
        hs1.mapRelease (s' := { s1 with env := updateEnv m (fun b => { b with val := some (.map rest) }) s1.env })
          hl hr hty hkt hlent hb hv hre rfl rfl hs1.ownInv he4 hp4 (ho4 hs1.ownInv)
      cases q with
      | none => exact Hoare.pure' fun _ h => by subst h; exact ⟨Γ, rfl, AtP.refl hs4⟩
      | some p => exact Hoare.throw' fun _ h => by subst h; exact ⟨Γ, (AtP.refl hs4).toP⟩

end Core
