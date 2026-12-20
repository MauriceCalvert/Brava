/-
Featherweight Brava — the map merge (stage 4 of D-B2/#713 in `HANDLE_CONTAINERS_PLAN.md`;
R-15-WITH-3, R-15-WITH-10, R-17-MAP-2).

`Stmt.mapPut m k x` moves the value of the owner `x` into the map owner `m`. This is the converse of
the map split (`TInvB.mapSplit`, T1Map): the handles of the moved value, counted outside the frame
once `x` is moved out (`TInvB.moveOut`), join the live owner `m`, whose new value holds exactly them
and the handles it held before (`TInvB.mapMerge`). `insertEntry_handles` gives that count for an
insertion over an absent key.
-/
import Featherweight.T1Map
import Featherweight.T1Cases2

namespace Core

open Core.Proof

/-- **The handles of an insertion over a key with no equal entry**: the new entry's and the old
entries', up to order. -/
theorem insertEntry_handles {k v : Val} : ∀ {es fs : List (Val × Val)}, insertEntry k v es = some fs →
    (∀ kv ∈ es, cmpVal k kv.1 ≠ some .eq) →
    (Val.handlesPairs fs).Perm (k.handles ++ v.handles ++ Val.handlesPairs es)
  | [], fs, h, _ => by
      simp only [insertEntry, Option.some.injEq] at h; subst h; simp [Val.handlesPairs]
  | (k', v') :: es, fs, h, hne => by
      simp only [insertEntry] at h
      split at h
      · cases h; simp only [Val.handlesPairs]; exact List.Perm.refl _
      · rename_i heq; exact absurd heq (hne _ (List.mem_cons_self ..))
      · simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨gs, hg, rfl⟩ := h
        have ih := insertEntry_handles hg fun kv hkv => hne kv (List.mem_cons_of_mem _ hkv)
        simp only [Val.handlesPairs]
        refine (ih.append_left (k'.handles ++ v'.handles)).trans ?_
        rw [← List.append_assoc (k'.handles ++ v'.handles), ← List.append_assoc (k.handles ++ v.handles)]
        exact List.perm_append_comm.append_right _
      · cases h

/-- **The map merge keeps the relaxed invariant**: the live owner `m` takes the value `v1`, whose
handles are those of a value `w` counted outside the frame and those `m` held before; afterwards they
are owned by `m`. No other binding outside the owners holds `w`'s handles (`hout`, `hbor`). -/
theorem TInvB.mapMerge {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {m : String} {vi : VarInfo}
    {b : Binding} {w v0 v1 : Val}
    (hT : TInvB p Γ s (w.handles ++ L)) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner)
    (hb : s.env.lookup m = some b) (hv : b.val = some v0) (hp : v1.handles.Perm (w.handles ++ v0.handles))
    (hwt : WT p vi.ty v1) (hvt : ValTy s'.env vi.ty v1) (hcf : Conformed vi.ty v1)
    (he : s'.env = updateEnv m (fun b => { b with val := some v1 }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s')
    (hout : ∀ x vi b v, Γ.lookup x = some vi → vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
      (vi.dead = false ∨ vi.role ≠ .readOnly) → s.env.lookup x = some b → b.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hbor : BorrowIn Γ s.env L) : TInvB p Γ s' L := by
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  have hB := hT.bind m vi b hl hb
  have hd : vi.dead = false := by
    cases hdd : vi.dead
    · rfl
    · have := (hB.owner hr).mp hdd; rw [hv] at this; cases this
  have hsx : ∀ {y vs}, Γ.lookup y = some vs → vs.role ≠ .withOwner → y ≠ m := fun hy hro e => by
    subst e; rw [hl] at hy; cases hy; exact hro hr
  refine ⟨hT.nd, hen.trans hT.names, hT.nores, ?bind, hT.wf, ?own, ?outer, ?borrow, hT.deep, ho⟩
  · intro y vi0 c' hy hc'
    by_cases hym : y = m
    · subst hym
      rw [hl] at hy; cases hy
      rw [he, lookup_update_self hb] at hc'; cases hc'
      refine ⟨fun _ v hv' => ?_, fun _ => rfl, fun _ v hv' => ?_, hB.typed, fun _ => rfl,
        fun _ => by simp [hd], fun _ v hv' => ?_⟩
      · simp only [Option.some.injEq] at hv'; subst hv'; exact hwt
      · simp only [Option.some.injEq] at hv'; subst hv'; exact hvt
      · simp only [Option.some.injEq] at hv'; subst hv'; exact hcf
    · rw [he, lookup_update_ne hym] at hc'
      have hB' := hT.bind y vi0 c' hy hc'
      refine ⟨hB'.wt, hB'.live, fun hd' v hv' => ?_, hB'.typed, hB'.kept, hB'.owner, hB'.conf⟩
      refine ValTy.relist (hT.wf y vi0 hy).posok (fun z hz c vs hc hcv => ?_) (hB'.valty hd' v hv')
      have hzm : z ≠ m := by
        intro e; subst e
        exact (hT.wf y vi0 hy).posOwn z vi hz hl hr
      exact ⟨c, vs, by rw [he, lookup_update_ne hzm]; exact hc, hcv, rfl⟩
  · -- `ownedOf Γ s'.env` is `w`'s handles and `ownedOf Γ s.env`: split `m`'s new value back
    have hb' : s'.env.lookup m = some { b with val := some v1 } := by rw [he, lookup_update_self hb]
    have hsp := ownedOf_mapSplit (v' := v0) hb' rfl hp hT.nd hl hr
    have hback : ownedOf Γ (updateEnv m (fun b => { b with val := some v0 }) s'.env) = ownedOf Γ s.env := by
      refine ownedOf_congr fun z _ => ?_
      by_cases hz : z = m
      · subst hz
        rw [lookup_update_self hb', hb]
        obtain ⟨bt, bv⟩ := b; simp only at hv; subst hv; rfl
      · rw [lookup_update_ne hz, he, lookup_update_ne hz]
    rw [hback] at hsp
    rw [hlive]
    refine hT.own.trans ?_
    refine List.Perm.trans ?_ (hsp.symm.append_right L)
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right L
  · intro y vi0 c' v hy hro hno hd' hc' hv' i hi
    rw [he, lookup_update_ne (hsx hy hro)] at hc'
    exact hout y vi0 c' v hy hro hno hd' hc' hv' i hi
  · intro y vi0 src c' v hy hro hd' hc' hv'
    have hym : y ≠ m := by
      intro e; subst e; rw [hl] at hy; cases hy; rw [hr] at hro; cases hro
    rw [he, lookup_update_ne hym] at hc'
    rcases hbor y vi0 src c' v hy hro hd' hc' hv' with hL | ⟨hdp, vs, bs, w', hls, hrs, hbs, hws, hsub⟩
    · exact .inl hL
    · by_cases hsm : src = m
      · -- a borrower of `m` sees `m`'s old value, whose handles stay in `m`'s new one
        subst hsm
        rw [hl] at hls; cases hls
        rw [hb] at hbs; cases hbs
        rw [hv] at hws; cases hws
        refine .inr ⟨hdp, vi, { b with val := some v1 }, v1, hl, hrs, ?_, rfl, fun i hi => ?_⟩
        · rw [he, lookup_update_self hb]
        · exact hp.mem_iff.mpr (List.mem_append_right _ (hsub i hi))
      · exact .inr ⟨hdp, vs, bs, w', hls, hrs, by rw [he, lookup_update_ne hsm]; exact hbs, hws, hsub⟩

theorem TInvN.mapMerge {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {m : String} {vi : VarInfo}
    {b : Binding} {w v0 v1 : Val}
    (hT : TInvN p Γ s (w.handles ++ L)) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner)
    (hb : s.env.lookup m = some b) (hv : b.val = some v0) (hp : v1.handles.Perm (w.handles ++ v0.handles))
    (hwt : WT p vi.ty v1) (hvt : ValTy s'.env vi.ty v1) (hcf : Conformed vi.ty v1)
    (he : s'.env = updateEnv m (fun b => { b with val := some v1 }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s')
    (hout : ∀ x vi b v, Γ.lookup x = some vi → vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
      (vi.dead = false ∨ vi.role ≠ .readOnly) → s.env.lookup x = some b → b.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hbor : BorrowIn Γ s.env L) : TInvN p Γ s' L :=
  ⟨hT.toTInvB.mapMerge hl hr hb hv hp hwt hvt hcf he hlive ho hout hbor⟩

/-- **The handles of an insertion over an absent key** (`removeEntry` found no entry): the new
entry's and the old entries', up to order. `insertEntry` walks the entries as `removeEntry` does,
so it meets no equal key either. -/
theorem insertEntry_absent_handles {k v : Val} : ∀ {es fs : List (Val × Val)}, removeEntry k es = none →
    insertEntry k v es = some fs → (Val.handlesPairs fs).Perm (k.handles ++ v.handles ++ Val.handlesPairs es)
  | [], fs, _, h => by
      simp only [insertEntry, Option.some.injEq] at h; subst h; simp [Val.handlesPairs]
  | (k', v') :: es, fs, hr, h => by
      unfold removeEntry at hr
      unfold insertEntry at h
      split at h
      · cases h; simp only [Val.handlesPairs]; exact List.Perm.refl _
      · rename_i heq; rw [heq] at hr; cases hr
      · rename_i heq
        rw [heq] at hr
        simp only [Option.map_eq_map, Option.map_eq_none_iff] at hr
        simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨gs, hg, rfl⟩ := h
        have ih := insertEntry_absent_handles hr hg
        simp only [Val.handlesPairs]
        refine (ih.append_left (k'.handles ++ v'.handles)).trans ?_
        rw [← List.append_assoc (k'.handles ++ v'.handles), ← List.append_assoc (k.handles ++ v.handles)]
        exact List.perm_append_comm.append_right _
      · cases h

/-- **The handles of a put over a present key** (`replaceEntry`): with keys that hold no handle,
with a key that holds none either, the new value's and the remaining entries' (those `removeEntry`
leaves). -/
theorem replaceEntry_handles {k v w : Val} (hk : k.handles = []) : ∀ {es rest : List (Val × Val)},
    removeEntry k es = some (w, rest) → (∀ kv ∈ es, kv.1.handles = []) →
    (Val.handlesPairs (replaceEntry k v es)).Perm (v.handles ++ Val.handlesPairs rest)
  | [], _, h, _ => by simp [removeEntry] at h
  | (k', v') :: es, rest, h, hkey => by
      have hk' : k'.handles = [] := hkey _ (List.mem_cons_self ..)
      unfold removeEntry at h
      unfold replaceEntry
      split at h
      · rename_i heq
        cases h; simp only [Val.handlesPairs, hk, List.nil_append]; exact List.Perm.refl _
      · cases hr : removeEntry k es with
        | none => rw [hr] at h; cases h
        | some p =>
            obtain ⟨w', r'⟩ := p
            rw [hr] at h; cases h
            have ih := replaceEntry_handles (v := v) hk hr fun kv hkv => hkey kv (List.mem_cons_of_mem _ hkv)
            simp only [Val.handlesPairs, hk', List.nil_append]
            refine (ih.append_left v'.handles).trans ?_
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.perm_append_comm.append_right _
      · cases h

/-- Updating a binding twice is updating it once with the composite. -/
theorem updateEnv_updateEnv (x : String) (f g : Binding → Binding) :
    ∀ env : List (String × Binding), updateEnv x f (updateEnv x g env) = updateEnv x (f ∘ g) env
  | [] => rfl
  | (y, b) :: env => by
      by_cases h : y = x
      · subst h; simp [updateEnv]
      · have hb : (y == x) = false := by simpa using h
        simp only [updateEnv, hb, Bool.false_eq_true, ↓reduceIte, updateEnv_updateEnv x f g env]

/-- The entry function `conform` maps over a map's entries. -/
abbrev confPair (kt vt : Ty) : Val × Val → M (Val × Val) :=
  fun kv => do pure ((← conform kt kv.1), (← conform vt kv.2))

theorem confPair_st (kt vt : Ty) (kv : Val × Val) : StPres (confPair kt vt kv) :=
  StPres.bind' (conform_st _ _) fun _ => StPres.bind' (conform_st _ _) fun _ => StPres.pure' _

/-- The entries of a conformed map are conformed entries. -/
theorem conformed_entries {kt vt : Ty} {es : List (Val × Val)} (hc : Conformed (.map kt vt) (.map es)) :
    ∀ kv ∈ es, ∀ s, (ExceptT.run (confPair kt vt kv)).run s = (.ok kv, s) := by
  have hm : ∀ s, (ExceptT.run (es.mapM (confPair kt vt))).run s = (.ok es, s) := fun s => by
    have h1 := hc s
    simp only [conform] at h1
    exact run_ok_map_inv (g := Val.map) (fun _ e => by cases e; rfl) (StPres.mapM' (confPair_st kt vt) _) h1
  exact mapM_conformed_inv (confPair_st kt vt) hm

/-- A map of conformed entries is conformed. -/
theorem conformed_of_entries {kt vt : Ty} {es : List (Val × Val)}
    (h : ∀ kv ∈ es, ∀ s, (ExceptT.run (confPair kt vt kv)).run s = (.ok kv, s)) :
    Conformed (.map kt vt) (.map es) := by
  intro s
  simp only [conform]
  rw [run_map_eq', mapM_conformed h s]

/-- An entry of a conformed key and value is conformed. -/
theorem conformed_pair {kt vt : Ty} {k v : Val} (hk : Conformed kt k) (hv : Conformed vt v) :
    ∀ s, (ExceptT.run (confPair kt vt (k, v))).run s = (.ok (k, v), s) := fun s => by
  simp only [confPair]
  rw [run_bind_eq', hk s]
  dsimp only
  rw [run_bind_eq', hv s]
  rfl

section put
variable {cx : Ctx} {n : Nat}

/-- **T1 for `mapPut m k x`** (`put(m, k, x)`, R-15-WITH-4, R-15-WITH-10, R-17-MAP-2): the key is
evaluated and bound to the key type (a `RangeOverflow` panic leaves everything in place); `x` is moved
out, then `m` takes the new entry: inserted over an absent key, or replacing a present key's value,
which is then released (R-15-WITH-13). `Check`'s environment marks `x` dead. -/
theorem stmt1_mapPut {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId}
    {m : String} {k : Expr} {x : String} {r : Option Env} (ihE : ExprOK1 cx n)
    (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hc : checkMapPut fc Γ m k x = .ok r) :
    TPost cx.prog fc Γ L [.mapPut m k x] r ((ExceptT.run (execStmt cx (n + 1) (.mapPut m k x))).run s) := by
  obtain ⟨vi, kt, vt, vx, hl, hd, hty, hlent, hr, hrel, hkt, hord, hlx, hdx, hxm, hlentx, hrx, hvt, hk, rfl⟩ :=
    checkMapPut_ok hc
  have hmx : m ≠ x := fun e => hxm e.symm
  rw [hP] at hrel
  rw [execStmt]
  have hE := ihE fc Γ s k kt false hP hs.einv (.inr hk)
  refine run_bind_cases (fun k0 s1 h1 => ?_) (fun err s1 h1 => ?_)
  rotate_left
  · rw [h1] at hE; exact tpost_expr_err hs h1 hE
  rw [h1] at hE
  obtain ⟨hwk0, _, _, hl1⟩ := hE
  have he1 := env_expr h1
  have hs1 : TInvN cx.prog Γ s1 L := hs.step he1 hl1 (step_expr (p := cx.prog) (Γ := Γ) h1 hs.einv hl1).own
  obtain ⟨b, hb⟩ := hs1.inEnv hl
  have hB := hs1.bind m vi b hl hb
  obtain ⟨v0, hv⟩ := Option.isSome_iff_exists.mp (hB.live hd)
  have hwt0 := hB.wt (.inl hd) v0 hv
  have hU0 : ∀ u ∈ v0.relUnits cx.prog, UnitOK cx.prog u :=
    relUnits_ok v0 hrel hwt0 (fun _ => hB.conf hr v0 hv)
  have hil : ∀ i ∈ v0.handles, i ∈ s1.live := hs1.einv.hlive m vi b v0 hl hd hb hv
  have hnd := hs1.owned_nodup hl hr hb hv
  have hcf0 := hB.conf hr v0 hv
  have hbt : b.ty = some vi.ty := hB.typed (VarInfo.typedB_of_role (by rw [hr]; decide))
  have hvtm : ∀ env w, ValTy env vi.ty w := fun _ _ => .free ((hs1.wf m vi hl).owner hr).2
  rw [hty] at hwt0 hcf0 hbt
  obtain ⟨es, rfl, hwk, hwv⟩ := WT.map_inv hwt0
  have hkey : ∀ kv ∈ es, kv.1.handles = [] := fun kv hkv => WT.handles_nil (hwk kv hkv) hkt
  obtain ⟨bx, hbx⟩ := hs1.inEnv hlx
  have hBx := hs1.bind x vx bx hlx hbx
  obtain ⟨v, hvx⟩ := Option.isSome_iff_exists.mp (hBx.live hdx)
  have hwtv := hBx.wt (.inl hdx) v hvx
  have hcfv := hBx.conf hrx v hvx
  rw [hvt] at hwtv hcfv
  -- the names `Check` sees after the put: `x` dead
  have hlm' : (Γ.modify x fun vi => { vi with dead := true }).lookup m = some vi := by
    rw [lookup_modify, if_neg hmx, hl]
  have hlentm' : Env.lentFrom (Γ.modify x fun vi => { vi with dead := true }) m = false := by
    unfold Env.lentFrom Env.modify at *
    rw [List.any_map]
    apply List.any_eq_false.mpr
    intro ⟨y, vy⟩ hm
    have := List.any_eq_false.mp hlent (y, vy) hm
    simp only [Function.comp_apply]
    split <;> simp_all [VarInfo.borrows]
  have hext : Ext (Kof [.mapPut m k x]) Γ (Γ.modify x fun vi => { vi with dead := true }) :=
    ext_release (Ext.refl _ Γ) hs.nd hlx hrx (by simp [Kof, ownersTouched, flattenBlock, Stmt.flatten])
  have hnp : NoOwnerPushed Γ (Γ.modify x fun vi => { vi with dead := true }) := by
    intro y vi' hy hΓ
    have := isSome_iff_mem.mpr ((same_modify Γ x (f := fun vi => { vi with dead := true })
      fun _ => ⟨rfl, rfl⟩).same_names ▸ mem_names_of_lookup hy)
    rw [hΓ] at this; cases this
  -- non-owners and borrowers of the frame are untouched by the moves of `x` and `m`
  have hout : ∀ (env : List (String × Binding)), (∀ y, y ≠ x → y ≠ m → env.lookup y = s1.env.lookup y) →
      ∀ y vi0 c v', (Γ.modify x fun vi => { vi with dead := true }).lookup y = some vi0 →
      vi0.role ≠ .withOwner → (∀ src, vi0.role ≠ .borrower src) → (vi0.dead = false ∨ vi0.role ≠ .readOnly) →
      env.lookup y = some c → c.val = some v' → ∀ i ∈ v'.handles, i ∈ L := by
    intro env henv y vi0 c v' hy hro hno hd' hc hv'
    have hyx : y ≠ x := by
      intro e; subst e
      rw [lookup_modify, if_pos rfl, hlx] at hy
      simp only [Option.map_some, Option.some.injEq] at hy
      subst hy; exact hro hrx
    rw [lookup_modify, if_neg hyx] at hy
    have hym : y ≠ m := by intro e; subst e; rw [hl] at hy; cases hy; exact hro hr
    rw [henv y hyx hym] at hc
    exact hs1.outer y vi0 c v' hy hro hno hd' hc hv'
  have hbor : ∀ (env : List (String × Binding)), (∀ y, y ≠ x → y ≠ m → env.lookup y = s1.env.lookup y) →
      BorrowIn (Γ.modify x fun vi => { vi with dead := true }) env L := by
    intro env henv
    have hkl := BorrowIn.kill (f := fun b => { b with val := none }) hs1.borrow hs1.nd hlentx
    intro y vi0 src c v' hy hro hd' hc hv'
    have hyx : y ≠ x := by
      intro e; subst e
      rw [lookup_modify, if_pos rfl, hlx] at hy
      simp only [Option.map_some, Option.some.injEq] at hy
      subst hy; rw [hrx] at hro; cases hro
    have hym : y ≠ m := by
      intro e; subst e; rw [hlm'] at hy; cases hy; rw [hr] at hro; cases hro
    have hsm : src ≠ m := by
      intro e; subst e; rw [Env.lentFrom_dead hlentm' hy hro] at hd'; cases hd'
    have hsx : src ≠ x := by
      intro e; subst e
      rw [lookup_modify, if_neg hyx] at hy
      rw [Env.lentFrom_dead hlentx hy hro] at hd'; cases hd'
    have hc' : (updateEnv x (fun b => { b with val := none }) s1.env).lookup y = some c := by
      rw [lookup_update_ne hyx, ← henv y hyx hym]; exact hc
    refine (hkl y vi0 src c v' hy hro hd' hc' hv').mono rfl (fun vs hls hrs => ⟨vs, hls, hrs⟩) (fun _ _ _ => ?_)
      fun _ h => h
    rw [henv src hsx hsm, lookup_update_ne hsx]
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s2 ⟨h2, e2⟩ => ?_
  subst s2; subst b'
  simp only [hv, hbt]
  refine Hoare.bind' (Hoare.conseq (Hoare.and (conform_ok (p := cx.prog) s1 hwk0) (conform_idem (p := cx.prog) s1 hwk0))
    (fun _ h => h) (fun _ _ h => h) (fun e s' h => by
      obtain ⟨⟨rfl, rfl⟩, _⟩ := h; exact ⟨Γ, (AtP.refl hs1).toP⟩)) fun kv =>
    Hoare.intro fun s2 ⟨⟨e2, hcp⟩, _, hcfk⟩ => ?_
  subst s2
  have hwkv := hcp.1
  have hkvh : kv.handles = [] := WT.handles_nil hwkv hkt
  refine Hoare.bind' (lookup_live hbx).anyE fun b' => Hoare.intro fun s3 ⟨h3, e3⟩ => ?_
  subst s3; subst b'
  simp only [hvx]
  have hT2 := hs1.moveOut (s' := { s1 with env := updateEnv x (fun b => { b with val := none }) s1.env })
    hlx hrx hlentx hbx hvx rfl rfl hs1.ownInv
  have hb2 : (updateEnv x (fun b => { b with val := none }) s1.env).lookup m = some b := by
    rw [lookup_update_ne hmx]; exact hb
  have henv2 : ∀ (g : Binding → Binding) y, y ≠ x → y ≠ m →
      (updateEnv m g (updateEnv x (fun b => { b with val := none }) s1.env)).lookup y = s1.env.lookup y :=
    fun g y hyx hym => by rw [lookup_update_ne hym, lookup_update_ne hyx]
  cases hre : removeEntry kv es with
  | none =>
      obtain ⟨es', hins, hes'⟩ := insertEntry_ok hord hwkv hwtv (es := es) fun e he => ⟨hwk e he, hwv e he⟩
      simp only [evalPrim, hins, grown]
      split
      · simp only [pure_bind]
        refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s4 h4 => ?_
        subst h4
        refine Hoare.post setVal_eq.anyE fun _ s5 h5 => ?_
        subst h5
        have hp : (Val.map es').handles.Perm (v.handles ++ (Val.map es).handles) := by
          have := insertEntry_absent_handles hre hins
          rw [hkvh, List.nil_append] at this
          simpa [Val.handles] using this
        have hcfm : Conformed vi.ty (.map es') := by
          rw [hty]
          refine conformed_of_entries fun e he => ?_
          rcases insertEntry_mem hins e he with rfl | h
          · exact conformed_pair hcfk hcfv
          · exact conformed_entries hcf0 e h
        have hwtm : WT cx.prog vi.ty (.map es') := by
          rw [hty]; exact .map (fun e h => (hes' e h).1) (fun e h => (hes' e h).2)
        exact ⟨_, rfl, hT2.mapMerge hlm' hr hb2 hv hp hwtm (hvtm _ _) hcfm rfl rfl hs1.ownInv
          (hout _ fun y hyx _ => by rw [lookup_update_ne hyx]) (hbor _ fun y hyx _ => by rw [lookup_update_ne hyx]),
          hext, hnp⟩
      · exact Hoare.bind' (R := fun _ _ => False) (Hoare.raise' fun _ h => by subst h; exact ⟨Γ, (AtP.refl hs1).toP⟩) fun _ =>
          Hoare.intro fun _ h => h.elim
  | some pr =>
      obtain ⟨w, rest⟩ := pr
      dsimp only
      have hpw := removeEntry_handles' hre hkey
      have hndw : w.handles.Nodup := (List.nodup_append.mp (hpw.nodup_iff.mp hnd)).1
      have hilw : ∀ i ∈ w.handles, i ∈ s1.live := fun i hi =>
        hil i (hpw.mem_iff.mpr (List.mem_append_left _ hi))
      obtain ⟨⟨kv0, hkv0, hw0⟩, _⟩ := removeEntry_spec hre
      have hU : ∀ u ∈ w.relUnits cx.prog, UnitOK cx.prog u := fun u hu =>
        hU0 u (by rw [Val.relUnits]; exact relUnitsPairs_mem hkv0 u (hw0 ▸ hu))
      -- the split at `kv`, then the merge of `x`'s value
      have hTA := hT2.mapSplit (s' := { s1 with env := (updateEnv m (fun b => { b with val := some (.map rest) })
          (updateEnv x (fun b => { b with val := none }) s1.env)) })
        hlm' hr hty hkt hlentm' hb2 hv hre rfl rfl hs1.ownInv
      have hTA' := hTA.permL (L' := v.handles ++ (w.handles ++ L)) (by
        rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append_right L)
      have hp : (Val.map (replaceEntry kv v es)).handles.Perm (v.handles ++ (Val.map rest).handles) := by
        simpa [Val.handles] using replaceEntry_handles (v := v) hkvh hre hkey
      have hcfm : Conformed vi.ty (.map (replaceEntry kv v es)) := by
        rw [hty]
        refine conformed_of_entries fun e he => ?_
        rcases (replaceEntry_spec (k := kv) (v := v) (es := es)).2 e he with h | rfl
        · exact conformed_entries hcf0 e h
        · exact conformed_pair hcfk hcfv
      have hwtm : WT cx.prog vi.ty (.map (replaceEntry kv v es)) := by
        rw [hty]
        refine .map (fun e he => ?_) (fun e he => ?_)
        · rcases (replaceEntry_spec (k := kv) (v := v) (es := es)).2 e he with h | rfl
          · exact hwk e h
          · exact hwkv
        · rcases (replaceEntry_spec (k := kv) (v := v) (es := es)).2 e he with h | rfl
          · exact hwv e h
          · exact hwtv
      have hTB := hTA'.mapMerge (s' := { s1 with env := (updateEnv m (fun b => { b with val := some (.map (replaceEntry kv v es)) })
          (updateEnv x (fun b => { b with val := none }) s1.env)) })
        hlm' hr (lookup_update_self hb2) rfl hp hwtm (hvtm _ _) hcfm
        (by simp only [updateEnv_updateEnv]; rfl) rfl hs1.ownInv
        (fun y vi0 c v' hy hro hno hd' hc hv' i hi => List.mem_append_right _
          (hout _ (henv2 _) y vi0 c v' hy hro hno hd' hc hv' i hi))
        (fun y vi0 src c v' hy hro hd' hc hv' => (hbor _ (henv2 _) y vi0 src c v' hy hro hd' hc hv').mono rfl
          (fun vs hls hrs => ⟨vs, hls, hrs⟩) (fun _ _ _ => rfl) fun _ h => List.mem_append_right _ h)
      refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s4 h4 => ?_
      subst h4
      refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s5 h5 => ?_
      subst h5
      refine Hoare.bind' (Hoare.conseq (releaseAll_liveG ihR hU (by rw [relUnits_handles]; exact hndw)
        (by rw [relUnits_handles]; exact hilw) hTB.ownInv) (fun _ h => h) (fun _ _ h => h)
        (fun e _ h => by rcases h with rfl | rfl <;> trivial)) fun q =>
        Hoare.intro fun s6 ⟨he6, hp6, ho6⟩ => ?_
      rw [relUnits_handles] at hp6
      have hs6 := hTB.dropOuters he6 hp6 (ho6 hTB.ownInv) (hout _ (henv2 _)) (hbor _ (henv2 _))
      have hA : AtP cx.prog [.mapPut m k x] Γ L (Γ.modify x fun vi => { vi with dead := true }) s6 :=
        ⟨hs6, hext, hnp⟩
      cases q with
      | none => exact Hoare.pure' fun _ h => by subst h; exact ⟨_, rfl, hA⟩
      | some p => exact Hoare.throw' fun _ h => by subst h; exact ⟨_, hA.toP⟩

end put

end Core
