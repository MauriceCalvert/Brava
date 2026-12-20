/-
Featherweight Brava — T1 for the map merge (stage 5 of D-B2/#713 in `HANDLE_CONTAINERS_PLAN.md`;
R-17-MAP-4, R-15-WITH-3, R-15-WITH-8, R-15-WITH-13).

`Stmt.mapMerge a b f` merges the entries of the map owner `b` into the map owner `a`, one entry at a
time (`mergeAll` / `mergeOne`). The invariant of the loop is the frame invariant at the frame's
outer handles `L`, with `b` still holding the unmerged entries:

* a key only in `b`: the entry leaves `b` (`TInvB.mapShrink`, its value's handles counted outside the
  frame) and joins `a` (`TInvB.mapMerge`);
* a key in both: the resolver's result is freshly owned (`CPost1N`: the owner table grows by exactly
  its handles, which `TInvB.grow` counts outside the frame); the entry leaves `b`, `a`'s old value
  leaves `a` (`TInvB.mapSplit`) and the result joins `a`; the two replaced values are then released
  (`releaseAll_liveG`, `TInvN.dropOuters`).

The resolver is a function of the program called on the key and the two values, borrowed; the
call's postcondition gives a result whose handles are new (never one of the borrowed inputs'), so
no handle is owned twice.
-/
import Featherweight.T1MapPut

namespace Core

open Core.Proof

section merge

/-- **Fresh handles join the frame's outer handles**: the owner table grew by `H` and nothing else
changed. -/
theorem TInvB.grow {p : Program} {Γ : Env} {s s' : St} {L H : List HandleId} (h : TInvB p Γ s L)
    (he : s'.env = s.env) (hl : s'.live.Perm (H ++ s.live)) (ho : OwnInv s') : TInvB p Γ s' (H ++ L) where
  nd := h.nd
  names := he ▸ h.names
  nores := h.nores
  bind x vi b hx hb := by rw [he] at hb ⊢; exact h.bind x vi b hx hb
  wf := h.wf
  own := by
    rw [he]
    refine hl.trans (((h.own).append_left H).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right L
  outer x vi b v hx hr hno hc hb hv i hi := List.mem_append_right _ (h.outer x vi b v hx hr hno hc (he ▸ hb) hv i hi)
  borrow x vi src b v hx hr hd hb hv := by
    rw [he]
    exact (h.borrow x vi src b v hx hr hd (he ▸ hb) hv).mono rfl (fun vs hls hrs => ⟨vs, hls, hrs⟩)
      (fun _ _ _ => rfl) fun _ h => List.mem_append_right _ h
  deep := h.deep
  ownInv := ho

theorem TInvN.grow {p : Program} {Γ : Env} {s s' : St} {L H : List HandleId} (h : TInvN p Γ s L)
    (he : s'.env = s.env) (hl : s'.live.Perm (H ++ s.live)) (ho : OwnInv s') : TInvN p Γ s' (H ++ L) :=
  ⟨h.toTInvB.grow he hl ho⟩

/-- **A map owner keeps a sub-map**: the owner `m` keeps the entries `rest` (each one of its entries)
and the handles of the value `w` that left are counted outside the frame (`TInvB.mapSplit` with the
removal given by its two facts). -/
theorem TInvB.mapShrink {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {m : String} {vi : VarInfo}
    {b : Binding} {kt vt : Ty} {w : Val} {es rest : List (Val × Val)}
    (hT : TInvB p Γ s L) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner) (hty : vi.ty = .map kt vt)
    (hlent : Env.lentFrom Γ m = false)
    (hb : s.env.lookup m = some b) (hv : b.val = some (.map es)) (hsub : ∀ kv ∈ rest, kv ∈ es)
    (hph : (Val.map es).handles.Perm (w.handles ++ (Val.map rest).handles))
    (he : s'.env = updateEnv m (fun b => { b with val := some (.map rest) }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') : TInvB p Γ s' (w.handles ++ L) := by
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  have hB := hT.bind m vi b hl hb
  have hd : vi.dead = false := by
    cases hdd : vi.dead
    · rfl
    · have := (hB.owner hr).mp hdd; rw [hv] at this; cases this
  have hwt : WT p (.map kt vt) (.map es) := hty ▸ hB.wt (.inl hd) _ hv
  obtain ⟨es0, e0, hwk, hwv⟩ := WT.map_inv hwt
  cases e0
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
    have hp := ownedOf_mapSplit hb hv hph hT.nd hl hr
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

theorem TInvN.mapShrink {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {m : String} {vi : VarInfo}
    {b : Binding} {kt vt : Ty} {w : Val} {es rest : List (Val × Val)}
    (hT : TInvN p Γ s L) (hl : Γ.lookup m = some vi) (hr : vi.role = .withOwner) (hty : vi.ty = .map kt vt)
    (hlent : Env.lentFrom Γ m = false)
    (hb : s.env.lookup m = some b) (hv : b.val = some (.map es)) (hsub : ∀ kv ∈ rest, kv ∈ es)
    (hph : (Val.map es).handles.Perm (w.handles ++ (Val.map rest).handles))
    (he : s'.env = updateEnv m (fun b => { b with val := some (.map rest) }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') : TInvN p Γ s' (w.handles ++ L) :=
  ⟨hT.toTInvB.mapShrink hl hr hty hlent hb hv hsub hph he hlive ho⟩

/-- The non-owners' handles lie in `L` in an environment that differs only at two owners. -/
theorem TInvN.outer2 {p : Program} {Γ : Env} {s : St} {L : List HandleId} {a b : String} (hT : TInvN p Γ s L)
    {env : List (String × Binding)} (hna : ∀ vi, Γ.lookup a = some vi → vi.role = .withOwner)
    (hnb : ∀ vi, Γ.lookup b = some vi → vi.role = .withOwner)
    (henv : ∀ y, y ≠ a → y ≠ b → env.lookup y = s.env.lookup y) :
    ∀ x vi c v, Γ.lookup x = some vi → vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
      (vi.dead = false ∨ vi.role ≠ .readOnly) → env.lookup x = some c → c.val = some v → ∀ i ∈ v.handles, i ∈ L := by
  intro x vi c v hx hro hno hd hc hv
  have hxa : x ≠ a := fun e => by subst e; exact hro (hna vi hx)
  have hxb : x ≠ b := fun e => by subst e; exact hro (hnb vi hx)
  rw [henv x hxa hxb] at hc
  exact hT.outer x vi c v hx hro hno hd hc hv

/-- The borrowers keep their sources in an environment that differs only at two owners neither of
which lends to an iteration in scope. -/
theorem TInvN.borrow2 {p : Program} {Γ : Env} {s : St} {L : List HandleId} {a b : String} (hT : TInvN p Γ s L)
    {env : List (String × Binding)} (hna : ∀ vi, Γ.lookup a = some vi → vi.role = .withOwner)
    (hnb : ∀ vi, Γ.lookup b = some vi → vi.role = .withOwner)
    (hla : Env.lentFrom Γ a = false) (hlb : Env.lentFrom Γ b = false)
    (henv : ∀ y, y ≠ a → y ≠ b → env.lookup y = s.env.lookup y) : BorrowIn Γ env L := by
  intro y vi src c v hy hro hd hc hv
  have hya : y ≠ a := fun e => by subst e; have := hna vi hy; rw [hro] at this; cases this
  have hyb : y ≠ b := fun e => by subst e; have := hnb vi hy; rw [hro] at this; cases this
  have hsa : src ≠ a := fun e => by subst e; rw [Env.lentFrom_dead hla hy hro] at hd; cases hd
  have hsb : src ≠ b := fun e => by subst e; rw [Env.lentFrom_dead hlb hy hro] at hd; cases hd
  rw [henv y hya hyb] at hc
  exact (hT.borrow y vi src c v hy hro hd hc hv).mono rfl (fun vs hls hrs => ⟨vs, hls, hrs⟩)
    (fun _ _ _ => henv src hsa hsb) fun _ h => h

/-- What the merge needs of its two map owners (`checkMapMerge`): live `with` owners of the same map
type, distinct, lending nothing to an iteration in scope, with ordered handle-free keys and values
whose records release themselves. -/
structure MergeCx (p : Program) (Γ : Env) (a b : String) (kt vt : Ty) : Prop where
  la : ∃ vi, Γ.lookup a = some vi ∧ vi.dead = false ∧ vi.role = .withOwner ∧ vi.ty = .map kt vt
  lb : ∃ vi, Γ.lookup b = some vi ∧ vi.dead = false ∧ vi.role = .withOwner ∧ vi.ty = .map kt vt
  lenta : Env.lentFrom Γ a = false
  lentb : Env.lentFrom Γ b = false
  ne : a ≠ b
  rel : relTyOk p (.map kt vt) = true
  hkt : kt.hasHandle = false
  ord : kt.ordered = true

theorem MergeCx.ra {p : Program} {Γ : Env} {a b : String} {kt vt : Ty} (h : MergeCx p Γ a b kt vt) :
    ∀ vi, Γ.lookup a = some vi → vi.role = .withOwner := fun vi hl => by
  obtain ⟨vi', hl', _, hr, _⟩ := h.la; rw [hl] at hl'; cases hl'; exact hr

theorem MergeCx.rb {p : Program} {Γ : Env} {a b : String} {kt vt : Ty} (h : MergeCx p Γ a b kt vt) :
    ∀ vi, Γ.lookup b = some vi → vi.role = .withOwner := fun vi hl => by
  obtain ⟨vi', hl', _, hr, _⟩ := h.lb; rw [hl] at hl'; cases hl'; exact hr

/-- The resolver of a merge (`f(key, value_in_a, value_in_b)`, the values borrowed): it keeps the
frame, and on a normal end returns a conformed value of the value type whose handles are new (the
owner table grows by exactly them); a panic leaves the owner table as it was. -/
def ResolveOK (p : Program) (kt vt : Ty) (resolve : Val → Val → Val → M Val) : Prop :=
  ∀ k va vb s0, WT p kt k → WT p vt va → WT p vt vb → (∀ i ∈ va.handles, i ∈ s0.live) →
    (∀ i ∈ vb.handles, i ∈ s0.live) → OwnInv s0 →
    Hoare (· = s0) (resolve k va vb)
      (fun r s => s.env = s0.env ∧ s.live.Perm (r.handles ++ s0.live) ∧ OwnInv s ∧ WT p vt r ∧ Conformed vt r)
      (fun e s => s.env = s0.env ∧ OwnInv s ∧ (e = .fatal ∨ e = .fuel ∨ ∃ q, e = .panic q ∧ s.live.Perm s0.live))

/-- How a merge ends abruptly: a fault, or a panic with the frame invariant. -/
def MErr (p : Program) (Γ : Env) (L : List HandleId) (e : Signal) (s : St) : Prop :=
  e = .fatal ∨ e = .fuel ∨ ∃ q, e = .panic q ∧ TInvN p Γ s L

theorem handlesPairs_cons_nil {k vb : Val} {es : List (Val × Val)} (hk : k.handles = []) :
    (Val.map ((k, vb) :: es)).handles.Perm (vb.handles ++ (Val.map es).handles) := by
  simp [Val.handles, Val.handlesPairs, hk]

/-- The key and the value of a conformed entry are conformed. -/
theorem conformed_pair_inv {kt vt : Ty} {k v : Val}
    (h : ∀ s, (ExceptT.run (confPair kt vt (k, v))).run s = (.ok (k, v), s)) : Conformed kt k ∧ Conformed vt v := by
  have key : ∀ s, ∃ s1, (ExceptT.run (conform kt k)).run s = (.ok k, s1) ∧
      (ExceptT.run (conform vt v)).run s1 = (.ok v, s1) := by
    intro s
    have h1 := h s
    simp only [confPair] at h1
    rw [run_bind_eq'] at h1
    have hs1 := conform_st kt k s
    rcases e1 : (ExceptT.run (conform kt k)).run s with ⟨r1, s1⟩
    rw [e1] at h1 hs1
    simp only at hs1
    subst hs1
    cases r1 with
    | error e => cases h1
    | ok k' =>
        simp only at h1
        rw [run_bind_eq'] at h1
        have hs2 := conform_st vt v s1
        rcases e2 : (ExceptT.run (conform vt v)).run s1 with ⟨r2, s2⟩
        rw [e2] at h1 hs2
        simp only at hs2
        subst hs2
        cases r2 with
        | error e => cases h1
        | ok v' =>
            have h1' : ((Except.ok (k', v') : Except Signal (Val × Val)), s2) = (.ok (k, v), s2) := h1
            simp only [Prod.mk.injEq, Except.ok.injEq] at h1'
            obtain ⟨⟨rfl, rfl⟩, -⟩ := h1'
            exact ⟨s2, rfl, e2⟩
  refine ⟨fun s => ?_, fun s => ?_⟩
  · obtain ⟨s1, h1, _⟩ := key s
    have := conform_st kt k s
    rw [h1] at this ⊢; simp only at this; rw [this]
  · obtain ⟨s1, h1, h2⟩ := key s
    have := conform_st kt k s
    rw [h1] at this; simp only at this; subst this; exact h2

/-- **One merge step keeps the frame invariant** (`mergeOne`, on `b`'s first entry `(k, vb)`). -/
theorem mergeOne_t1 {p : Program} {Γ : Env} {L : List HandleId} {a b : String} {kt vt : Ty}
    {resolve : Val → Val → Val → M Val} {step : RelUnit → M (Option Panic)}
    (hM : MergeCx p Γ a b kt vt) (hR : ResolveOK p kt vt resolve) (ihR : StepLive (UnitOK p) RelUnit.handles step)
    {s0 : St} {bb : Binding} {k vb : Val} {es : List (Val × Val)} (hs : TInvN p Γ s0 L)
    (hbb : s0.env.lookup b = some bb) (hbv : bb.val = some (.map ((k, vb) :: es))) :
    Hoare (· = s0) (mergeOne a b resolve step (Val.relUnits p) k vb es)
      (fun _ s => TInvN p Γ s L ∧ ∃ bb', s.env.lookup b = some bb' ∧ bb'.val = some (.map es)) (MErr p Γ L) := by
  obtain ⟨via, hla, hda, hra, hta⟩ := hM.la
  obtain ⟨vib, hlb, hdb, hrb, htb⟩ := hM.lb
  have hab := hM.ne
  have hba : b ≠ a := fun e => hab e.symm
  obtain ⟨ba, hba0⟩ := hs.inEnv hla
  have hBa := hs.bind a via ba hla hba0
  obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (hBa.live hda)
  have hwt0 := hBa.wt (.inl hda) v0 hv0
  have hcf0 := hBa.conf hra v0 hv0
  have hU0 : ∀ u ∈ v0.relUnits p, UnitOK p u :=
    relUnits_ok v0 (hta ▸ hM.rel) hwt0 (fun _ => hcf0)
  have hil0 : ∀ i ∈ v0.handles, i ∈ s0.live := hs.einv.hlive a via ba v0 hla hda hba0 hv0
  rw [hta] at hwt0 hcf0
  obtain ⟨esa, rfl, hwka, hwva⟩ := WT.map_inv hwt0
  have hkeya : ∀ kv ∈ esa, kv.1.handles = [] := fun kv hkv => WT.handles_nil (hwka kv hkv) hM.hkt
  -- `b`'s value
  have hBb := hs.bind b vib bb hlb hbb
  have hwtb := hBb.wt (.inl hdb) _ hbv
  have hcfb := hBb.conf hrb _ hbv
  have hUb : ∀ u ∈ (Val.map ((k, vb) :: es)).relUnits p, UnitOK p u :=
    relUnits_ok _ (htb ▸ hM.rel) hwtb (fun _ => hcfb)
  have hilb : ∀ i ∈ (Val.map ((k, vb) :: es)).handles, i ∈ s0.live := hs.einv.hlive b vib bb _ hlb hdb hbb hbv
  rw [htb] at hwtb hcfb
  obtain ⟨_, he0, hwkb, hwvb⟩ := WT.map_inv hwtb
  cases he0
  have hwk : WT p kt k := hwkb (k, vb) (.head _)
  have hwvb' : WT p vt vb := hwvb (k, vb) (.head _)
  have hkh : k.handles = [] := WT.handles_nil hwk hM.hkt
  have hUvb : ∀ u ∈ vb.relUnits p, UnitOK p u := fun u hu =>
    hUb u (by rw [Val.relUnits]; exact relUnitsPairs_mem (kv := (k, vb)) (.head _) u hu)
  have hilvb : ∀ i ∈ vb.handles, i ∈ s0.live := fun i hi =>
    hilb i (by simp [Val.handles, Val.handlesPairs, hkh, hi])
  obtain ⟨hcfk, hcfvb⟩ := conformed_pair_inv (conformed_entries hcfb (k, vb) (.head _))
  have hesub : ∀ kv ∈ es, kv ∈ (k, vb) :: es := fun kv h => List.mem_cons_of_mem _ h
  have hvtm : ∀ env w, ValTy env via.ty w := fun _ _ => .free ((hs.wf a via hla).owner hra).2
  have hout := fun (env : List (String × Binding)) (henv : ∀ y, y ≠ a → y ≠ b → env.lookup y = s0.env.lookup y) =>
    TInvN.outer2 hs (env := env) hM.ra hM.rb henv
  have hbor := fun (env : List (String × Binding)) (henv : ∀ y, y ≠ a → y ≠ b → env.lookup y = s0.env.lookup y) =>
    TInvN.borrow2 hs (env := env) hM.ra hM.rb hM.lenta hM.lentb henv
  unfold mergeOne
  refine Hoare.bind' (lookup_live hba0).anyE fun b' => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst s1; subst b'
  simp only [hv0]
  cases hre : removeEntry k esa with
  | none =>
      obtain ⟨es', hins, hes'⟩ := insertEntry_ok hM.ord hwk hwvb' (es := esa) fun e he => ⟨hwka e he, hwva e he⟩
      simp only [evalPrim, hins, grown]
      split
      · simp only [pure_bind]
        refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s2 h2 => ?_
        subst h2
        refine Hoare.post setVal_eq.anyE fun _ s3 h3 => ?_
        subst h3
        have hT2 := hs.mapShrink (s' := { s0 with env := updateEnv b (fun c => { c with val := some (.map es) }) s0.env })
          hlb hrb htb hM.lentb hbb hbv hesub (handlesPairs_cons_nil hkh) rfl rfl hs.ownInv
        have hba2 : (updateEnv b (fun c => { c with val := some (.map es) }) s0.env).lookup a = some ba := by
          rw [lookup_update_ne hab]; exact hba0
        have hp : (Val.map es').handles.Perm (vb.handles ++ (Val.map esa).handles) := by
          have := insertEntry_absent_handles hre hins
          rw [hkh, List.nil_append] at this
          simpa [Val.handles] using this
        have hcfm : Conformed via.ty (.map es') := by
          rw [hta]
          refine conformed_of_entries fun e he => ?_
          rcases insertEntry_mem hins e he with rfl | h
          · exact conformed_pair hcfk hcfvb
          · exact conformed_entries hcf0 e h
        have hwtm : WT p via.ty (.map es') := by
          rw [hta]; exact .map (fun e h => (hes' e h).1) (fun e h => (hes' e h).2)
        have henv3 : ∀ y, y ≠ a → y ≠ b →
            (updateEnv a (fun c => { c with val := some (.map es') })
              (updateEnv b (fun c => { c with val := some (.map es) }) s0.env)).lookup y = s0.env.lookup y :=
          fun y hya hyb => by rw [lookup_update_ne hya, lookup_update_ne hyb]
        refine ⟨hT2.mapMerge hla hra hba2 hv0 hp hwtm (hvtm _ _) hcfm rfl rfl hs.ownInv
          (hout _ fun y hya hyb => by rw [lookup_update_ne hyb])
          (hbor _ fun y hya hyb => by rw [lookup_update_ne hyb]), ?_⟩
        refine ⟨{ bb with val := some (.map es) }, ?_, rfl⟩
        rw [lookup_update_ne hba, lookup_update_self hbb]
      · exact Hoare.bind' (R := fun _ _ => False)
          (Hoare.raise' fun _ h => by subst h; exact .inr (.inr ⟨_, rfl, hs⟩)) fun _ =>
          Hoare.intro fun _ h => h.elim
  | some pr =>
      obtain ⟨va, rest⟩ := pr
      dsimp only
      have hpw := removeEntry_handles' hre hkeya
      have hilva : ∀ i ∈ va.handles, i ∈ s0.live := fun i hi =>
        hil0 i (hpw.mem_iff.mpr (List.mem_append_left _ hi))
      obtain ⟨⟨kv0, hkv0, hw0⟩, _⟩ := removeEntry_spec hre
      have hwva' : WT p vt va := hw0 ▸ hwva kv0 hkv0
      have hUva : ∀ u ∈ va.relUnits p, UnitOK p u := fun u hu =>
        hU0 u (by rw [Val.relUnits]; exact relUnitsPairs_mem hkv0 u (hw0 ▸ hu))
      refine Hoare.bind' (Hoare.conseq (hR k va vb s0 hwk hwva' hwvb' hilva hilvb hs.ownInv) (fun _ h => h)
        (fun _ _ h => h) fun e s h => by
          obtain ⟨he, ho, h⟩ := h
          rcases h with h | h | ⟨q, hq, hl⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨q, hq, hs.step he hl ho⟩)) fun r =>
        Hoare.intro fun s1 ⟨he1, hl1, ho1, hwr, hcfr⟩ => ?_
      have hT1 := hs.grow (H := r.handles) he1 hl1 ho1
      have hbb1 : s1.env.lookup b = some bb := by rw [he1]; exact hbb
      have hba1 : s1.env.lookup a = some ba := by rw [he1]; exact hba0
      refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s2 h2 => ?_
      subst h2
      refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s3 h3 => ?_
      subst h3
      have hT2 := hT1.mapShrink (s' := { s1 with env := updateEnv b (fun c => { c with val := some (.map es) }) s1.env })
        hlb hrb htb hM.lentb hbb1 hbv hesub (handlesPairs_cons_nil hkh) rfl rfl ho1
      have hba2 : (updateEnv b (fun c => { c with val := some (.map es) }) s1.env).lookup a = some ba := by
        rw [lookup_update_ne hab]; exact hba1
      -- `a`'s old value leaves `a`, then the result joins it
      have hTA := hT2.mapSplit (s' := { s1 with env := (updateEnv a (fun c => { c with val := some (.map rest) })
          (updateEnv b (fun c => { c with val := some (.map es) }) s1.env)) })
        hla hra hta hM.hkt hM.lenta hba2 hv0 hre rfl rfl ho1
      have hTA' := hTA.permL (L' := r.handles ++ (va.handles ++ (vb.handles ++ L)))
        (List.perm_iff_count.mpr fun x => by simp only [List.count_append]; omega)
      have hp : (Val.map (replaceEntry k r esa)).handles.Perm (r.handles ++ (Val.map rest).handles) := by
        simpa [Val.handles] using replaceEntry_handles (v := r) hkh hre hkeya
      have hcfm : Conformed via.ty (.map (replaceEntry k r esa)) := by
        rw [hta]
        refine conformed_of_entries fun e he => ?_
        rcases (replaceEntry_spec (k := k) (v := r) (es := esa)).2 e he with h | rfl
        · exact conformed_entries hcf0 e h
        · exact conformed_pair hcfk hcfr
      have hwtm : WT p via.ty (.map (replaceEntry k r esa)) := by
        rw [hta]
        refine .map (fun e he => ?_) (fun e he => ?_)
        · rcases (replaceEntry_spec (k := k) (v := r) (es := esa)).2 e he with h | rfl
          · exact hwka e h
          · exact hwk
        · rcases (replaceEntry_spec (k := k) (v := r) (es := esa)).2 e he with h | rfl
          · exact hwva e h
          · exact hwr
      have henvS : ∀ y, y ≠ a → y ≠ b →
          (updateEnv a (fun c => { c with val := some (.map rest) })
            (updateEnv b (fun c => { c with val := some (.map es) }) s1.env)).lookup y = s0.env.lookup y :=
        fun y hya hyb => by rw [lookup_update_ne hya, lookup_update_ne hyb, he1]
      have henv3 : ∀ y, y ≠ a → y ≠ b →
          (updateEnv a (fun c => { c with val := some (.map (replaceEntry k r esa)) })
            (updateEnv b (fun c => { c with val := some (.map es) }) s1.env)).lookup y = s0.env.lookup y :=
        fun y hya hyb => by rw [lookup_update_ne hya, lookup_update_ne hyb, he1]
      have hTB := hTA'.mapMerge (s' := { s1 with env := (updateEnv a (fun c => { c with val := some (.map (replaceEntry k r esa)) })
          (updateEnv b (fun c => { c with val := some (.map es) }) s1.env)) })
        hla hra (lookup_update_self hba2) rfl hp hwtm (hvtm _ _) hcfm
        (by simp only [updateEnv_updateEnv]; rfl) rfl ho1
        (fun y vi0 c v' hy hro hno hd' hc hv' i hi => List.mem_append_right _ (List.mem_append_right _
          (hout _ henvS y vi0 c v' hy hro hno hd' hc hv' i hi)))
        (fun y vi0 src c v' hy hro hd' hc hv' => (hbor _ henvS y vi0 src c v' hy hro hd' hc hv').mono rfl
          (fun vs hls hrs => ⟨vs, hls, hrs⟩) (fun _ _ _ => rfl)
          fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
      rw [← List.append_assoc] at hTB
      -- the two replaced values are released
      have hndH : (va.handles ++ vb.handles).Nodup := by
        have := hTB.own.nodup_iff.mp hTB.ownInv.nodup
        exact (List.nodup_append.mp (List.nodup_append.mp this).2.1).1
      have hilH : ∀ i ∈ va.handles ++ vb.handles, i ∈ s1.live := fun i hi =>
        hTB.own.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hi))
      have hUH : ∀ u ∈ va.relUnits p ++ vb.relUnits p, UnitOK p u := fun u hu => by
        rcases List.mem_append.mp hu with h | h
        · exact hUva u h
        · exact hUvb u h
      have hfl : (va.relUnits p ++ vb.relUnits p).flatMap RelUnit.handles = va.handles ++ vb.handles := by
        rw [List.flatMap_append, relUnits_handles, relUnits_handles]
      refine Hoare.bind' (Hoare.conseq (releaseAll_liveG ihR hUH (by rw [hfl]; exact hndH)
        (by rw [hfl]; exact hilH) hTB.ownInv) (fun _ h => h) (fun _ _ h => h)
        (fun e _ h => by rcases h with rfl | rfl; exact .inl rfl; exact .inr (.inl rfl))) fun q =>
        Hoare.intro fun s6 ⟨he6, hp6, ho6⟩ => ?_
      rw [hfl] at hp6
      have hs6 := hTB.dropOuters he6 hp6 (ho6 hTB.ownInv) (hout _ henv3) (hbor _ henv3)
      have hb6 : s6.env.lookup b = some { bb with val := some (.map es) } := by
        rw [he6]; show (updateEnv a _ (updateEnv b _ s1.env)).lookup b = _
        rw [lookup_update_ne hba, lookup_update_self hbb1]
      cases q with
      | none => exact Hoare.pure' fun _ h => by subst h; exact ⟨hs6, _, hb6, rfl⟩
      | some q => exact Hoare.throw' fun _ h => by subst h; exact .inr (.inr ⟨q, rfl, hs6⟩)

/-- **The merge loop keeps the frame invariant** and empties `b`. -/
theorem mergeAll_t1 {p : Program} {Γ : Env} {L : List HandleId} {a b : String} {kt vt : Ty}
    {resolve : Val → Val → Val → M Val} {step : RelUnit → M (Option Panic)}
    (hM : MergeCx p Γ a b kt vt) (hR : ResolveOK p kt vt resolve) (ihR : StepLive (UnitOK p) RelUnit.handles step) :
    ∀ (es : List (Val × Val)) {s0 : St} {bb : Binding}, TInvN p Γ s0 L →
      s0.env.lookup b = some bb → bb.val = some (.map es) →
      Hoare (· = s0) (mergeAll a b resolve step (Val.relUnits p) es)
        (fun _ s => TInvN p Γ s L ∧ ∃ bb', s.env.lookup b = some bb' ∧ bb'.val = some (.map [])) (MErr p Γ L)
  | [], s0, bb, hs, hbb, hbv => by
      rw [mergeAll]; exact Hoare.pure' fun _ h => by subst h; exact ⟨hs, bb, hbb, hbv⟩
  | (k, vb) :: es, s0, bb, hs, hbb, hbv => by
      rw [mergeAll]
      exact Hoare.bind' (mergeOne_t1 hM hR ihR hs hbb hbv) fun _ =>
        Hoare.intro fun s1 ⟨hs1, bb', hbb', hbv'⟩ => mergeAll_t1 hM hR ihR es hs1 hbb' hbv'

end merge

section stmt
variable {cx : Ctx} {n : Nat}

/-- **The resolver call keeps the frame** (`ResolveOK`): `f(key, value_in_a, value_in_b)` is a call of
a checked function (`CallOK1`) with no `mutable` parameter and no position, whose result is a fresh
conformed value of the value type. -/
theorem resolveOK_call (ihC : CallOK1 cx n) {fn : Fn} {f : String} {kt vt : Ty}
    (hf : cx.prog.fns.find? (·.name == f) = some fn) (hro : resolverOk fn kt vt = true) (hkt : kt.hasHandle = false) :
    ResolveOK cx.prog kt vt (fun k va vb => do
      let (r, _) ← callFn cx n fn [k, va, vb]
      match r with
      | some v => pure v
      | none => stuck s!"{f} returns no value") := by
  obtain ⟨hfrel, hpty, hpq, hres⟩ := resolverOk_spec hro
  have hname : fn.name = f := by simpa using List.find?_some hf
  have hfind' : cx.prog.fns.find? (·.name == fn.name) = some fn := by rw [hname]; exact hf
  intro k va vb s0 hwk hwa hwb hla hlb ho
  rcases hps : fn.params with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, _⟩⟩⟩⟩ <;> rw [hps] at hpty <;>
    simp only [List.map_nil, List.map_cons, List.cons.injEq, reduceCtorEq, and_false, false_and,
      List.nil_eq, List.cons_ne_nil] at hpty
  obtain ⟨h1, h2, h3⟩ := hpty
  have hlen : fn.params.length = [k, va, vb].length := by rw [hps]; rfl
  have hwt : All2 (fun (q : Param) v => WT cx.prog q.ty v) fn.params [k, va, vb] := by
    rw [hps]; exact .cons (h1 ▸ hwk) (.cons (h2 ▸ hwa) (.cons (h3.1 ▸ hwb) .nil))
  have hpa : PosArgs fn [k, va, vb] := by
    intro i q l v hq hl _
    rw [(hpq q (List.mem_of_getElem? hq)).2] at hl; cases hl
  have hkh : k.handles = [] := WT.handles_nil hwk hkt
  have hlv : ∀ v ∈ [k, va, vb], ∀ i ∈ v.handles, i ∈ s0.live := by
    intro v hv i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hkh] at hi; cases hi
    · exact hla i hi
    · exact hlb i hi
  have hmh : ∀ q ∈ fn.params, q.isMutable = true → q.ty.hasHandle = false := fun q hq hm => by
    rw [(hpq q hq).1] at hm; cases hm
  have hK := ihC.nH fn [k, va, vb] s0 hfind' hfrel hlen hwt hpa hlv ho hmh
  refine Hoare.bind' (R := fun pr s => CPost1N cx.prog fn [k, va, vb] s0 (.ok pr, s) ∧ s.env = s0.env ∧ OwnInv s)
    (fun s hs => ?_) fun pr => ?_
  · subst hs
    have heC := callFn_env cx n fn [k, va, vb] s
    have hoC := (ownAt cx n).call fn [k, va, vb] s ho
    revert hK heC hoC
    generalize (ExceptT.run (callFn cx n fn [k, va, vb])).run s = q
    obtain ⟨r, s'⟩ := q
    intro hK heC hoC
    cases r with
    | ok pr => exact ⟨hK, heC, hoC⟩
    | error e =>
        obtain ⟨hE, hP⟩ := hK
        refine ⟨heC, hoC, ?_⟩
        cases e with
        | panic q => exact .inr (.inr ⟨q, rfl, hP q rfl⟩)
        | fatal => exact .inl rfl
        | fuel => exact .inr (.inl rfl)
        | _ => exact hE.elim
  · obtain ⟨res, finals⟩ := pr
    refine Hoare.intro fun s1 ⟨hK1, he1, ho1⟩ => ?_
    obtain ⟨hr1, _, _, hcf, hl1⟩ := hK1
    rw [hres] at hr1
    cases res with
    | none => exact hr1.elim
    | some v =>
        exact Hoare.pure' fun _ h => by
          subst h; exact ⟨he1, hl1, ho1, hr1, hcf vt v hres rfl⟩

/-- **T1 for `mapMerge a b f`** (`a = merge(a, b, resolve = f)`, R-17-MAP-4, R-15-WITH-3): `b`'s
entries merge into `a` one by one (`mergeAll_t1`); a panic leaves the unmerged values owned by `b`;
after a normal end `b` is empty and dead, as `Check`'s environment says. -/
theorem stmt1_mapMerge {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {a b f : String} {r : Option Env}
    (ihC : CallOK1 cx n) (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (hP : fc.prog = cx.prog) (hs : TInvN cx.prog Γ s L) (hc : checkMapMerge fc Γ a b f = .ok r) :
    TPost cx.prog fc Γ L [.mapMerge a b f] r ((ExceptT.run (execStmt cx (n + 1) (.mapMerge a b f))).run s) := by
  obtain ⟨vi, kt, vt, vb, fn, hla, hda, hty, hlenta, hra, hrel, hkt, hord, hlb, hdb, hba, hlentb, hrb, hvbt,
    hf, hro, rfl⟩ := checkMapMerge_ok hc
  rw [hP] at hrel hf
  have hM : MergeCx cx.prog Γ a b kt vt :=
    ⟨⟨vi, hla, hda, hra, hty⟩, ⟨vb, hlb, hdb, hrb, hvbt.trans hty⟩, hlenta, hlentb, fun e => hba e.symm,
      hty ▸ hrel, hkt, hord⟩
  obtain ⟨ba, hba0⟩ := hs.inEnv hla
  obtain ⟨va0, hva0⟩ := Option.isSome_iff_exists.mp ((hs.bind a vi ba hla hba0).live hda)
  have hwta := (hs.bind a vi ba hla hba0).wt (.inl hda) va0 hva0
  rw [hty] at hwta
  obtain ⟨esa, rfl, _, _⟩ := WT.map_inv hwta
  obtain ⟨bb, hbb0⟩ := hs.inEnv hlb
  obtain ⟨vb0, hvb0⟩ := Option.isSome_iff_exists.mp ((hs.bind b vb bb hlb hbb0).live hdb)
  have hwtb := (hs.bind b vb bb hlb hbb0).wt (.inl hdb) vb0 hvb0
  rw [hvbt, hty] at hwtb
  obtain ⟨esb, rfl, _, _⟩ := WT.map_inv hwtb
  have hany : fn.params.any (·.isMutable) = false :=
    List.any_eq_false.mpr fun q hq => by simp [(resolverOk_spec hro).2.2.1 q hq |>.1]
  have hff : findFn cx f = pure fn := by unfold findFn; rw [hf]
  have hext : Ext (Kof [.mapMerge a b f]) Γ (Γ.modify b fun vi => { vi with dead := true }) :=
    ext_release (Ext.refl _ Γ) hs.nd hlb hrb (by simp [Kof, ownersTouched, flattenBlock, Stmt.flatten])
  have hnp : NoOwnerPushed Γ (Γ.modify b fun vi => { vi with dead := true }) := by
    intro y vi' hy hΓ
    have := isSome_iff_mem.mpr ((same_modify Γ b (f := fun vi => { vi with dead := true })
      fun _ => ⟨rfl, rfl⟩).same_names ▸ mem_names_of_lookup hy)
    rw [hΓ] at this; cases this
  rw [execStmt]
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hba0).anyE fun b' => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst s1; subst b'
  simp only [hva0]
  refine Hoare.bind' (lookup_live hbb0).anyE fun b' => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst s1; subst b'
  simp only [hvb0, hff, pure_bind, hany, Bool.false_eq_true, ↓reduceIte]
  refine Hoare.bind' (Hoare.conseq (mergeAll_t1 hM (resolveOK_call ihC hf hro hkt) ihR esb hs hbb0 hvb0)
    (fun _ h => h) (fun _ _ h => h) fun e s h => ?_) fun _ => Hoare.intro fun s2 ⟨hs2, bb', hbb', hbv'⟩ => ?_
  · rcases h with rfl | rfl | ⟨q, rfl, hT⟩
    · trivial
    · trivial
    · exact ⟨Γ, (AtP.refl hT).toP⟩
  refine Hoare.post setVal_eq.anyE fun _ s3 h3 => ?_
  subst h3
  have hT3 := hs2.moveOut (s' := { s2 with env := updateEnv b (fun c => { c with val := none }) s2.env })
    hlb hrb hlentb hbb' hbv' rfl rfl hs2.ownInv
  exact ⟨_, rfl, by simpa [Val.handles, Val.handlesPairs] using hT3, hext, hnp⟩

end stmt

end Core
