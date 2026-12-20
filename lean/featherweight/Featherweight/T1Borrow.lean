/-
Featherweight Brava — the relaxed statement invariant for borrowers (#520, stage C2 of
`HANDLE_CONTAINERS_PLAN.md`; R-10-LOOP-4, R-15-WITH-10, R-15-WITH-17).

`TInv.outer` asks every handle a non-owner binding holds to lie in `L`, the handles owned outside
the frame. A `Role.borrower src` binding (the iterator over a `Releasable` collection, its item, a
handle-typed `case` binder of either) holds handles that `src`, an owner of the *same* frame, still
owns: the lender keeps ownership (R-15-WITH-17). `TInvB` relaxes `outer` for borrowers: a live
borrower's handles lie in `L`, or in the current value of its `src`, a live owner that lies deeper
in `Γ` than the borrower (`Deeper`), so a `with` exit — which pops a prefix of `Γ` — never drops
the owner of what a surviving binding borrows.

Proven here: `TInv.toB` (every `TInv` is a `TInvB`), `TInvB.toTInv` (without borrowers the two
coincide), `TInvB.einv` (a borrower's handles are live), `TInvB.step`, `TInvB.permL`, and the
builders of `T1Inv` for `TInvB`: `TInvB.kill`/`release`/`moveOut` (premise `Env.lentFrom Γ h =
false`), `TInvB.weaken`/`markDead`/`killPositions`, `TInvB.update`, `TInvB.push'`/`push` (a new
borrower satisfies `BorrowOK`), `TInvB.pop` (via `Deeper.suffix`: a surviving borrower's source
survives), `TInvB.updateB` (an advanced borrower iterator). `TInvN` is `TInvB` with the builder API
of `TInv`, used by `AtP`/`AtK`/`AtPP`, `StmtOK1`/`BlockOK1` and every T1 case module:
`TInvN.kill`/`release`/`moveOut` take `Env.lentFrom Γ h = false` from `Check`'s rejections
(R-15-WITH-17), `TInvN.pushB` declares a borrower (`declBorrow`), `TInvN.updateB` advances one
(`assignBorrow`); `BorrowIn` (the borrows on their own) travels in `OuterIn` with a `return`.
-/
import Featherweight.T1Inv

namespace Core

open Core.Proof

/-- `src` is bound deeper in `Γ` than `x` (outside it: `Γ` is innermost first). -/
def Deeper (Γ : Env) (x src : String) : Prop :=
  ∃ Γ1 Γ2 : Env, Γ = Γ1 ++ Γ2 ∧ x ∈ Γ1.map Prod.fst ∧ src ∈ Γ2.map Prod.fst

/-- What a live borrower `x` of `src` holds: handles owned outside the frame, or handles of the
current value of `src`, a live owner deeper in `Γ`. -/
def BorrowOK (Γ : Env) (env : List (String × Binding)) (L : List HandleId) (x src : String)
    (v : Val) : Prop :=
  (∀ i ∈ v.handles, i ∈ L) ∨
    (Deeper Γ x src ∧ ∃ vs bs w, Γ.lookup src = some vs ∧ vs.role = .withOwner ∧
      env.lookup src = some bs ∧ bs.val = some w ∧ ∀ i ∈ v.handles, i ∈ w.handles)

/-- **The relaxed statement invariant**: `TInv` with `outer` for non-borrowers, and `borrow`. -/
structure TInvB (p : Program) (Γ : Env) (s : St) (L : List HandleId) : Prop where
  nd : NDE Γ
  names : s.env.map Prod.fst = Γ.map Prod.fst
  nores : Γ.lookup "result" = none
  bind : ∀ x vi b, Γ.lookup x = some vi → s.env.lookup x = some b → BindOK p s.env vi b
  wf : ∀ x vi, Γ.lookup x = some vi → WFVar Γ vi
  own : s.live.Perm (ownedOf Γ s.env ++ L)
  outer : ∀ x vi b v, Γ.lookup x = some vi → vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
    (vi.dead = false ∨ vi.role ≠ .readOnly) →
    s.env.lookup x = some b → b.val = some v → ∀ i ∈ v.handles, i ∈ L
  borrow : ∀ x vi src b v, Γ.lookup x = some vi → vi.role = .borrower src → vi.dead = false →
    s.env.lookup x = some b → b.val = some v → BorrowOK Γ s.env L x src v
  /-- A live borrower's source lies deeper in `Γ` (it was in scope when the borrower was declared,
  R-15-WITH-17): leaving a scope never strands a borrower, and an owner's borrowers lie in front of it. -/
  deep : ∀ x vi src, Γ.lookup x = some vi → vi.role = .borrower src → vi.dead = false → Deeper Γ x src
  ownInv : OwnInv s

/-- Every `TInv` is a `TInvB`: a borrower's handles lie in `L` (`TInv.outer`). -/
theorem TInv.toB {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInv p Γ s L)
    (hdp : ∀ x vi src, Γ.lookup x = some vi → vi.role = .borrower src → vi.dead = false → Deeper Γ x src) :
    TInvB p Γ s L where
  nd := h.nd
  names := h.names
  nores := h.nores
  bind := h.bind
  wf := h.wf
  own := h.own
  outer x vi b v hx hr _ hc hb hv := h.outer x vi b v hx hr hc hb hv
  borrow x vi src b v hx hr _ hb hv := by
    refine .inl (h.outer x vi b v hx (by rw [hr]; exact fun h => Role.noConfusion h)
      (.inr (by rw [hr]; exact fun h => Role.noConfusion h)) hb hv)
  deep := hdp
  ownInv := h.ownInv

/-- Without borrowers in `Γ`, `TInvB` is `TInv`. -/
theorem TInvB.toTInv {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInvB p Γ s L)
    (hno : ∀ x vi, Γ.lookup x = some vi → ∀ src, vi.role ≠ .borrower src) : TInv p Γ s L where
  nd := h.nd
  names := h.names
  nores := h.nores
  bind := h.bind
  wf := h.wf
  own := h.own
  outer x vi b v hx hr hc hb hv := h.outer x vi b v hx hr (hno x vi hx) hc hb hv
  ownInv := h.ownInv

/-- A borrower's handles are live: in `L`, or held by its live owner `src`. -/
theorem TInvB.einv {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInvB p Γ s L) :
    EInv1 p Γ s where
  live x vi hl hd := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      (lookup_isSome_of_names h.names (by rw [hl]; rfl))
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h.bind x vi b hl hb).live hd)
    exact ⟨b, v, hb, hv⟩
  wt x vi b v hl hd hb hv := (h.bind x vi b hl hb).wt (.inl hd) v hv
  valty x vi b v hl hd hb hv := (h.bind x vi b hl hb).valty hd v hv
  hlive x vi b v hl hd hb hv i hi := by
    by_cases hr : vi.role = .withOwner
    · exact h.own.mem_iff.mpr (List.mem_append_left _ (mem_ownedOf hl hr hb hv hi))
    · by_cases hbr : ∃ src, vi.role = .borrower src
      · obtain ⟨src, hsrc⟩ := hbr
        rcases h.borrow x vi src b v hl hsrc hd hb hv with hL | ⟨_, vs, bs, w, hls, hrs, hbs, hws, hsub⟩
        · exact h.own.mem_iff.mpr (List.mem_append_right _ (hL i hi))
        · exact h.own.mem_iff.mpr (List.mem_append_left _ (mem_ownedOf hls hrs hbs hws (hsub i hi)))
      · have hno : ∀ src, vi.role ≠ .borrower src := fun src e => hbr ⟨src, e⟩
        exact h.own.mem_iff.mpr (List.mem_append_right _ (h.outer x vi b v hl hr hno (.inl hd) hb hv i hi))
  own := h.ownInv

/-- A step that keeps the frame and the owner table (up to order). -/
theorem TInvB.step {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} (h : TInvB p Γ s L)
    (he : s'.env = s.env) (hl : s'.live.Perm s.live) (ho : OwnInv s') : TInvB p Γ s' L where
  nd := h.nd
  names := he ▸ h.names
  nores := h.nores
  bind x vi b hx hb := by rw [he] at hb ⊢; exact h.bind x vi b hx hb
  wf := h.wf
  own := by rw [he]; exact hl.trans h.own
  outer x vi b v hx hr hno hc hb hv := h.outer x vi b v hx hr hno hc (he ▸ hb) hv
  borrow x vi src b v hx hr hd hb hv := by
    rw [he]; exact h.borrow x vi src b v hx hr hd (he ▸ hb) hv
  deep := h.deep
  ownInv := ho

theorem BorrowOK.permL {Γ : Env} {env : List (String × Binding)} {L L' : List HandleId}
    {x src : String} {v : Val} (h : BorrowOK Γ env L x src v) (hp : L.Perm L') :
    BorrowOK Γ env L' x src v := by
  rcases h with hL | hr
  · exact .inl fun i hi => hp.mem_iff.mp (hL i hi)
  · exact .inr hr

theorem TInvB.permL {p : Program} {Γ : Env} {s : St} {L L' : List HandleId} (h : TInvB p Γ s L)
    (hp : L.Perm L') : TInvB p Γ s L' :=
  { h with
    own := h.own.trans (hp.append_left _)
    outer := fun x vi b v hx hr hno hc hb hv i hi => hp.mem_iff.mp (h.outer x vi b v hx hr hno hc hb hv i hi)
    borrow := fun x vi src b v hx hr hd hb hv => (h.borrow x vi src b v hx hr hd hb hv).permL hp }

/-- `Deeper` survives pushing a binding in front. -/
theorem Deeper.push {Γ : Env} {x src : String} (h : Deeper Γ x src) (q : String × VarInfo) :
    Deeper (q :: Γ) x src := by
  obtain ⟨Γ1, Γ2, he, hx, hs⟩ := h
  exact ⟨q :: Γ1, Γ2, by rw [he]; rfl, List.mem_cons_of_mem _ hx, hs⟩

/-- A pushed borrower of a binding already in `Γ` lies in front of it. -/
theorem Deeper.front {Γ : Env} {x src : String} (vi : VarInfo) (hs : src ∈ Γ.map Prod.fst) :
    Deeper ((x, vi) :: Γ) x src :=
  ⟨[(x, vi)], Γ, rfl, by simp, hs⟩

/-! ## Transport of `Deeper` and `BorrowOK` -/

/-- `Deeper` depends only on the names of `Γ`. -/
theorem Deeper.of_names {Γ Γ' : Env} {x src : String} (h : Deeper Γ x src)
    (hn : Γ'.map Prod.fst = Γ.map Prod.fst) : Deeper Γ' x src := by
  obtain ⟨Γ1, Γ2, he, hx, hs⟩ := h
  subst he
  refine ⟨Γ'.take Γ1.length, Γ'.drop Γ1.length, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · rw [List.map_take, hn, List.map_append, List.take_left' (by simp)]; exact hx
  · rw [List.map_drop, hn, List.map_append, List.drop_left' (by simp)]; exact hs

/-- Killing bindings lends from no new source. -/
theorem Env.lentFrom_markDead {Γ : Env} {src : String} (h : Env.lentFrom Γ src = false) (D : List String) :
    Env.lentFrom (markDead Γ D) src = false := by
  unfold Env.lentFrom markDead at *
  rw [List.any_map]
  apply List.any_eq_false.mpr
  intro ⟨y, vi⟩ hm
  have := List.any_eq_false.mp h (y, vi) hm
  simp only [Function.comp_apply]
  split <;> simp_all [VarInfo.borrows]

/-- A source with no live borrower: every borrower of it is dead. -/
theorem Env.lentFrom_dead {Γ : Env} {src x : String} {vi : VarInfo} (h : Env.lentFrom Γ src = false)
    (hl : Γ.lookup x = some vi) (hr : vi.role = .borrower src) : vi.dead = true := by
  unfold Env.lentFrom at h
  have := List.any_eq_false.mp h (x, vi) (List.lookup_mem' hl)
  cases hd : vi.dead
  · simp [VarInfo.borrows, hd, hr] at this
  · rfl

/-- `BorrowOK` carried to a later frame: the same names, the source still a live owner with the
same binding, and `L` grown. -/
theorem BorrowOK.mono {Γ Γ' : Env} {env env' : List (String × Binding)} {L L' : List HandleId}
    {x src : String} {v : Val} (h : BorrowOK Γ env L x src v) (hn : Γ'.map Prod.fst = Γ.map Prod.fst)
    (hΓ : ∀ vs, Γ.lookup src = some vs → vs.role = .withOwner →
      ∃ vs', Γ'.lookup src = some vs' ∧ vs'.role = .withOwner)
    (henv : ∀ vs, Γ.lookup src = some vs → vs.role = .withOwner → env'.lookup src = env.lookup src)
    (hL : ∀ j ∈ L, j ∈ L') : BorrowOK Γ' env' L' x src v := by
  rcases h with hL0 | ⟨hd, vs, bs, w, hls, hrs, hbs, hws, hsub⟩
  · exact .inl fun i hi => hL i (hL0 i hi)
  · obtain ⟨vs', hls', hrs'⟩ := hΓ vs hls hrs
    exact .inr ⟨hd.of_names hn, vs', bs, w, hls', hrs', by rw [henv vs hls hrs]; exact hbs, hws, hsub⟩

/-! ## Releasing or moving an owner nobody borrows from -/

/-- **An owner giving up its value keeps the relaxed invariant**, when no live borrower borrows
from it (`Env.lentFrom Γ h = false`, R-15-WITH-17). -/
theorem TInvB.kill {p : Program} {Γ : Env} {s s' : St} {L L' : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} (hT : TInvB p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ h = false)
    (hb : s.env.lookup h = some b)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env)
    (hown' : s'.live.Perm (ownedOf Γ (updateEnv h (fun b => { b with val := none }) s.env) ++ L'))
    (hLL : ∀ j ∈ L, j ∈ L')
    (ho : OwnInv s') : TInvB p (Γ.modify h fun vi => { vi with dead := true }) s' L' := by
  have hsh := same_modify Γ h (f := fun vi => { vi with dead := true }) fun _ => ⟨rfl, rfl⟩
  have hnm := hsh.same_names
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  have LΓ : ∀ y, (Γ.modify h fun vi => { vi with dead := true }).lookup y =
      if y = h then (Γ.lookup y).map (fun vi => { vi with dead := true }) else Γ.lookup y :=
    lookup_modify Γ h _
  refine ⟨hT.nd.of_names hnm, hen.trans (hT.names.trans hnm.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ho⟩
  · cases hres : (Γ.modify h fun vi => { vi with dead := true }).lookup "result" with
    | none => rfl
    | some w => obtain ⟨vi0, hl0, _⟩ := hsh.same_lookup hres; rw [hT.nores] at hl0; cases hl0
  · intro y vi' c hy hc
    rw [LΓ] at hy
    by_cases hyh : y = h
    · subst hyh
      simp only [↓reduceIte, hl, Option.map_some, Option.some.injEq] at hy
      subst hy
      rw [he, lookup_update_self hb] at hc; cases hc
      have hB := hT.bind y vi b hl hb
      refine ⟨fun _ v hv => ?_, fun hd => ?_, fun hd => ?_, hB.typed, fun h' => ?_, fun _ => ?_,
        fun _ v hv => by cases hv⟩
      · cases hv
      · cases hd
      · cases hd
      · rw [hr] at h'; rcases h' with h' | h' <;> cases h'
      · simp
    · simp only [hyh, ↓reduceIte] at hy
      rw [he, lookup_update_ne hyh] at hc
      have hB := hT.bind y vi' c hy hc
      refine ⟨hB.wt, hB.live, fun hd v hv' => ?_, hB.typed, hB.kept, hB.owner, hB.conf⟩
      refine ValTy.relist (hT.wf y vi' hy).posok (fun z hz c' vs hc' hcv => ?_) (hB.valty hd v hv')
      have hzh : z ≠ h := by
        intro e; subst e
        exact (hT.wf y vi' hy).posOwn z vi hz hl hr
      exact ⟨c', vs, by rw [he, lookup_update_ne hzh]; exact hc', hcv, rfl⟩
  · intro y vi' hy
    obtain ⟨vi0, hl0, ht0, hro0⟩ := hsh.same_lookup hy
    have hW := hT.wf y vi0 hl0
    refine ⟨ht0 ▸ hW.posok, fun xs hxs => ?_, fun h' => ht0 ▸ hW.plain (hro0 ▸ h'),
      fun h' => ht0 ▸ hW.owner (hro0 ▸ h'), fun xs vl hxs hxl => ?_⟩
    · obtain ⟨vl, el, hxl, hel⟩ := hW.posList xs (ht0 ▸ hxs)
      obtain ⟨vl', hl', ht', _⟩ := hsh.same_lookup' hxl
      exact ⟨vl', el, hl', by rw [ht', hel]⟩
    · obtain ⟨vl0, hl0', _, hr0⟩ := hsh.same_lookup hxl
      rw [hr0]; exact hW.posOwn xs vl0 (ht0 ▸ hxs) hl0'
  · rw [ownedOf_same hsh, he]
    exact hown'
  · intro y vi' c v hy hro hno hd' hc hv j hj
    rw [LΓ] at hy
    by_cases hyh : y = h
    · subst hyh; rw [he, lookup_update_self hb] at hc; cases hc; cases hv
    · simp only [hyh, ↓reduceIte] at hy
      rw [he, lookup_update_ne hyh] at hc
      exact hLL j (hT.outer y vi' c v hy hro hno hd' hc hv j hj)
  · intro y vi' src c v hy hro hd' hc hv
    rw [LΓ] at hy
    by_cases hyh : y = h
    · subst hyh; rw [he, lookup_update_self hb] at hc; cases hc; cases hv
    · simp only [hyh, ↓reduceIte] at hy
      rw [he, lookup_update_ne hyh] at hc
      have hsrc : src ≠ h := by
        intro e; subst e
        rw [Env.lentFrom_dead hlent hy hro] at hd'; cases hd'
      refine (hT.borrow y vi' src c v hy hro hd' hc hv).mono hnm (fun vs hls hrs => ?_)
        (fun _ _ _ => by rw [he, lookup_update_ne hsrc]) hLL
      exact ⟨vs, by rw [LΓ]; simp [hsrc, hls], hrs⟩
  · intro y vi' src hy hro hd'
    rw [LΓ] at hy
    by_cases hyh : y = h
    · subst hyh
      simp only [↓reduceIte, hl, Option.map_some, Option.some.injEq] at hy
      subst hy; simp only at hro; rw [hr] at hro; cases hro
    · simp only [hyh, ↓reduceIte] at hy
      exact (hT.deep y vi' src hy hro hd').of_names hnm

/-- **Releasing an owner nobody borrows from keeps the relaxed invariant.** -/
theorem TInvB.release {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} {w : Val} (hT : TInvB p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ h = false)
    (hb : s.env.lookup h = some b) (hv : b.val = some w)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env) (hlive : s.live.Perm (w.handles ++ s'.live))
    (ho : OwnInv s') : TInvB p (Γ.modify h fun vi => { vi with dead := true }) s' L := by
  refine hT.kill hl hr hlent hb he ?_ (fun _ h => h) ho
  have hp := ownedOf_release hb hv hT.nd hl hr
  have h1 : (w.handles ++ s'.live).Perm (w.handles ++ (ownedOf Γ (updateEnv h (fun b => { b with val := none }) s.env) ++ L)) :=
    hlive.symm.trans (hT.own.trans (by rw [← List.append_assoc]; exact hp.append_right L))
  exact (List.perm_append_left_iff _).mp h1

/-- **Moving out an owner nobody borrows from keeps the relaxed invariant**: its handles are owned
outside the frame from now on. -/
theorem TInvB.moveOut {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} {w : Val} (hT : TInvB p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ h = false)
    (hb : s.env.lookup h = some b) (hv : b.val = some w)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') : TInvB p (Γ.modify h fun vi => { vi with dead := true }) s' (w.handles ++ L) := by
  refine hT.kill hl hr hlent hb he ?_ (fun j h => List.mem_append_right _ h) ho
  have hp := ownedOf_release hb hv hT.nd hl hr
  rw [hlive]
  refine hT.own.trans ?_
  refine (hp.append_right L).trans ?_
  rw [← List.append_assoc]
  exact List.perm_append_comm.append_right L


/-! ## Weakening `Check`'s view -/

theorem All2.wrel_lookup_fwd {Γ Γ' : Env} (hw : All2 WRel Γ Γ') {x : String} {vi : VarInfo}
    (hl : Γ.lookup x = some vi) : ∃ vi', Γ'.lookup x = some vi' ∧ WRel (x, vi) (x, vi') := by
  have hm : x ∈ Γ'.map Prod.fst := hw.wrel_names ▸ mem_names_of_lookup hl
  obtain ⟨vi', hvi'⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hm)
  obtain ⟨vi0, hl0, hr⟩ := hw.wrel_lookup hvi'
  rw [hl] at hl0; cases hl0
  exact ⟨vi', hvi', hr⟩

/-- **Weakening `Check`'s view keeps the relaxed invariant**: more bindings dead, owners unchanged. -/
theorem TInvB.weaken {p : Program} {Γ Γ' : Env} {s : St} {L : List HandleId} (h : TInvB p Γ s L)
    (hw : All2 WRel Γ Γ') : TInvB p Γ' s L where
  nd := h.nd.of_names hw.wrel_names
  names := h.names.trans hw.wrel_names.symm
  nores := by
    cases hr : Γ'.lookup "result" with
    | none => rfl
    | some vi' =>
        obtain ⟨vi, hl, _⟩ := hw.wrel_lookup hr
        rw [h.nores] at hl; cases hl
  bind x vi' b hx hb := by
    obtain ⟨vi, hl, _, ht, hro, hd, how⟩ := hw.wrel_lookup hx
    simp only at ht hro hd how
    have hB := h.bind x vi b hl hb
    exact ⟨fun hc v hv => ht ▸ hB.wt (hc.imp hd (fun h => hro ▸ h)) v hv, fun hd' => hB.live (hd hd'),
      fun hd' v hv => ht ▸ hB.valty (hd hd') v hv, fun hr => ht ▸ hB.typed (by simpa [VarInfo.typedB_congr hro ht] using hr),
      fun hr => hB.kept (hro ▸ hr), fun hr => by rw [how (hro ▸ hr)]; exact hB.owner (hro ▸ hr),
      fun hr v hv => ht ▸ hB.conf (hro ▸ hr) v hv⟩
  wf x vi' hx := by
    obtain ⟨vi, hl, _, ht, hro, _, _⟩ := hw.wrel_lookup hx
    simp only at ht hro
    have hW := h.wf x vi hl
    refine ⟨ht ▸ hW.posok, fun xs hxs => ?_, fun hr => ht ▸ hW.plain (hro ▸ hr),
      fun hr => ht ▸ hW.owner (hro ▸ hr), fun xs vl hxs hxl => ?_⟩
    · obtain ⟨vl, el, hxl, hel⟩ := hW.posList xs (ht ▸ hxs)
      obtain ⟨vl', hvl', _, ht0, _⟩ := hw.wrel_lookup_fwd hxl
      exact ⟨vl', el, hvl', by simp only at ht0; rw [ht0, hel]⟩
    · obtain ⟨vl0, hl0, _, _, hr0, _⟩ := hw.wrel_lookup hxl
      simp only at hr0
      rw [hr0]; exact hW.posOwn xs vl0 (ht ▸ hxs) hl0
  own := by rw [ownedOf_wrel hw]; exact h.own
  outer x vi' b v hx hr hno hc hb hv := by
    obtain ⟨vi, hl, _, _, hro, hd, _⟩ := hw.wrel_lookup hx
    simp only at hro hd
    exact h.outer x vi b v hl (hro ▸ hr) (fun src e => hno src (hro.trans e))
      (hc.imp hd fun h' e => h' (hro.trans e)) hb hv
  borrow x vi' src b v hx hr hd hb hv := by
    obtain ⟨vi, hl, _, _, hro, hdd, _⟩ := hw.wrel_lookup hx
    simp only at hro hdd
    refine (h.borrow x vi src b v hl (hro ▸ hr) (hdd hd) hb hv).mono hw.wrel_names
      (fun vs hls hrs => ?_) (fun _ _ _ => rfl) fun _ h => h
    obtain ⟨vs', hls', _, _, hro', _⟩ := hw.wrel_lookup_fwd hls
    exact ⟨vs', hls', by simp only at hro'; rw [hro', hrs]⟩
  deep x vi' src hx hr hd := by
    obtain ⟨vi, hl, _, _, hro, hdd, _⟩ := hw.wrel_lookup hx
    simp only at hro hdd
    exact (h.deep x vi src hl (hro ▸ hr) (hdd hd)).of_names hw.wrel_names
  ownInv := h.ownInv

theorem TInvB.markDead {p : Program} {Γ : Env} {s : St} {K : List HandleId} (h : TInvB p Γ s K)
    {L : List String} (hL : ∀ x ∈ L, ∀ vi, Γ.lookup x = some vi → vi.role ≠ .withOwner) :
    TInvB p (markDead Γ L) s K :=
  h.weaken (wrel_markDead hL h.nd)

theorem TInvB.killPositions {p : Program} {Γ : Env} {s : St} {K : List HandleId} (h : TInvB p Γ s K)
    (L : List String) : TInvB p (killPositions Γ L) s K :=
  h.weaken (wrel_killPositions h.nd fun x vi hl hr => (h.wf x vi hl).owner hr)

/-! ## Rebinding a plain binding -/

/-- **Rebinding a plain binding keeps the relaxed invariant** (the hypotheses of `TInv.update`). -/
theorem TInvB.update {p : Program} {Γ Γ' : Env} {s s' : St} {L : List HandleId} {x : String} {vi : VarInfo}
    {b : Binding} {o : Option Val}
    (h : TInvB p Γ s L) (hl : Γ.lookup x = some vi) (hpl : vi.role = .plain) (hb : s.env.lookup x = some b)
    (he : s'.env = updateEnv x (fun b => { b with val := o }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') (hwt : ∀ v, o = some v → WT p vi.ty v) (hsh : All2 SameShape Γ Γ')
    (hrel : ∀ y vi' vi0, Γ'.lookup y = some vi' → Γ.lookup y = some vi0 →
      (vi0.role = .withOwner → vi'.dead = vi0.dead) ∧
      (y ≠ x → vi'.dead = false → vi0.dead = false) ∧
      (y ≠ x → vi'.dead = false → vi0.ty.positionList? = some x →
        ∃ vs vs', b.val = some (.list vs) ∧ o = some (.list vs') ∧ vs'.length = vs.length) ∧
      (y = x → vi'.dead = false → ∃ v, o = some v ∧ ValTy s'.env vi.ty v)) :
    TInvB p Γ' s' L := by
  have hnm := hsh.same_names
  have hnoh : vi.ty.hasHandle = false := (h.wf x vi hl).plain hpl
  have hbt : b.ty = some vi.ty := (h.bind x vi b hl hb).typed (VarInfo.typedB_of_role (by rw [hpl]; decide))
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  refine ⟨h.nd.of_names hnm, hen.trans (h.names.trans hnm.symm), ?nores, ?bind, ?wf, ?own, ?outer, ?borrow, ?deep, ho⟩
  · cases hr : Γ'.lookup "result" with
    | none => rfl
    | some vi' => obtain ⟨vi0, hl0, _⟩ := hsh.same_lookup hr; rw [h.nores] at hl0; cases hl0
  · intro y vi' c' hy hc'
    obtain ⟨vi0, hl0, ht0, hro0⟩ := hsh.same_lookup hy
    obtain ⟨hown, hdead, hpos, hself⟩ := hrel y vi' vi0 hy hl0
    by_cases hyx : y = x
    · subst hyx
      rw [hl] at hl0; cases hl0
      rw [he, lookup_update_self hb] at hc'; cases hc'
      refine ⟨fun _ v hv => ht0 ▸ hwt v hv, fun hd => ?_, fun hd v hv => ?_, fun _ => by rw [ht0]; exact hbt,
        fun hr => by rw [hro0, hpl] at hr; simp at hr, (fun hr => by rw [hro0, hpl] at hr; cases hr),
        fun hr => by rw [hro0, hpl] at hr; cases hr⟩
      · obtain ⟨v, hv, _⟩ := hself rfl hd; simp [hv]
      · obtain ⟨w, hw, hvt⟩ := hself rfl hd
        simp only at hv; rw [hv] at hw; cases hw; rw [ht0]; exact hvt
    · rw [he, lookup_update_ne hyx] at hc'
      have hB := h.bind y vi0 c' hl0 hc'
      refine ⟨fun hc v hv => ht0 ▸ hB.wt (hc.imp (hdead hyx) (fun h => hro0 ▸ h)) v hv,
        fun hd => hB.live (hdead hyx hd), fun hd v hv => ?_,
        fun hr => ht0 ▸ hB.typed (by simpa [VarInfo.typedB_congr hro0 ht0] using hr), fun hr => hB.kept (hro0 ▸ hr),
        fun hr => by rw [hown (hro0 ▸ hr)]; exact hB.owner (hro0 ▸ hr),
        fun hr v hv => ht0 ▸ hB.conf (hro0 ▸ hr) v hv⟩
      rw [ht0]
      refine ValTy.relist (h.wf y vi0 hl0).posok (fun z hz c vs hc hcv => ?_) (hB.valty (hdead hyx hd) v hv)
      by_cases hzx : z = x
      · subst hzx
        rw [hb] at hc; cases hc
        obtain ⟨vs0, vs', hb', ho', hlen⟩ := hpos hyx hd hz
        rw [hb'] at hcv; cases hcv
        exact ⟨_, vs', by rw [he]; exact lookup_update_self hb, by simp [ho'], hlen⟩
      · exact ⟨c, vs, by rw [he, lookup_update_ne hzx]; exact hc, hcv, rfl⟩
  · intro y vi' hy
    obtain ⟨vi0, hl0, ht0, hro0⟩ := hsh.same_lookup hy
    have hW := h.wf y vi0 hl0
    refine ⟨ht0 ▸ hW.posok, fun xs hxs => ?_, fun hr => ht0 ▸ hW.plain (hro0 ▸ hr),
      fun hr => ht0 ▸ hW.owner (hro0 ▸ hr), fun xs vl hxs hxl => ?_⟩
    · obtain ⟨vl, el, hxl, hel⟩ := hW.posList xs (ht0 ▸ hxs)
      obtain ⟨vl', hl', ht', _⟩ := hsh.same_lookup' hxl
      exact ⟨vl', el, hl', by rw [ht', hel]⟩
    · obtain ⟨vl0, hl0', _, hr0⟩ := hsh.same_lookup hxl
      rw [hr0]; exact hW.posOwn xs vl0 (ht0 ▸ hxs) hl0'
  · rw [ownedOf_same hsh, hlive]
    have : ownedOf Γ s'.env = ownedOf Γ s.env := ownedOf_congr' fun y w hy hr => by
      have hyx : y ≠ x := by
        intro e; subst e
        have := h.nd.eq_of_mem (List.lookup_mem' hl) hy
        subst this; rw [hpl] at hr; cases hr
      rw [he, lookup_update_ne hyx]
    rw [this]; exact h.own
  · intro y vi' c' v hy hr hno hd' hc' hv i hi
    obtain ⟨vi0, hl0, ht0, hro0⟩ := hsh.same_lookup hy
    by_cases hyx : y = x
    · subst hyx
      rw [hl] at hl0; cases hl0
      rw [he, lookup_update_self hb] at hc'; cases hc'
      simp only at hv
      rw [WT.handles_nil (hwt _ hv) hnoh] at hi; cases hi
    · rw [he, lookup_update_ne hyx] at hc'
      exact h.outer y vi0 c' v hl0 (hro0 ▸ hr) (fun src e => hno src (hro0.trans e))
        (hd'.imp ((hrel y vi' vi0 hy hl0).2.1 hyx) fun h' e => h' (hro0.trans e)) hc' hv i hi
  · intro y vi' src c' v hy hr hd' hc' hv
    obtain ⟨vi0, hl0, _, hro0⟩ := hsh.same_lookup hy
    have hyx : y ≠ x := by
      intro e; subst e; rw [hl] at hl0; cases hl0; rw [hro0, hpl] at hr; cases hr
    rw [he, lookup_update_ne hyx] at hc'
    refine (h.borrow y vi0 src c' v hl0 (hro0 ▸ hr) ((hrel y vi' vi0 hy hl0).2.1 hyx hd') hc' hv).mono hnm
      (fun vs hls hrs => ?_) ?_ fun _ h => h
    · obtain ⟨vs', hls', _, hro'⟩ := hsh.same_lookup' hls
      exact ⟨vs', hls', by rw [hro', hrs]⟩
    · intro vs hls hrs
      have hsx : src ≠ x := by
        intro e; subst e; rw [hl] at hls; cases hls; rw [hpl] at hrs; cases hrs
      rw [he, lookup_update_ne hsx]
  · intro y vi' src hy hr hd'
    obtain ⟨vi0, hl0, _, hro0⟩ := hsh.same_lookup hy
    have hyx : y ≠ x := by
      intro e; subst e; rw [hl] at hl0; cases hl0; rw [hro0, hpl] at hr; cases hr
    exact (h.deep y vi0 src hl0 (hro0 ▸ hr) ((hrel y vi' vi0 hy hl0).2.1 hyx hd')).of_names hnm

/-- **Rebinding a borrower keeps the relaxed invariant** (stage C1, `it = iterAdvance(it)`): the new
value is again a borrow of the same source (`hbor`), and a position over `x` keeps its length. -/
theorem TInvB.updateB {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {x src : String} {vi : VarInfo}
    {b : Binding} {o : Option Val}
    (h : TInvB p Γ s L) (hl : Γ.lookup x = some vi) (hbr : vi.role = .borrower src) (hb : s.env.lookup x = some b)
    (he : s'.env = updateEnv x (fun b => { b with val := o }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') (hB' : BindOK p s'.env vi { b with val := o })
    (hpos : ∀ y vi0, y ≠ x → Γ.lookup y = some vi0 → vi0.dead = false → vi0.ty.positionList? = some x →
        ∃ vs vs', b.val = some (.list vs) ∧ o = some (.list vs') ∧ vs'.length = vs.length)
    (hbor : vi.dead = false → ∀ v, o = some v → BorrowOK Γ s'.env L x src v) :
    TInvB p Γ s' L := by
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  have hsx : ∀ {y vs}, Γ.lookup y = some vs → vs.role = .withOwner → y ≠ x := fun hy hr e => by
    subst e; rw [hl] at hy; cases hy; rw [hbr] at hr; cases hr
  refine ⟨h.nd, hen.trans h.names, h.nores, ?bind, h.wf, ?own, ?outer, ?borrow, h.deep, ho⟩
  · intro y vi0 c' hy hc'
    by_cases hyx : y = x
    · subst hyx
      rw [hl] at hy; cases hy
      rw [he, lookup_update_self hb] at hc'; cases hc'; exact hB'
    · rw [he, lookup_update_ne hyx] at hc'
      have hB := h.bind y vi0 c' hy hc'
      refine ⟨hB.wt, hB.live, fun hd v hv => ?_, hB.typed, hB.kept, hB.owner, hB.conf⟩
      refine ValTy.relist (h.wf y vi0 hy).posok (fun z hz c vs hc hcv => ?_) (hB.valty hd v hv)
      by_cases hzx : z = x
      · subst hzx
        rw [hb] at hc; cases hc
        obtain ⟨vs0, vs', hb', ho', hlen⟩ := hpos y vi0 hyx hy hd hz
        rw [hb'] at hcv; cases hcv
        exact ⟨_, vs', by rw [he]; exact lookup_update_self hb, by simp [ho'], hlen⟩
      · exact ⟨c, vs, by rw [he, lookup_update_ne hzx]; exact hc, hcv, rfl⟩
  · rw [hlive]
    have : ownedOf Γ s'.env = ownedOf Γ s.env := ownedOf_congr' fun y w hy hr => by
      rw [he, lookup_update_ne (hsx (lookup_of_mem_nd h.nd hy) hr)]
    rw [this]; exact h.own
  · intro y vi0 c' v hy hr hno hd' hc' hv i hi
    have hyx : y ≠ x := by
      intro e; subst e; rw [hl] at hy; cases hy; exact hno src hbr
    rw [he, lookup_update_ne hyx] at hc'
    exact h.outer y vi0 c' v hy hr hno hd' hc' hv i hi
  · intro y vi0 src' c' v hy hr hd' hc' hv
    by_cases hyx : y = x
    · subst hyx
      rw [hl] at hy; cases hy
      rw [hbr] at hr; cases hr
      rw [he, lookup_update_self hb] at hc'; cases hc'
      exact hbor hd' v hv
    · rw [he, lookup_update_ne hyx] at hc'
      refine (h.borrow y vi0 src' c' v hy hr hd' hc' hv).mono rfl
        (fun vs hls hrs => ⟨vs, hls, hrs⟩) (fun vs hls hrs => ?_) fun _ h => h
      rw [he, lookup_update_ne (hsx hls hrs)]

/-! ## Declaring a binding -/

/-- A borrow survives declaring a fresh binding in front. -/
theorem BorrowOK.push {Γ : Env} {env : List (String × Binding)} {L : List HandleId} {y src x : String}
    {v : Val} {vi : VarInfo} {b : Binding} (h : BorrowOK Γ env L y src v) (hx : Γ.lookup x = none) :
    BorrowOK ((x, vi) :: Γ) ((x, b) :: env) L y src v := by
  rcases h with hL | ⟨hd, vs, bs, w, hls, hrs, hbs, hws, hsub⟩
  · exact .inl hL
  · have hsx : src ≠ x := by intro e; subst e; rw [hx] at hls; cases hls
    exact .inr ⟨hd.push _, vs, bs, w, by rw [lookup_cons_ne hsx]; exact hls, hrs,
      by rw [lookup_cons_ne hsx]; exact hbs, hws, hsub⟩

/-- **Declaring a fresh binding keeps the relaxed invariant**; a new borrower satisfies `hbor`. -/
theorem TInvB.push' {p : Program} {Γ : Env} {s s' : St} {L0 L : List HandleId} {x : String} {vi : VarInfo}
    {b : Binding} (h : TInvB p Γ s L0) (hx : Γ.lookup x = none) (hres : x ≠ "result")
    (he : s'.env = (x, b) :: s.env) (hB : BindOK p s'.env vi b) (hW : WFVar ((x, vi) :: Γ) vi)
    (hown : s'.live.Perm (ownedOf ((x, vi) :: Γ) s'.env ++ L))
    (hout : vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
      (vi.dead = false ∨ vi.role ≠ .readOnly) → ∀ v, b.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hbor : ∀ src, vi.role = .borrower src → vi.dead = false → ∀ v, b.val = some v →
      BorrowOK ((x, vi) :: Γ) s'.env L x src v)
    (hdeep : ∀ src, vi.role = .borrower src → vi.dead = false → src ∈ Γ.map Prod.fst)
    (houtΓ : ∀ y w c v, Γ.lookup y = some w → w.role ≠ .withOwner → (∀ src, w.role ≠ .borrower src) →
      (w.dead = false ∨ w.role ≠ .readOnly) →
      s.env.lookup y = some c → c.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hborΓ : ∀ y w src c v, Γ.lookup y = some w → w.role = .borrower src → w.dead = false →
      s.env.lookup y = some c → c.val = some v → BorrowOK Γ s.env L y src v) (ho : OwnInv s') :
    TInvB p ((x, vi) :: Γ) s' L := by
  have hxe : s.env.lookup x = none := by
    cases hq : s.env.lookup x with
    | none => rfl
    | some c =>
        have := lookup_isSome_of_names h.names.symm (by rw [hq]; rfl)
        rw [hx] at this; cases this
  have neE : ∀ {y c}, s.env.lookup y = some c → y ≠ x := fun hy e => by
    subst e; rw [hxe] at hy; cases hy
  have neΓ : ∀ {y w}, Γ.lookup y = some w → y ≠ x := fun hy e => by
    subst e; rw [hx] at hy; cases hy
  have mv : ∀ {T w}, T.positionOk = true → ValTy s.env T w → ValTy s'.env T w := fun hT hw => by
    rw [he]; exact ValTy.move hT (fun xs _ c hc => by rw [lookup_cons_ne (neE hc)]; exact hc) hw
  refine ⟨h.nd.cons_fresh hx, by rw [he]; simp [h.names], ?_, ?_, ?_, hown, ?_, ?_, ?_, ho⟩
  · rw [lookup_cons_ne (Ne.symm hres)]; exact h.nores
  · intro y w c hl hc
    by_cases hy : y = x
    · subst hy; simp at hl; subst hl; rw [he] at hc; simp at hc; subst hc; exact hB
    · rw [lookup_cons_ne hy] at hl; rw [he, lookup_cons_ne hy] at hc
      have hB0 := h.bind y w c hl hc
      exact ⟨hB0.wt, hB0.live, fun hd v hv => mv (h.wf y w hl).posok (hB0.valty hd v hv), hB0.typed, hB0.kept,
        hB0.owner, hB0.conf⟩
  · intro y w hl
    by_cases hy : y = x
    · subst hy; simp at hl; subst hl; exact hW
    · rw [lookup_cons_ne hy] at hl
      have hW0 := h.wf y w hl
      refine ⟨hW0.posok, fun xs hxs => ?_, hW0.plain, hW0.owner, fun xs vl hxs hxl => ?_⟩
      · obtain ⟨vl, el, hxl, hel⟩ := hW0.posList xs hxs
        exact ⟨vl, el, by rw [lookup_cons_ne (neΓ hxl)]; exact hxl, hel⟩
      · obtain ⟨vl0, el, hxl0, _⟩ := hW0.posList xs hxs
        rw [lookup_cons_ne (neΓ hxl0), hxl0] at hxl; cases hxl
        exact hW0.posOwn xs _ hxs hxl0
  · intro y w c v hl hr hno hd' hc hv
    by_cases hy : y = x
    · subst hy; simp at hl; subst hl; rw [he] at hc; simp at hc; subst hc; exact hout hr hno hd' v hv
    · rw [lookup_cons_ne hy] at hl; rw [he, lookup_cons_ne hy] at hc
      exact houtΓ y w c v hl hr hno hd' hc hv
  · intro y w src c v hl hr hd' hc hv
    by_cases hy : y = x
    · subst hy; simp at hl; subst hl; rw [he] at hc; simp at hc; subst hc; exact hbor src hr hd' v hv
    · rw [lookup_cons_ne hy] at hl; rw [he, lookup_cons_ne hy] at hc
      rw [he]; exact (hborΓ y w src c v hl hr hd' hc hv).push hx
  · intro y w src hl hr hd'
    by_cases hy : y = x
    · subst hy; simp at hl; subst hl; exact Deeper.front _ (hdeep src hr hd')
    · rw [lookup_cons_ne hy] at hl; exact (h.deep y w src hl hr hd').push _

/-- **Declaring a fresh binding keeps the relaxed invariant.** -/
theorem TInvB.push {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {x : String} {vi : VarInfo}
    {b : Binding} (h : TInvB p Γ s L) (hx : Γ.lookup x = none) (hres : x ≠ "result")
    (he : s'.env = (x, b) :: s.env) (hB : BindOK p s'.env vi b) (hW : WFVar ((x, vi) :: Γ) vi)
    (hown : s'.live.Perm (ownedOf ((x, vi) :: Γ) s'.env ++ L))
    (hout : vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
      (vi.dead = false ∨ vi.role ≠ .readOnly) → ∀ v, b.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hbor : ∀ src, vi.role = .borrower src → vi.dead = false → ∀ v, b.val = some v →
      BorrowOK ((x, vi) :: Γ) s'.env L x src v)
    (hdeep : ∀ src, vi.role = .borrower src → vi.dead = false → src ∈ Γ.map Prod.fst) (ho : OwnInv s') :
    TInvB p ((x, vi) :: Γ) s' L :=
  h.push' hx hres he hB hW hown hout hbor hdeep h.outer h.borrow ho

/-! ## Leaving a scope -/

/-- A binding of a suffix borrows from deeper in that suffix. -/
theorem Deeper.suffix {P S : Env} {x src : String} (h : Deeper (P ++ S) x src) (hnd : NDE (P ++ S))
    (hx : x ∈ S.map Prod.fst) : Deeper S x src := by
  obtain ⟨Γ1, Γ2, he, hx1, hs⟩ := h
  have hdis : ∀ a, a ∈ P.map Prod.fst → a ∈ S.map Prod.fst → False := by
    unfold NDE at hnd; rw [List.map_append] at hnd
    exact fun a h1 h2 => (List.nodup_append.mp hnd).2.2 a h1 a h2 rfl
  rcases List.append_eq_append_iff.mp he.symm with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · subst h1
    have hp : x ∈ (Γ1 ++ a').map Prod.fst := by rw [List.map_append]; exact List.mem_append_left _ hx1
    exact (hdis x hp hx).elim
  · subst h1
    rw [List.map_append, List.mem_append] at hx1
    rcases hx1 with hp | hc
    · exact (hdis x hp hx).elim
    · exact ⟨c', Γ2, h2, hc, hs⟩


/-- **Leaving a scope keeps the relaxed invariant**: a surviving borrower borrows from a deeper
binding (`Deeper`), so from one that survives too. -/
theorem TInvB.pop {p : Program} {Γ Γ' : Env} {s0 s' : St} {L L0 : List HandleId} {K : Kills}
    (h0 : TInvB p Γ s0 L0) (h : TInvB p Γ' s' L) (hext : Ext K Γ Γ')
    (hfront : ∀ x vi b, (x, vi) ∈ pushed Γ Γ' → vi.role = .withOwner → s'.env.lookup x = some b →
      b.val = none) :
    TInvB p (restrict Γ Γ') { s' with env := kept s0.env s'.env } L := by
  have hnd' := h.nd
  have hm : All2 (RV K) Γ (restrict Γ Γ') := ext_restrict hext
  have hmn : (restrict Γ Γ').map Prod.fst = Γ.map Prod.fst := hm.rv_names
  have hlen0 : s0.env.length = Γ.length := by simpa using congrArg List.length h0.names
  have hlen' : s'.env.length = Γ'.length := by simpa using congrArg List.length h.names
  have hkn : (kept s0.env s'.env).map Prod.fst = (restrict Γ Γ').map Prod.fst := by
    unfold kept restrict; rw [hlen0, hlen']; exact names_drop h.names _
  have hnd : ND s'.env := by unfold ND; rw [h.names]; exact h.nd
  have hsplit : Γ' = pushed Γ Γ' ++ restrict Γ Γ' := (pushed_kept Γ Γ').symm
  have L1 : ∀ {x b}, (kept s0.env s'.env).lookup x = some b → s'.env.lookup x = some b := fun hb => by
    have := lookup_of_suffix (pre := pushed s0.env s'.env) (by rw [pushed_kept]; exact hnd) hb
    rwa [pushed_kept] at this
  have L5 : ∀ {x vi}, (restrict Γ Γ').lookup x = some vi → Γ'.lookup x = some vi := fun hb => by
    have := lookup_of_suffix (pre := pushed Γ Γ') (by
      unfold NDE at hnd'; rw [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ']; exact hnd') hb
    rwa [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ'] at this
  have LΓ : ∀ {x}, ((restrict Γ Γ').lookup x).isSome → (Γ.lookup x).isSome := fun hx =>
    isSome_iff_mem.mpr (hmn ▸ isSome_iff_mem.mp hx)
  have Lk : ∀ {x}, x ∈ Γ.map Prod.fst → (kept s0.env s'.env).lookup x = s'.env.lookup x := by
    intro x hx
    have hxk : x ∈ (kept s0.env s'.env).map Prod.fst := by rw [hkn, hmn]; exact hx
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hxk)
    rw [hc, L1 hc]
  refine ⟨hnd'.drop _, hkn, ?nores, ?bind, ?wf, ?own, ?outer, ?borrow, ?deep, h.ownInv⟩
  · cases hr : (restrict Γ Γ').lookup "result" with
    | none => rfl
    | some vi => have := L5 hr; rw [h.nores] at this; cases this
  · intro x vi b hl hb
    have hB := h.bind x vi b (L5 hl) (L1 hb)
    refine ⟨hB.wt, hB.live, fun hd v hv => ?_, hB.typed, hB.kept, hB.owner, hB.conf⟩
    refine ValTy.move (h.wf x vi (L5 hl)).posok (fun xs hxs c hc => ?_) (hB.valty hd v hv)
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (LΓ (by rw [hl]; rfl))
    obtain ⟨vi1, hl1, _, ht1, _⟩ := hm.rv_lookup hl0
    rw [hl] at hl1; cases hl1
    obtain ⟨vl, el, hxl, _⟩ := (h0.wf x vi0 hl0).posList xs (by rw [← ht1]; exact hxs)
    rw [Lk (mem_names_of_lookup hxl)]; exact hc
  · intro x vi hl
    have hW := h.wf x vi (L5 hl)
    refine ⟨hW.posok, fun xs hxs => ?_, hW.plain, hW.owner, fun xs vl hxs hxl => hW.posOwn xs vl hxs (L5 hxl)⟩
    obtain ⟨vi0, hl0⟩ := Option.isSome_iff_exists.mp (LΓ (by rw [hl]; rfl))
    obtain ⟨vi1, hl1, _, ht1, _⟩ := hm.rv_lookup hl0
    rw [hl] at hl1; cases hl1
    obtain ⟨vl, el, hxl, hel⟩ := (h0.wf x vi0 hl0).posList xs (by rw [← ht1]; exact hxs)
    obtain ⟨vl', hl', _, ht', _⟩ := hm.rv_lookup hxl
    exact ⟨vl', el, hl', by rw [ht', hel]⟩
  · have e1 : ownedOf Γ' s'.env = ownedOf (restrict Γ Γ') s'.env := by
      conv => lhs; rw [hsplit]
      rw [ownedOf_append, ownedOf_nil_of hfront, List.nil_append]
    have e2 : ownedOf (restrict Γ Γ') (kept s0.env s'.env) = ownedOf (restrict Γ Γ') s'.env :=
      ownedOf_congr fun x hx => Lk (hmn ▸ hx)
    show s'.live.Perm _
    rw [e2, ← e1]; exact h.own
  · intro x vi b v hl hr hno hc hb hv
    exact h.outer x vi b v (L5 hl) hr hno hc (L1 hb) hv
  · intro x vi src b v hl hr hd hb hv
    rcases h.borrow x vi src b v (L5 hl) hr hd (L1 hb) hv with hL | ⟨hdp, vs, bs, w, hls, hrs, hbs, hws, hsub⟩
    · exact .inl hL
    · have hdp' : Deeper (restrict Γ Γ') x src :=
        Deeper.suffix (P := pushed Γ Γ') (by rw [← hsplit]; exact hdp) (by rw [← hsplit]; exact hnd')
          (mem_names_of_lookup hl)
      have hsr : src ∈ (restrict Γ Γ').map Prod.fst := by
        obtain ⟨Γ1, Γ2, he, _, hs⟩ := hdp'
        rw [he, List.map_append]; exact List.mem_append_right _ hs
      obtain ⟨vs', hls'⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hsr)
      have := L5 hls'; rw [hls] at this; cases this
      exact .inr ⟨hdp', vs, bs, w, hls', hrs, by rw [Lk (hmn ▸ hsr)]; exact hbs, hws, hsub⟩
  · intro x vi src hl hr hd
    exact Deeper.suffix (P := pushed Γ Γ') (by rw [← hsplit]; exact h.deep x vi src (L5 hl) hr hd)
      (by rw [← hsplit]; exact hnd') (mem_names_of_lookup hl)


/-! ## Borrowers created by `Check` (stage C1, #520)

What the borrower-creating `decl` and the borrower `assign` (`declBorrow`, `assignBorrow`) need:
the value of `iterOf(src)` / `iterAdvance(y)` carries only handles of the operand variable's value
(`eval_iterVar_handles`), and `BorrowIn`, the `borrow` field of `TInvB` on its own, which a
`return` keeps for the frame without the returned handles (`OuterIn`) and which survives leaving a
scope (`BorrowIn.pop`). -/

/-- An iterator of, the next element of, or the advance of a variable carries only handles of the
variable's value (R-10-LOOP-4, R-15-WITH-17: the elements are borrowed in place). -/
theorem eval_iterVar_handles {cx : Ctx} {n : Nat} {op : Prim} {y : String} {s s' : St} {v : Val}
    (hop : op = .iterOf ∨ op = .iterNext ∨ op = .iterAdvance)
    (h : (ExceptT.run (evalExpr cx n (.prim op [.var y]))).run s = (.ok v, s')) :
    ∃ b w, s.env.lookup y = some b ∧ b.val = some w ∧ ∀ i ∈ v.handles, i ∈ w.handles := by
  cases n with
  | zero => rw [evalExpr] at h; cases h
  | succ m =>
      rw [evalExpr_prim (by rcases hop with rfl | rfl | rfl <;> decide)
        (by rcases hop with rfl | rfl | rfl <;> decide)] at h
      obtain ⟨vs, s3, hargs, hp⟩ := bind_ok h
      obtain ⟨va, rfl, _, _, s1, s2, he, hrun⟩ := one_arg hargs
      obtain ⟨b, hb, hbv⟩ := eval_var_lookup hrun
      rw [he] at hb
      exact ⟨b, va, hb, hbv, iterPrim_handles hop hp⟩

/-- Every live borrower of `Γ` holds what `BorrowOK` allows (`TInvB.borrow` with `L` given separately). -/
def BorrowIn (Γ : Env) (env : List (String × Binding)) (L : List HandleId) : Prop :=
  ∀ x vi src b v, Γ.lookup x = some vi → vi.role = .borrower src → vi.dead = false →
    env.lookup x = some b → b.val = some v → BorrowOK Γ env L x src v

/-- `BorrowIn` seen from outside a scope: a surviving borrower's source lies deeper, so survives. -/
theorem BorrowIn.pop {Γ Γ' : Env} {env0 env : List (String × Binding)} {L : List HandleId} {K : Kills}
    (h : BorrowIn Γ' env L) (hext : Ext K Γ Γ') (hnd : NDE Γ')
    (hn0 : env0.length = Γ.length) (hn : env.map Prod.fst = Γ'.map Prod.fst) :
    BorrowIn (restrict Γ Γ') (kept env0 env) L := by
  have hm : All2 (RV K) Γ (restrict Γ Γ') := ext_restrict hext
  have hmn : (restrict Γ Γ').map Prod.fst = Γ.map Prod.fst := hm.rv_names
  have hlen' : env.length = Γ'.length := by simpa using congrArg List.length hn
  have hkn : (kept env0 env).map Prod.fst = (restrict Γ Γ').map Prod.fst := by
    unfold kept restrict; rw [hn0, hlen']; exact names_drop hn _
  have hnde : ND env := by unfold ND; rw [hn]; exact hnd
  have hsplit : Γ' = pushed Γ Γ' ++ restrict Γ Γ' := (pushed_kept Γ Γ').symm
  have L1 : ∀ {x b}, (kept env0 env).lookup x = some b → env.lookup x = some b := fun hb => by
    have := lookup_of_suffix (pre := pushed env0 env) (by rw [pushed_kept]; exact hnde) hb
    rwa [pushed_kept] at this
  have L5 : ∀ {x vi}, (restrict Γ Γ').lookup x = some vi → Γ'.lookup x = some vi := fun hb => by
    have := lookup_of_suffix (pre := pushed Γ Γ') (by
      unfold NDE at hnd; rw [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ']; exact hnd) hb
    rwa [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ'] at this
  have Lk : ∀ {x}, x ∈ Γ.map Prod.fst → (kept env0 env).lookup x = env.lookup x := by
    intro x hx
    have hxk : x ∈ (kept env0 env).map Prod.fst := by rw [hkn, hmn]; exact hx
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hxk)
    rw [hc, L1 hc]
  intro x vi src b v hl hr hd hb hv
  rcases h x vi src b v (L5 hl) hr hd (L1 hb) hv with hL | ⟨hdp, vs, bs, w, hls, hrs, hbs, hws, hsub⟩
  · exact .inl hL
  · have hdp' : Deeper (restrict Γ Γ') x src :=
      Deeper.suffix (P := pushed Γ Γ') (by rw [← hsplit]; exact hdp) (by rw [← hsplit]; exact hnd)
        (mem_names_of_lookup hl)
    have hsr : src ∈ (restrict Γ Γ').map Prod.fst := by
      obtain ⟨Γ1, Γ2, he, _, hs⟩ := hdp'
      rw [he, List.map_append]; exact List.mem_append_right _ hs
    obtain ⟨vs', hls'⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hsr)
    have := L5 hls'; rw [hls] at this; cases this
    exact .inr ⟨hdp', vs, bs, w, hls', hrs, by rw [Lk (hmn ▸ hsr)]; exact hbs, hws, hsub⟩

/-- A source that is killed (released or moved) with no live borrower leaves every live borrow intact. -/
theorem BorrowIn.kill {Γ : Env} {env : List (String × Binding)} {L : List HandleId} {h : String}
    {f : Binding → Binding} (hB : BorrowIn Γ env L) (hnd : NDE Γ) (hlent : Env.lentFrom Γ h = false) :
    BorrowIn (Γ.modify h fun vi => { vi with dead := true }) (updateEnv h f env) L := by
  intro x vi src b v hl hr hd hb hv
  have hn : (Γ.modify h fun vi => { vi with dead := true }).map Prod.fst = Γ.map Prod.fst :=
    (same_modify Γ h (f := fun vi => { vi with dead := true }) fun _ => ⟨rfl, rfl⟩).same_names
  rw [lookup_modify] at hl
  have hxh : x ≠ h := by
    intro e; subst e; rw [if_pos rfl] at hl
    obtain ⟨w0, _, hw0⟩ := Option.map_eq_some_iff.mp hl
    rw [← hw0] at hd; cases hd
  rw [if_neg hxh] at hl
  rw [lookup_update_ne hxh] at hb
  have hsh : src ≠ h := by
    intro e; subst e; rw [Env.lentFrom_dead hlent hl hr] at hd; cases hd
  refine (hB x vi src b v hl hr hd hb hv).mono hn (fun vs hls hrs => ⟨vs, ?_, hrs⟩)
    (fun _ _ _ => by rw [lookup_update_ne hsh]) fun _ h => h
  rw [lookup_modify, if_neg hsh, hls]


/-- Dropping handles counted outside the frame once they are released (`TInv.dropOuters`). -/
theorem TInvB.dropOuters {p : Program} {Γ : Env} {s s' : St} {L H : List HandleId}
    (h : TInvB p Γ s (H ++ L)) (he : s'.env = s.env) (hl : s.live.Perm (H ++ s'.live)) (ho : OwnInv s')
    (hout : ∀ x vi b v, Γ.lookup x = some vi → vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
      (vi.dead = false ∨ vi.role ≠ .readOnly) → s.env.lookup x = some b → b.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hbor : ∀ x vi src b v, Γ.lookup x = some vi → vi.role = .borrower src → vi.dead = false →
      s.env.lookup x = some b → b.val = some v → BorrowOK Γ s.env L x src v) : TInvB p Γ s' L where
  nd := h.nd
  names := he ▸ h.names
  nores := h.nores
  bind x vi b hx hb := by rw [he] at hb ⊢; exact h.bind x vi b hx hb
  wf := h.wf
  own := by
    rw [he]
    have h1 : (H ++ s'.live).Perm (H ++ (ownedOf Γ s.env ++ L)) := by
      refine hl.symm.trans (h.own.trans ?_)
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right L
    exact (List.perm_append_left_iff H).mp h1
  outer x vi b j hx hr hno hc hb hv i hi := hout x vi b j hx hr hno hc (he ▸ hb) hv i hi
  borrow x vi src b v hx hr hd hb hv := by rw [he]; exact hbor x vi src b v hx hr hd (he ▸ hb) hv
  deep := h.deep
  ownInv := ho

/-! ## The invariant of the T1 statement proof

`TInvN` is `TInvB` under the name the T1 case modules use, with the builder API of `TInv`. A binding
may be a borrower (`Check`'s `declBorrow`), so `Env.lentFrom Γ h = false`, the premise of
`TInvN.kill`/`release`/`moveOut`, comes from `Check`'s rejections (R-15-WITH-17); a pushed borrower
satisfies `BorrowOK` (`TInvN.pushB`); an advanced one keeps it (`TInvN.updateB`). -/

structure TInvN (p : Program) (Γ : Env) (s : St) (L : List HandleId) : Prop extends TInvB p Γ s L

theorem TInvN.inEnv {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInvN p Γ s L) {x : String}
    {vi : VarInfo} (hl : Γ.lookup x = some vi) : ∃ b, s.env.lookup x = some b :=
  Option.isSome_iff_exists.mp (lookup_isSome_of_names h.names (by rw [hl]; rfl))

theorem TInvN.envNone {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInvN p Γ s L) {x : String}
    (hx : Γ.lookup x = none) : s.env.lookup x = none := by
  cases he : s.env.lookup x with
  | none => rfl
  | some b =>
      have := lookup_isSome_of_names h.names.symm (by rw [he]; rfl)
      rw [hx] at this; cases this

theorem TInvN.ndEnv {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInvN p Γ s L) : ND s.env := by
  unfold ND; rw [h.names]; exact h.nd

theorem TInvN.einv {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInvN p Γ s L) : EInv1 p Γ s :=
  h.toTInvB.einv

theorem TInvN.step {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} (h : TInvN p Γ s L)
    (he : s'.env = s.env) (hl : s'.live.Perm s.live) (ho : OwnInv s') : TInvN p Γ s' L :=
  ⟨h.toTInvB.step he hl ho⟩

theorem TInvN.permL {p : Program} {Γ : Env} {s : St} {L L' : List HandleId} (h : TInvN p Γ s L)
    (hp : L.Perm L') : TInvN p Γ s L' := ⟨h.toTInvB.permL hp⟩

theorem TInvN.weaken {p : Program} {Γ Γ' : Env} {s : St} {L : List HandleId} (h : TInvN p Γ s L)
    (hw : All2 WRel Γ Γ') : TInvN p Γ' s L := ⟨h.toTInvB.weaken hw⟩

theorem TInvN.markDead {p : Program} {Γ : Env} {s : St} {K : List HandleId} (h : TInvN p Γ s K) {L : List String}
    (hL : ∀ x ∈ L, ∀ vi, Γ.lookup x = some vi → vi.role ≠ .withOwner) : TInvN p (markDead Γ L) s K :=
  ⟨h.toTInvB.markDead hL⟩

theorem TInvN.killPositions {p : Program} {Γ : Env} {s : St} {K : List HandleId} (h : TInvN p Γ s K)
    (L : List String) : TInvN p (killPositions Γ L) s K :=
  h.weaken (wrel_killPositions h.nd fun x vi hl hr => (h.wf x vi hl).owner hr)

theorem TInvN.kill {p : Program} {Γ : Env} {s s' : St} {L L' : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} (hT : TInvN p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ h = false) (hb : s.env.lookup h = some b)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env)
    (hown' : s'.live.Perm (ownedOf Γ (updateEnv h (fun b => { b with val := none }) s.env) ++ L'))
    (hLL : ∀ j ∈ L, j ∈ L')
    (ho : OwnInv s') : TInvN p (Γ.modify h fun vi => { vi with dead := true }) s' L' :=
  ⟨hT.toTInvB.kill hl hr hlent hb he hown' hLL ho⟩

theorem TInvN.release {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} {w : Val} (hT : TInvN p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ h = false) (hb : s.env.lookup h = some b) (hv : b.val = some w)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env) (hlive : s.live.Perm (w.handles ++ s'.live))
    (ho : OwnInv s') : TInvN p (Γ.modify h fun vi => { vi with dead := true }) s' L :=
  ⟨hT.toTInvB.release hl hr hlent hb hv he hlive ho⟩

theorem TInvN.moveOut {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} {w : Val} (hT : TInvN p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hlent : Env.lentFrom Γ h = false) (hb : s.env.lookup h = some b) (hv : b.val = some w)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') : TInvN p (Γ.modify h fun vi => { vi with dead := true }) s' (w.handles ++ L) :=
  ⟨hT.toTInvB.moveOut hl hr hlent hb hv he hlive ho⟩

theorem TInvN.update {p : Program} {Γ Γ' : Env} {s s' : St} {L : List HandleId} {x : String} {vi : VarInfo}
    {b : Binding} {o : Option Val}
    (h : TInvN p Γ s L) (hl : Γ.lookup x = some vi) (hpl : vi.role = .plain) (hb : s.env.lookup x = some b)
    (he : s'.env = updateEnv x (fun b => { b with val := o }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') (hwt : ∀ v, o = some v → WT p vi.ty v) (hsh : All2 SameShape Γ Γ')
    (hrel : ∀ y vi' vi0, Γ'.lookup y = some vi' → Γ.lookup y = some vi0 →
      (vi0.role = .withOwner → vi'.dead = vi0.dead) ∧
      (y ≠ x → vi'.dead = false → vi0.dead = false) ∧
      (y ≠ x → vi'.dead = false → vi0.ty.positionList? = some x →
        ∃ vs vs', b.val = some (.list vs) ∧ o = some (.list vs') ∧ vs'.length = vs.length) ∧
      (y = x → vi'.dead = false → ∃ v, o = some v ∧ ValTy s'.env vi.ty v)) :
    TInvN p Γ' s' L :=
  ⟨h.toTInvB.update hl hpl hb he hlive ho hwt hsh hrel⟩

/-- Rebinding a borrower iterator to an advance of a borrower of the same source (`assignBorrow`). -/
theorem TInvN.updateB {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {x src : String} {vi : VarInfo}
    {b : Binding} {o : Option Val}
    (h : TInvN p Γ s L) (hl : Γ.lookup x = some vi) (hbr : vi.role = .borrower src) (hb : s.env.lookup x = some b)
    (he : s'.env = updateEnv x (fun b => { b with val := o }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') (hB' : BindOK p s'.env vi { b with val := o })
    (hpos : ∀ y vi0, y ≠ x → Γ.lookup y = some vi0 → vi0.dead = false → vi0.ty.positionList? = some x →
        ∃ vs vs', b.val = some (.list vs) ∧ o = some (.list vs') ∧ vs'.length = vs.length)
    (hbor : vi.dead = false → ∀ v, o = some v → BorrowOK Γ s'.env L x src v) :
    TInvN p Γ s' L :=
  ⟨h.toTInvB.updateB hl hbr hb he hlive ho hB' hpos hbor⟩

/-- Declaring a fresh binding that is not a borrower, with the frame's outer handles given for `L`. -/
theorem TInvN.push' {p : Program} {Γ : Env} {s s' : St} {L0 L : List HandleId} {x : String} {vi : VarInfo}
    {b : Binding} (h : TInvN p Γ s L0) (hx : Γ.lookup x = none) (hres : x ≠ "result")
    (he : s'.env = (x, b) :: s.env) (hB : BindOK p s'.env vi b) (hW : WFVar ((x, vi) :: Γ) vi)
    (hown : s'.live.Perm (ownedOf ((x, vi) :: Γ) s'.env ++ L))
    (hout : vi.role ≠ .withOwner → (vi.dead = false ∨ vi.role ≠ .readOnly) → ∀ v, b.val = some v →
      ∀ i ∈ v.handles, i ∈ L)
    (houtΓ : ∀ y w c v, Γ.lookup y = some w → w.role ≠ .withOwner → (∀ src, w.role ≠ .borrower src) →
      (w.dead = false ∨ w.role ≠ .readOnly) → s.env.lookup y = some c → c.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hborΓ : ∀ y w src c v, Γ.lookup y = some w → w.role = .borrower src → w.dead = false →
      s.env.lookup y = some c → c.val = some v → BorrowOK Γ s.env L y src v) (ho : OwnInv s')
    (hnb : ∀ src, vi.role ≠ .borrower src := by intro _ h; cases h) :
    TInvN p ((x, vi) :: Γ) s' L :=
  ⟨h.toTInvB.push' hx hres he hB hW hown (fun h1 _ h2 => hout h1 h2)
      (fun src hr => absurd hr (hnb src)) (fun src hr => absurd hr (hnb src)) houtΓ hborΓ ho⟩

theorem TInvN.push {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {x : String} {vi : VarInfo}
    {b : Binding} (h : TInvN p Γ s L) (hx : Γ.lookup x = none) (hres : x ≠ "result")
    (he : s'.env = (x, b) :: s.env) (hB : BindOK p s'.env vi b) (hW : WFVar ((x, vi) :: Γ) vi)
    (hown : s'.live.Perm (ownedOf ((x, vi) :: Γ) s'.env ++ L))
    (hout : vi.role ≠ .withOwner → (vi.dead = false ∨ vi.role ≠ .readOnly) → ∀ v, b.val = some v →
      ∀ i ∈ v.handles, i ∈ L) (ho : OwnInv s') (hnb : ∀ src, vi.role ≠ .borrower src := by intro _ h; cases h) :
    TInvN p ((x, vi) :: Γ) s' L :=
  h.push' hx hres he hB hW hown hout h.outer h.borrow ho hnb

/-- **Declaring a borrower** of a source in scope: its handles satisfy `BorrowOK`. -/
theorem TInvN.pushB {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {x src : String} {vi : VarInfo}
    {b : Binding} (h : TInvN p Γ s L) (hx : Γ.lookup x = none) (hres : x ≠ "result")
    (he : s'.env = (x, b) :: s.env) (hB : BindOK p s'.env vi b) (hW : WFVar ((x, vi) :: Γ) vi)
    (hown : s'.live.Perm (ownedOf ((x, vi) :: Γ) s'.env ++ L)) (hr : vi.role = .borrower src)
    (hsrc : src ∈ Γ.map Prod.fst)
    (hbor : vi.dead = false → ∀ v, b.val = some v → BorrowOK ((x, vi) :: Γ) s'.env L x src v) (ho : OwnInv s') :
    TInvN p ((x, vi) :: Γ) s' L :=
  ⟨h.toTInvB.push hx hres he hB hW hown (fun _ hno => absurd hr (hno src))
      (fun src' hr' hd v hv => by rw [hr] at hr'; cases hr'; exact hbor hd v hv)
      (fun src' hr' _ => by rw [hr] at hr'; cases hr'; exact hsrc) ho⟩

theorem TInvN.pop {p : Program} {Γ Γ' : Env} {s0 s' : St} {L L0 : List HandleId} {K : Kills}
    (h0 : TInvN p Γ s0 L0) (h : TInvN p Γ' s' L) (hext : Ext K Γ Γ')
    (hfront : ∀ x vi b, (x, vi) ∈ pushed Γ Γ' → vi.role = .withOwner → s'.env.lookup x = some b →
      b.val = none) :
    TInvN p (restrict Γ Γ') { s' with env := kept s0.env s'.env } L :=
  ⟨h0.toTInvB.pop h.toTInvB hext hfront⟩

/-- `TInv.dropOuters` for `TInvN`: the non-borrowers' handles and the borrows lie in `L`. -/
theorem TInvN.dropOuters {p : Program} {Γ : Env} {s s' : St} {L H : List HandleId}
    (h : TInvN p Γ s (H ++ L)) (he : s'.env = s.env) (hl : s.live.Perm (H ++ s'.live)) (ho : OwnInv s')
    (hout : ∀ x vi b v, Γ.lookup x = some vi → vi.role ≠ .withOwner → (∀ src, vi.role ≠ .borrower src) →
      (vi.dead = false ∨ vi.role ≠ .readOnly) → s.env.lookup x = some b → b.val = some v → ∀ i ∈ v.handles, i ∈ L)
    (hbor : BorrowIn Γ s.env L) : TInvN p Γ s' L :=
  ⟨h.toTInvB.dropOuters he hl ho hout hbor⟩

end Core
