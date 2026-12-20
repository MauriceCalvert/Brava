/-
Featherweight Brava — the statement invariant of T1 and T2.

`TInv p Γ s L`: the runtime frame `s.env`, with `Check`'s environment `Γ` describing it binding for
binding (same names, in the same order), and the owner table:

* every value has its binding's type's shape; a live binding has a value, valid for its positions;
  an assignable or owning binding is typed with `Check`'s type; read-only and borrowed bindings
  never lose their value; an owner is dead exactly when its handle is gone;
* `live` is the handles the frame's live owners hold, then `L`, the handles owned outside the frame
  (a permutation); every other handle in the frame is in `L` (borrowed).

`L` is fixed for a frame. It is what makes T2 hold: when a call returns, its frame has released
every handle it created, except a returned one.
-/
import Featherweight.T1ExprProof

namespace Core

open Core.Proof

/-! ## Definitions -/

/-- The handles an owner of a frame holds: every handle inside its value (a handle, or a
`Releasable` record or collection), in field and element order. -/
def ownerItem (env : List (String × Binding)) (q : String × VarInfo) : List HandleId :=
  if q.2.role = .withOwner then
    match env.lookup q.1 with
    | some ⟨_, some v⟩ => v.handles
    | _ => []
  else []

/-- The handles the owners of a frame hold, in `Γ`'s order. -/
def ownedOf (Γ : Env) (env : List (String × Binding)) : List HandleId := Γ.flatMap (ownerItem env)

/-- One binding of the frame, as `Check` sees it. -/
structure BindOK (p : Program) (env : List (String × Binding)) (vi : VarInfo) (b : Binding) : Prop where
  wt : vi.dead = false ∨ vi.role ≠ .readOnly → ∀ v, b.val = some v → WT p vi.ty v
  live : vi.dead = false → b.val.isSome
  valty : vi.dead = false → ∀ v, b.val = some v → ValTy env vi.ty v
  typed : vi.typedB = true → b.ty = some vi.ty
  kept : vi.role = .readOnly ∨ vi.role = .borrowed → b.val.isSome
  owner : vi.role = .withOwner → (vi.dead = true ↔ b.val = none)
  /-- An owner's value was bound to its type by `with` (it is returned unchanged by `conform`). -/
  conf : vi.role = .withOwner → ∀ v, b.val = some v → Conformed vi.ty v

/-- What `Check` guarantees of a binding's type. -/
structure WFVar (Γ : Env) (vi : VarInfo) : Prop where
  posok : vi.ty.positionOk = true
  posList : ∀ xs, vi.ty.positionList? = some xs → ∃ vl el, Γ.lookup xs = some vl ∧ vl.ty = .list el
  plain : vi.role = .plain → vi.ty.hasHandle = false
  owner : vi.role = .withOwner → vi.ty.hasHandle = true ∧ vi.ty.hasPosition = false
  /-- A position's list is not an owner (`checkPositionTy`). -/
  posOwn : ∀ xs vl, vi.ty.positionList? = some xs → Γ.lookup xs = some vl → vl.role ≠ .withOwner

/-- **The statement invariant.** -/
structure TInv (p : Program) (Γ : Env) (s : St) (L : List HandleId) : Prop where
  nd : NDE Γ
  names : s.env.map Prod.fst = Γ.map Prod.fst
  nores : Γ.lookup "result" = none
  bind : ∀ x vi b, Γ.lookup x = some vi → s.env.lookup x = some b → BindOK p s.env vi b
  wf : ∀ x vi, Γ.lookup x = some vi → WFVar Γ vi
  own : s.live.Perm (ownedOf Γ s.env ++ L)
  outer : ∀ x vi b v, Γ.lookup x = some vi → vi.role ≠ .withOwner → (vi.dead = false ∨ vi.role ≠ .readOnly) →
    s.env.lookup x = some b → b.val = some v → ∀ i ∈ v.handles, i ∈ L
  ownInv : OwnInv s

/-! ## Basic facts -/

theorem lookup_isSome_of_names {β γ : Type} {l : List (String × β)} {m : List (String × γ)} {x : String}
    (h : l.map Prod.fst = m.map Prod.fst) (hx : (m.lookup x).isSome) : (l.lookup x).isSome :=
  isSome_iff_mem.mpr (h ▸ isSome_iff_mem.mp hx)

theorem TInv.inEnv {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInv p Γ s L) {x : String}
    {vi : VarInfo} (hl : Γ.lookup x = some vi) : ∃ b, s.env.lookup x = some b :=
  Option.isSome_iff_exists.mp (lookup_isSome_of_names h.names (by rw [hl]; rfl))

theorem TInv.envNone {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInv p Γ s L) {x : String}
    (hx : Γ.lookup x = none) : s.env.lookup x = none := by
  cases he : s.env.lookup x with
  | none => rfl
  | some b =>
      have := lookup_isSome_of_names h.names.symm (by rw [he]; rfl)
      rw [hx] at this; cases this

theorem TInv.ndEnv {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInv p Γ s L) : ND s.env := by
  unfold ND; rw [h.names]; exact h.nd

theorem mem_ownedOf {Γ : Env} {env : List (String × Binding)} {x : String} {vi : VarInfo} {b : Binding}
    {v : Val} {i : HandleId} (hl : Γ.lookup x = some vi) (hr : vi.role = .withOwner) (hb : env.lookup x = some b)
    (hv : b.val = some v) (hi : i ∈ v.handles) : i ∈ ownedOf Γ env := by
  unfold ownedOf
  refine List.mem_flatMap.mpr ⟨(x, vi), List.lookup_mem' hl, ?_⟩
  obtain ⟨bt, bv⟩ := b
  simp only at hv
  subst hv
  simp [ownerItem, hr, hb, hi]

theorem TInv.einv {p : Program} {Γ : Env} {s : St} {L : List HandleId} (h : TInv p Γ s L) : EInv1 p Γ s where
  live x vi hl hd := by
    obtain ⟨b, hb⟩ := h.inEnv hl
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h.bind x vi b hl hb).live hd)
    exact ⟨b, v, hb, hv⟩
  wt x vi b v hl hd hb hv := (h.bind x vi b hl hb).wt (.inl hd) v hv
  valty x vi b v hl hd hb hv := (h.bind x vi b hl hb).valty hd v hv
  hlive x vi b v hl hd hb hv i hi := by
    by_cases hr : vi.role = .withOwner
    · exact h.own.mem_iff.mpr (List.mem_append_left _ (mem_ownedOf hl hr hb hv hi))
    · exact h.own.mem_iff.mpr (List.mem_append_right _ (h.outer x vi b v hl hr (.inl hd) hb hv i hi))
  own := h.ownInv

/-- A step that keeps the frame and the owner table (up to order). -/
theorem TInv.step {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} (h : TInv p Γ s L)
    (he : s'.env = s.env) (hl : s'.live.Perm s.live) (ho : OwnInv s') : TInv p Γ s' L where
  nd := h.nd
  names := he ▸ h.names
  nores := h.nores
  bind x vi b hx hb := by rw [he] at hb ⊢; exact h.bind x vi b hx hb
  wf := h.wf
  own := by rw [he]; exact hl.trans h.own
  outer x vi b v hx hr hc hb hv := h.outer x vi b v hx hr hc (he ▸ hb) hv
  ownInv := ho

/-! ## Weakening `Check`'s view -/

/-- `Check`'s view of one binding, later on one path: the same name, type and role, at least as
dead, and an owner exactly as dead. -/
def WRel (p q : String × VarInfo) : Prop :=
  q.1 = p.1 ∧ q.2.ty = p.2.ty ∧ q.2.role = p.2.role ∧ (q.2.dead = false → p.2.dead = false) ∧
    (p.2.role = .withOwner → q.2.dead = p.2.dead)

theorem WRel.refl (p : String × VarInfo) : WRel p p := ⟨rfl, rfl, rfl, fun h => h, fun _ => rfl⟩

theorem All2.wrel_names : ∀ {Γ Γ' : Env}, All2 WRel Γ Γ' → Γ'.map Prod.fst = Γ.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons r rs => by simp [r.1, All2.wrel_names rs]

theorem All2.wrel_lookup : ∀ {Γ Γ' : Env}, All2 WRel Γ Γ' → ∀ {x : String} {vi' : VarInfo},
    Γ'.lookup x = some vi' → ∃ vi, Γ.lookup x = some vi ∧ WRel (x, vi) (x, vi')
  | _, _, .nil, _, _, h => by simp at h
  | (y, a) :: _, (y', a') :: _, .cons hr rs, x, vi', h => by
      have hn : y = y' := hr.1.symm
      subst hn
      by_cases hxy : x = y
      · subst hxy; simp at h; subst h; exact ⟨a, by simp, hr⟩
      · rw [lookup_cons_ne hxy] at h ⊢; exact All2.wrel_lookup rs h

theorem ownedOf_wrel {env : List (String × Binding)} :
    ∀ {Γ Γ' : Env}, All2 WRel Γ Γ' → ownedOf Γ' env = ownedOf Γ env
  | _, _, .nil => rfl
  | (y, a) :: _, (y', a') :: _, .cons hr rs => by
      obtain ⟨hn, _, hro, _, _⟩ := hr
      simp only at hn hro
      have hi : ownerItem env (y', a') = ownerItem env (y, a) := by
        unfold ownerItem; simp only [hro, hn]
      have ih := ownedOf_wrel (env := env) rs
      unfold ownedOf at ih ⊢
      simp only [List.flatMap_cons, hi, ih]

/-- **Weakening `Check`'s view keeps the invariant**: more bindings dead, owners unchanged. -/
theorem TInv.weaken {p : Program} {Γ Γ' : Env} {s : St} {L : List HandleId} (h : TInv p Γ s L)
    (hw : All2 WRel Γ Γ') : TInv p Γ' s L where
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
      have hm : xs ∈ Γ'.map Prod.fst := hw.wrel_names ▸ mem_names_of_lookup hxl
      obtain ⟨vl', hvl'⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hm)
      obtain ⟨vl0, hl0, _, ht0, _⟩ := hw.wrel_lookup hvl'
      rw [hxl] at hl0; cases hl0
      exact ⟨vl', el, hvl', by simp only at ht0; rw [ht0, hel]⟩
    · obtain ⟨vl0, hl0, _, _, hr0, _⟩ := hw.wrel_lookup hxl
      simp only at hr0
      rw [hr0]; exact hW.posOwn xs vl0 (ht ▸ hxs) hl0
  own := by rw [ownedOf_wrel hw]; exact h.own
  outer x vi' b v hx hr hc hb hv := by
    obtain ⟨vi, hl, _, _, hro, hd, _⟩ := hw.wrel_lookup hx
    simp only at hro hd
    exact h.outer x vi b v hl (hro ▸ hr) (hc.imp hd fun h' e => h' (hro.trans e)) hb hv
  ownInv := h.ownInv

/-! ## Marking dead -/

theorem wrel_markDead {Γ : Env} {L : List String} (hL : ∀ x ∈ L, ∀ vi, Γ.lookup x = some vi → vi.role ≠ .withOwner)
    (hnd : NDE Γ) : All2 WRel Γ (markDead Γ L) := by
  unfold markDead
  induction Γ with
  | nil => exact .nil
  | cons q Γ ih =>
      obtain ⟨y, vi⟩ := q
      simp only [List.map_cons]
      have hnd' : NDE Γ := (List.nodup_cons.mp hnd).2
      refine .cons ?_ (ih (fun x hx vi' hl => ?_) hnd')
      · split
        · rename_i hy
          refine ⟨rfl, rfl, rfl, fun h => by simp at h, fun hr => absurd hr ?_⟩
          exact hL y (by simpa using hy) vi (by simp)
        · exact WRel.refl _
      · have hxy : x ≠ y := by
          intro e; subst e
          exact (List.nodup_cons.mp hnd).1 (mem_names_of_lookup hl)
        exact hL x hx vi' (by rw [lookup_cons_ne hxy]; exact hl)

theorem positionList_none {t : Ty} (h : t.hasPosition = false) : t.positionList? = none := by
  unfold Ty.positionList?; split <;> simp_all [Ty.hasPosition]

/-- Killing positions never touches an owner (an owner's type mentions no position). -/
theorem wrel_killPositions {Γ : Env} {L : List String} (hnd : NDE Γ)
    (hwf : ∀ x vi, Γ.lookup x = some vi → vi.role = .withOwner → vi.ty.hasHandle = true ∧ vi.ty.hasPosition = false) :
    All2 WRel Γ (killPositions Γ L) := by
  unfold killPositions
  refine wrel_markDead (fun x hx vi hl hr => ?_) hnd
  have hnm := positionList_none (hwf x vi hl hr).2
  obtain ⟨xs, _, hy⟩ := List.mem_flatMap.mp hx
  unfold positionsOf at hy
  obtain ⟨⟨z, vz⟩, hz, he⟩ := List.mem_filterMap.mp hy
  by_cases hp : (vz.ty.positionList? == some xs) = true
  · simp only [hp, ↓reduceIte, Option.some.injEq] at he
    subst he
    have := hnd.eq_of_mem (List.lookup_mem' hl) hz
    subst this
    rw [hnm] at hp; simp at hp
  · simp [hp] at he

theorem TInv.markDead {p : Program} {Γ : Env} {s : St} {K : List HandleId} (h : TInv p Γ s K) {L : List String}
    (hL : ∀ x ∈ L, ∀ vi, Γ.lookup x = some vi → vi.role ≠ .withOwner) : TInv p (markDead Γ L) s K :=
  h.weaken (wrel_markDead hL h.nd)

theorem TInv.killPositions {p : Program} {Γ : Env} {s : St} {K : List HandleId} (h : TInv p Γ s K)
    (L : List String) : TInv p (killPositions Γ L) s K :=
  h.weaken (wrel_killPositions h.nd fun x vi hl hr => (h.wf x vi hl).owner hr)

/-! ## The owned handles depend only on the owners' bindings -/

theorem ownedOf_congr {env1 env2 : List (String × Binding)} :
    ∀ {Γ : Env}, (∀ x ∈ Γ.map Prod.fst, env1.lookup x = env2.lookup x) → ownedOf Γ env1 = ownedOf Γ env2
  | [], _ => rfl
  | (y, a) :: Γ, h => by
      have hy := h y (by simp)
      have ih := ownedOf_congr (Γ := Γ) fun x hx => h x (by simp [hx])
      have hi : ownerItem env1 (y, a) = ownerItem env2 (y, a) := by unfold ownerItem; simp only [hy]
      unfold ownedOf at ih ⊢
      simp only [List.flatMap_cons, hi, ih]

theorem ownedOf_append (Γ1 Γ2 : Env) (env : List (String × Binding)) :
    ownedOf (Γ1 ++ Γ2) env = ownedOf Γ1 env ++ ownedOf Γ2 env := by
  unfold ownedOf; exact List.flatMap_append

theorem ownedOf_nil_of {Γ : Env} {env : List (String × Binding)}
    (h : ∀ x vi b, (x, vi) ∈ Γ → vi.role = .withOwner → env.lookup x = some b → b.val = none) :
    ownedOf Γ env = [] := by
  unfold ownedOf
  refine List.flatMap_eq_nil_iff.mpr fun q hq => ?_
  obtain ⟨x, vi⟩ := q
  unfold ownerItem
  split
  · rename_i hr
    split
    · rename_i bt v hb
      have := h x vi _ hq hr hb
      simp at this
    · rfl
  · rfl

theorem names_drop {β γ : Type} {l : List (String × β)} {m : List (String × γ)} (h : l.map Prod.fst = m.map Prod.fst)
    (k : Nat) : (l.drop k).map Prod.fst = (m.drop k).map Prod.fst := by
  rw [List.map_drop, List.map_drop, h]

/-! ## Leaving a scope -/

/-- **Leaving a scope keeps the invariant**: the outer bindings, with `Check`'s view restricted to
them, once the scope's owners have released their handles. -/
theorem TInv.pop {p : Program} {Γ Γ' : Env} {s0 s' : St} {L L0 : List HandleId} {K : Kills}
    (h0 : TInv p Γ s0 L0) (h : TInv p Γ' s' L) (hext : Ext K Γ Γ')
    (hfront : ∀ x vi b, (x, vi) ∈ pushed Γ Γ' → vi.role = .withOwner → s'.env.lookup x = some b →
      b.val = none) :
    TInv p (restrict Γ Γ') { s' with env := kept s0.env s'.env } L := by
  have hnd' := h.nd
  have hm : All2 (RV K) Γ (restrict Γ Γ') := ext_restrict hext
  have hmn : (restrict Γ Γ').map Prod.fst = Γ.map Prod.fst := hm.rv_names
  have hlen0 : s0.env.length = Γ.length := by simpa using congrArg List.length h0.names
  have hlen' : s'.env.length = Γ'.length := by simpa using congrArg List.length h.names
  have hkn : (kept s0.env s'.env).map Prod.fst = (restrict Γ Γ').map Prod.fst := by
    unfold kept restrict; rw [hlen0, hlen']; exact names_drop h.names _
  have hnd : ND s'.env := h.ndEnv
  have L1 : ∀ {x b}, (kept s0.env s'.env).lookup x = some b → s'.env.lookup x = some b := fun hb => by
    have := lookup_of_suffix (pre := pushed s0.env s'.env) (by rw [pushed_kept]; exact hnd) hb
    rwa [pushed_kept] at this
  have L5 : ∀ {x vi}, (restrict Γ Γ').lookup x = some vi → Γ'.lookup x = some vi := fun hb => by
    have := lookup_of_suffix (pre := pushed Γ Γ') (by
      unfold NDE at hnd'; rw [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ']; exact hnd') hb
    rwa [show pushed Γ Γ' ++ restrict Γ Γ' = Γ' from pushed_kept Γ Γ'] at this
  have LΓ : ∀ {x}, ((restrict Γ Γ').lookup x).isSome → (Γ.lookup x).isSome := fun hx =>
    isSome_iff_mem.mpr (hmn ▸ isSome_iff_mem.mp hx)
  -- a name of the outer frame is found in the popped frame as in the whole one
  have Lk : ∀ {x}, x ∈ Γ.map Prod.fst → (kept s0.env s'.env).lookup x = s'.env.lookup x := by
    intro x hx
    have hxk : x ∈ (kept s0.env s'.env).map Prod.fst := by rw [hkn, hmn]; exact hx
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (isSome_iff_mem.mpr hxk)
    rw [hc, L1 hc]
  refine ⟨hnd'.drop _, hkn, ?nores, ?bind, ?wf, ?own, ?outer, h.ownInv⟩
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
  · have hsplit : Γ' = pushed Γ Γ' ++ restrict Γ Γ' := (pushed_kept Γ Γ').symm
    have e1 : ownedOf Γ' s'.env = ownedOf (restrict Γ Γ') s'.env := by
      conv => lhs; rw [hsplit]
      rw [ownedOf_append, ownedOf_nil_of hfront, List.nil_append]
    have e2 : ownedOf (restrict Γ Γ') (kept s0.env s'.env) = ownedOf (restrict Γ Γ') s'.env :=
      ownedOf_congr fun x hx => Lk (hmn ▸ hx)
    show s'.live.Perm _
    rw [e2, ← e1]; exact h.own
  · intro x vi b v hl hr hc hb hv
    exact h.outer x vi b v (L5 hl) hr hc (L1 hb) hv

/-! ## Declaring a binding -/

theorem ownedOf_push {Γ : Env} {env : List (String × Binding)} {x : String} {vi : VarInfo} {b : Binding}
    (hx : Γ.lookup x = none) :
    ownedOf ((x, vi) :: Γ) ((x, b) :: env) = ownerItem ((x, b) :: env) (x, vi) ++ ownedOf Γ env := by
  have hc : ownedOf Γ ((x, b) :: env) = ownedOf Γ env := ownedOf_congr fun y hy => by
    have : y ≠ x := fun e => by
      subst e; have := isSome_iff_mem.mpr hy; rw [hx] at this; cases this
    exact lookup_cons_ne this
  unfold ownedOf at hc ⊢
  rw [List.flatMap_cons, hc]

/-- **Declaring a fresh binding keeps the invariant.** -/
theorem TInv.push' {p : Program} {Γ : Env} {s s' : St} {L0 L : List HandleId} {x : String} {vi : VarInfo}
    {b : Binding} (h : TInv p Γ s L0) (hx : Γ.lookup x = none) (hres : x ≠ "result")
    (he : s'.env = (x, b) :: s.env) (hB : BindOK p s'.env vi b) (hW : WFVar ((x, vi) :: Γ) vi)
    (hown : s'.live.Perm (ownedOf ((x, vi) :: Γ) s'.env ++ L))
    (hout : vi.role ≠ .withOwner → (vi.dead = false ∨ vi.role ≠ .readOnly) → ∀ v, b.val = some v →
      ∀ i ∈ v.handles, i ∈ L)
    (houtΓ : ∀ y w c v, Γ.lookup y = some w → w.role ≠ .withOwner → (w.dead = false ∨ w.role ≠ .readOnly) →
      s.env.lookup y = some c → c.val = some v → ∀ i ∈ v.handles, i ∈ L) (ho : OwnInv s') :
    TInv p ((x, vi) :: Γ) s' L := by
  have hxe := h.envNone hx
  have neE : ∀ {y c}, s.env.lookup y = some c → y ≠ x := fun hy e => by
    subst e; rw [hxe] at hy; cases hy
  have neΓ : ∀ {y w}, Γ.lookup y = some w → y ≠ x := fun hy e => by
    subst e; rw [hx] at hy; cases hy
  have mv : ∀ {T w}, T.positionOk = true → ValTy s.env T w → ValTy s'.env T w := fun hT hw => by
    rw [he]; exact ValTy.move hT (fun xs _ c hc => by rw [lookup_cons_ne (neE hc)]; exact hc) hw
  refine ⟨h.nd.cons_fresh hx, by rw [he]; simp [h.names], ?_, ?_, ?_, hown, ?_, ho⟩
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
  · intro y w c v hl hr hd' hc hv
    by_cases hy : y = x
    · subst hy; simp at hl; subst hl; rw [he] at hc; simp at hc; subst hc; exact hout hr hd' v hv
    · rw [lookup_cons_ne hy] at hl; rw [he, lookup_cons_ne hy] at hc
      exact houtΓ y w c v hl hr hd' hc hv

/-- **Declaring a fresh binding keeps the invariant.** -/
theorem TInv.push {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {x : String} {vi : VarInfo}
    {b : Binding} (h : TInv p Γ s L) (hx : Γ.lookup x = none) (hres : x ≠ "result")
    (he : s'.env = (x, b) :: s.env) (hB : BindOK p s'.env vi b) (hW : WFVar ((x, vi) :: Γ) vi)
    (hown : s'.live.Perm (ownedOf ((x, vi) :: Γ) s'.env ++ L))
    (hout : vi.role ≠ .withOwner → (vi.dead = false ∨ vi.role ≠ .readOnly) → ∀ v, b.val = some v →
      ∀ i ∈ v.handles, i ∈ L) (ho : OwnInv s') :
    TInv p ((x, vi) :: Γ) s' L :=
  h.push' hx hres he hB hW hown hout h.outer ho

/-- The handles owned outside the frame, up to order. -/
theorem TInv.permL {p : Program} {Γ : Env} {s : St} {L L' : List HandleId} (h : TInv p Γ s L) (hp : L.Perm L') :
    TInv p Γ s L' :=
  { h with
    own := h.own.trans (hp.append_left _)
    outer := fun x vi b v hx hr hc hb hv i hi => hp.mem_iff.mp (h.outer x vi b v hx hr hc hb hv i hi) }

/-! ## Rebinding a plain binding -/

theorem ownedOf_congr' {env1 env2 : List (String × Binding)} :
    ∀ {Γ : Env}, (∀ y w, (y, w) ∈ Γ → w.role = .withOwner → env1.lookup y = env2.lookup y) →
      ownedOf Γ env1 = ownedOf Γ env2
  | [], _ => rfl
  | (y, a) :: Γ, h => by
      have ih := ownedOf_congr' (Γ := Γ) fun x w hx hr => h x w (List.mem_cons_of_mem _ hx) hr
      have hi : ownerItem env1 (y, a) = ownerItem env2 (y, a) := by
        unfold ownerItem
        by_cases hr : a.role = .withOwner
        · simp only [hr, ↓reduceIte, h y a (List.mem_cons_self ..) hr]
        · simp only [hr, ↓reduceIte]
      unfold ownedOf at ih ⊢
      simp only [List.flatMap_cons, hi, ih]

/-- Same names, types and roles, position by position. -/
def SameShape (q r : String × VarInfo) : Prop := r.1 = q.1 ∧ r.2.ty = q.2.ty ∧ r.2.role = q.2.role

theorem All2.same_names : ∀ {Γ Γ' : Env}, All2 SameShape Γ Γ' → Γ'.map Prod.fst = Γ.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons r rs => by simp [r.1, All2.same_names rs]

theorem ownedOf_same {env : List (String × Binding)} :
    ∀ {Γ Γ' : Env}, All2 SameShape Γ Γ' → ownedOf Γ' env = ownedOf Γ env
  | _, _, .nil => rfl
  | (y, a) :: _, (y', a') :: _, .cons hr rs => by
      obtain ⟨hn, _, hro⟩ := hr
      simp only at hn hro
      have hi : ownerItem env (y', a') = ownerItem env (y, a) := by
        unfold ownerItem; simp only [hro, hn]
      have ih := ownedOf_same (env := env) rs
      unfold ownedOf at ih ⊢
      simp only [List.flatMap_cons, hi, ih]

theorem same_map {Γ : Env} {f : String × VarInfo → String × VarInfo}
    (hf : ∀ q, (f q).1 = q.1 ∧ (f q).2.ty = q.2.ty ∧ (f q).2.role = q.2.role) : All2 SameShape Γ (Γ.map f) := by
  induction Γ with
  | nil => exact .nil
  | cons q Γ ih => exact .cons (hf q) ih

theorem same_modify (Γ : Env) (x : String) {f : VarInfo → VarInfo} (hf : ∀ vi, (f vi).ty = vi.ty ∧ (f vi).role = vi.role) :
    All2 SameShape Γ (Γ.modify x f) := by
  unfold Env.modify
  refine same_map fun q => ?_
  obtain ⟨y, vi⟩ := q
  dsimp only
  split
  · exact ⟨rfl, (hf vi).1, (hf vi).2⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem same_markDead (Γ : Env) (L : List String) : All2 SameShape Γ (markDead Γ L) := by
  unfold markDead
  refine same_map fun q => ?_
  obtain ⟨y, vi⟩ := q
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem All2.same_trans : ∀ {A B C : Env}, All2 SameShape A B → All2 SameShape B C → All2 SameShape A C
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons ⟨a1, a2, a3⟩ r1, .cons ⟨b1, b2, b3⟩ r2 =>
      .cons ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩ (All2.same_trans r1 r2)

theorem lookup_update_self {x : String} {f : Binding → Binding} {env : List (String × Binding)} {b : Binding}
    (hb : env.lookup x = some b) : (updateEnv x f env).lookup x = some (f b) := by
  rw [lookup_updateEnv]; simp [hb]

theorem lookup_update_ne {x y : String} {f : Binding → Binding} {env : List (String × Binding)} (h : y ≠ x) :
    (updateEnv x f env).lookup y = env.lookup y := by
  rw [lookup_updateEnv]; simp [h]

theorem All2.same_lookup : ∀ {Γ Γ' : Env}, All2 SameShape Γ Γ' → ∀ {y : String} {vi' : VarInfo},
    Γ'.lookup y = some vi' → ∃ vi0, Γ.lookup y = some vi0 ∧ vi'.ty = vi0.ty ∧ vi'.role = vi0.role
  | _, _, .nil, _, _, h => by simp at h
  | (z, a) :: _, (z', a') :: _, .cons hr rs, y, vi', h => by
      obtain ⟨hn, ht, hro⟩ := hr
      simp only at hn ht hro
      subst hn
      by_cases hyz : y = z'
      · subst hyz; simp at h; subst h; exact ⟨a, by simp, ht, hro⟩
      · rw [lookup_cons_ne hyz] at h ⊢; exact All2.same_lookup rs h

theorem All2.same_lookup' : ∀ {Γ Γ' : Env}, All2 SameShape Γ Γ' → ∀ {y : String} {vi0 : VarInfo},
    Γ.lookup y = some vi0 → ∃ vi', Γ'.lookup y = some vi' ∧ vi'.ty = vi0.ty ∧ vi'.role = vi0.role
  | _, _, .nil, _, _, h => by simp at h
  | (z, a) :: _, (z', a') :: _, .cons hr rs, y, vi0, h => by
      obtain ⟨hn, ht, hro⟩ := hr
      simp only at hn ht hro
      subst hn
      by_cases hyz : y = z'
      · subst hyz; simp at h; subst h; exact ⟨a', by simp, ht, hro⟩
      · rw [lookup_cons_ne hyz] at h ⊢; exact All2.same_lookup' rs h

/-- **Rebinding a plain binding keeps the invariant**, for any view of `Check` with the same
shape that revives at most this name and keeps alive a position of it only if its length is kept. -/
theorem TInv.update {p : Program} {Γ Γ' : Env} {s s' : St} {L : List HandleId} {x : String} {vi : VarInfo}
    {b : Binding} {o : Option Val}
    (h : TInv p Γ s L) (hl : Γ.lookup x = some vi) (hpl : vi.role = .plain) (hb : s.env.lookup x = some b)
    (he : s'.env = updateEnv x (fun b => { b with val := o }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') (hwt : ∀ v, o = some v → WT p vi.ty v) (hsh : All2 SameShape Γ Γ')
    (hrel : ∀ y vi' vi0, Γ'.lookup y = some vi' → Γ.lookup y = some vi0 →
      (vi0.role = .withOwner → vi'.dead = vi0.dead) ∧
      (y ≠ x → vi'.dead = false → vi0.dead = false) ∧
      (y ≠ x → vi'.dead = false → vi0.ty.positionList? = some x →
        ∃ vs vs', b.val = some (.list vs) ∧ o = some (.list vs') ∧ vs'.length = vs.length) ∧
      (y = x → vi'.dead = false → ∃ v, o = some v ∧ ValTy s'.env vi.ty v)) :
    TInv p Γ' s' L := by
  have hnm := hsh.same_names
  have hnoh : vi.ty.hasHandle = false := (h.wf x vi hl).plain hpl
  have hbt : b.ty = some vi.ty := (h.bind x vi b hl hb).typed (VarInfo.typedB_of_role (by rw [hpl]; decide))
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  refine ⟨h.nd.of_names hnm, hen.trans (h.names.trans hnm.symm), ?nores, ?bind, ?wf, ?own, ?outer, ho⟩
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
  · intro y vi' c' v hy hr hd' hc' hv i hi
    obtain ⟨vi0, hl0, ht0, hro0⟩ := hsh.same_lookup hy
    by_cases hyx : y = x
    · subst hyx
      rw [hl] at hl0; cases hl0
      rw [he, lookup_update_self hb] at hc'; cases hc'
      simp only at hv
      rw [WT.handles_nil (hwt _ hv) hnoh] at hi; cases hi
    · rw [he, lookup_update_ne hyx] at hc'
      exact h.outer y vi0 c' v hl0 (hro0 ▸ hr)
        (hd'.imp ((hrel y vi' vi0 hy hl0).2.1 hyx) fun h' e => h' (hro0.trans e)) hc' hv i hi

/-! ## Releasing an owner -/

theorem ownerItem_toList (env : List (String × Binding)) (q : String × VarInfo) (Γ : Env) :
    ownedOf (q :: Γ) env = ownerItem env q ++ ownedOf Γ env := by
  unfold ownedOf
  rw [List.flatMap_cons]

theorem ownedOf_release {env : List (String × Binding)} {h : String} {w : Val} {b : Binding}
    (hb : env.lookup h = some b) (hv : b.val = some w) :
    ∀ {Γ : Env}, NDE Γ → ∀ {vi : VarInfo}, Γ.lookup h = some vi → vi.role = .withOwner →
      (ownedOf Γ env).Perm (w.handles ++ ownedOf Γ (updateEnv h (fun b => { b with val := none }) env))
  | [], _, _, hl, _ => by simp at hl
  | (y, a) :: Γ, hnd, vi, hl, hr => by
      rw [ownerItem_toList, ownerItem_toList]
      have hnd' : NDE Γ := (List.nodup_cons.mp hnd).2
      by_cases hy : h = y
      · subst hy
        simp at hl; subst hl
        have hnot : h ∉ Γ.map Prod.fst := (List.nodup_cons.mp hnd).1
        have hc : ownedOf Γ (updateEnv h (fun b => { b with val := none }) env) = ownedOf Γ env :=
          ownedOf_congr fun z hz => lookup_update_ne (fun e => hnot (e ▸ hz))
        rw [hc]
        obtain ⟨bt, bv⟩ := b
        simp only at hv; subst hv
        simp [ownerItem, hr, hb, lookup_update_self hb]
      · rw [lookup_cons_ne hy] at hl
        have ih := ownedOf_release hb hv hnd' hl hr
        have hi : ownerItem (updateEnv h (fun b => { b with val := none }) env) (y, a) = ownerItem env (y, a) := by
          unfold ownerItem; simp only [lookup_update_ne (Ne.symm hy)]
        rw [hi]
        have e1 := List.Perm.append_left (ownerItem env (y, a)) ih
        rw [← List.append_assoc] at e1
        refine e1.trans ?_
        rw [← List.append_assoc]
        exact List.perm_append_comm.append_right _

/-- **An owner giving up its value keeps the invariant**: its binding dies, and its handles go
where `hown'` says (released, or handed outside the frame). -/
theorem TInv.kill {p : Program} {Γ : Env} {s s' : St} {L L' : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} (hT : TInv p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hb : s.env.lookup h = some b)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env)
    (hown' : s'.live.Perm (ownedOf Γ (updateEnv h (fun b => { b with val := none }) s.env) ++ L'))
    (hLL : ∀ j ∈ L, j ∈ L')
    (ho : OwnInv s') : TInv p (Γ.modify h fun vi => { vi with dead := true }) s' L' := by
  have hsh := same_modify Γ h (f := fun vi => { vi with dead := true }) fun _ => ⟨rfl, rfl⟩
  have hnm := hsh.same_names
  have hen : s'.env.map Prod.fst = s.env.map Prod.fst := by rw [he, updateEnv_fst]
  have LΓ : ∀ y, (Γ.modify h fun vi => { vi with dead := true }).lookup y =
      if y = h then (Γ.lookup y).map (fun vi => { vi with dead := true }) else Γ.lookup y :=
    lookup_modify Γ h _
  refine ⟨hT.nd.of_names hnm, hen.trans (hT.names.trans hnm.symm), ?_, ?_, ?_, ?_, ?_, ho⟩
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
  · intro y vi' c v hy hro hd' hc hv j hj
    rw [LΓ] at hy
    by_cases hyh : y = h
    · subst hyh; rw [he, lookup_update_self hb] at hc; cases hc; cases hv
    · simp only [hyh, ↓reduceIte] at hy
      rw [he, lookup_update_ne hyh] at hc
      exact hLL j (hT.outer y vi' c v hy hro hd' hc hv j hj)

/-- **Releasing an owner keeps the invariant**: its binding dies, its handles leave the table. -/
theorem TInv.release {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} {w : Val} (hT : TInv p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hb : s.env.lookup h = some b) (hv : b.val = some w)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env) (hlive : s.live.Perm (w.handles ++ s'.live))
    (ho : OwnInv s') : TInv p (Γ.modify h fun vi => { vi with dead := true }) s' L := by
  refine hT.kill hl hr hb he ?_ (fun _ h => h) ho
  have hp := ownedOf_release hb hv hT.nd hl hr
  have h1 : (w.handles ++ s'.live).Perm (w.handles ++ (ownedOf Γ (updateEnv h (fun b => { b with val := none }) s.env) ++ L)) :=
    hlive.symm.trans (hT.own.trans (by rw [← List.append_assoc]; exact hp.append_right L))
  exact (List.perm_append_left_iff _).mp h1

/-- **Moving an owner's value out** (to be returned, or into a new owner): the binding dies, and
its handles are owned outside the frame from now on. -/
theorem TInv.moveOut {p : Program} {Γ : Env} {s s' : St} {L : List HandleId} {h : String} {vi : VarInfo}
    {b : Binding} {w : Val} (hT : TInv p Γ s L) (hl : Γ.lookup h = some vi) (hr : vi.role = .withOwner)
    (hb : s.env.lookup h = some b) (hv : b.val = some w)
    (he : s'.env = updateEnv h (fun b => { b with val := none }) s.env) (hlive : s'.live = s.live)
    (ho : OwnInv s') : TInv p (Γ.modify h fun vi => { vi with dead := true }) s' (w.handles ++ L) := by
  refine hT.kill hl hr hb he ?_ (fun j h => List.mem_append_right _ h) ho
  have hp := ownedOf_release hb hv hT.nd hl hr
  rw [hlive]
  refine hT.own.trans ?_
  refine (hp.append_right L).trans ?_
  rw [← List.append_assoc]
  exact List.perm_append_comm.append_right L
end Core
