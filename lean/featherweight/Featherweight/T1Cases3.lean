/-
Featherweight Brava — T1 and T2, statement by statement: `try`, `while`, `case`, statement calls.
-/
import Featherweight.T1Cases2

namespace Core

/-- A `when` naming a catalogue group binds that group's empty record, whatever the panic
suppressed (R-15-WITH-14). -/
theorem catches_group_payload : ∀ {g : Catalogue} {p : Panic}, catches (.group g) p = true →
    p.payload = .record g.name []
  | g, .runtime g', h => by
      simp only [catches, Catch.filter, catchesFilter, Bool.and_eq_true, beq_iff_eq] at h
      rw [Panic.payload, h.1]
  | _, .user _, h => by simp [catches, Catch.filter, catchesFilter] at h
  | _, .located p _ _, h | _, .suppressing p _, h => catches_group_payload (p := p) h

open Core.Proof

/-! ## Back to an entry view -/

theorem All2.flip_imp {α β : Type} {R : α → β → Prop} {S : β → α → Prop} :
    ∀ {l1 : List α} {l2 : List β}, All2 R l1 l2 → (∀ a b, a ∈ l1 → b ∈ l2 → R a b → S b a) → All2 S l2 l1
  | _, _, .nil, _ => .nil
  | _, _, .cons r rs, h => .cons (h _ _ (List.mem_cons_self ..) (List.mem_cons_self ..) r)
      (All2.flip_imp rs fun a b ha hb => h a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))

/-- **Back to an entry view.** After a block run from a frame `Check` saw as `Γh`, the outer bindings
are described by `Γh` again, when `Γh` already counts as dead everything the block may kill, and
the block's owners kept their handles' state. -/
theorem TInvN.back {p : Program} {Γh Γ' : Env} {sh s' : St} {L L0 : List HandleId} {b : List Stmt}
    (hh : TInvN p Γh sh L0) (h : TInvN p (restrict Γh Γ') s' L) (hext : Ext (Kof b) Γh Γ') (hnd' : NDE Γ')
    (hlc : ∀ y vi xs, Γh.lookup y = some vi → vi.dead = false → vi.ty.positionList? = some xs →
      xs ∉ lengthChangedIn b)
    (hlent : ∀ y vi, Γh.lookup y = some vi → vi.dead = false → y ∈ tryLoanedIn b →
      ∀ vi', (restrict Γh Γ').lookup y = some vi' → vi'.dead = false)
    (hown : ∀ y ∈ ownersTouched b, ∀ vi, Γh.lookup y = some vi → vi.role ≠ .withOwner)
    (hfr : ∀ y vi b0 b1, Γh.lookup y = some vi → vi.role = .withOwner → sh.env.lookup y = some b0 →
      s'.env.lookup y = some b1 → b0.val = none → b1.val = none) :
    TInvN p Γh s' L := by
  have hm : All2 (RV (Kof b)) Γh (restrict Γh Γ') := ext_restrict hext
  have hndr : NDE (restrict Γh Γ') := h.nd
  refine h.weaken (All2.flip_imp hm fun a q ha hq hr => ?_)
  obtain ⟨y, vi⟩ := a
  obtain ⟨y', vi'⟩ := q
  obtain ⟨hn, ht, hro, hd⟩ := hr
  simp only at hn ht hro hd
  have hn' : y = y' := hn.symm
  subst hn'
  have hla : Γh.lookup y = some vi := lookup_of_mem_nd hh.nd ha
  have hlq : (restrict Γh Γ').lookup y = some vi' := lookup_of_mem_nd hndr hq
  have live : vi.dead = false → vi'.dead = false := by
    intro hv
    cases hq' : vi'.dead
    · rfl
    · exfalso
      rcases hd hq' hv with ⟨xs, hxs, hm'⟩ | hm' | ⟨hm', hr'⟩
      · exact hlc y vi xs hla hv hxs hm'
      · rw [hlent y vi hla hv hm' vi' hlq] at hq'; cases hq'
      · exact hown y hm' vi hla hr'
  refine ⟨rfl, ht.symm, hro.symm, live, fun hr' => ?_⟩
  cases hv : vi.dead
  · exact (live hv).symm
  · have hr0 : vi.role = .withOwner := hro ▸ hr'
    obtain ⟨b0, hb0⟩ := hh.inEnv hla
    obtain ⟨b1, hb1⟩ := h.inEnv hlq
    have h0 := ((hh.bind y vi b0 hla hb0).owner hr0).mp hv
    have h1 := hfr y vi b0 b1 hla hr0 hb0 hb1 h0
    exact (((h.bind y vi' b1 hlq hb1).owner hr').mpr h1).symm

/-- **Back to a weaker entry view** (`try` handlers): as `TInvN.back`, for a view `Γh` with the same
bindings as the block's entry view `Γ`, at least as dead. -/
theorem TInvN.back2 {p : Program} {Γ Γh Γ' : Env} {sh s' : St} {L L0 : List HandleId} {b : List Stmt}
    (hh : TInvN p Γh sh L0) (hw : All2 WRel Γ Γh) (h : TInvN p (restrict Γ Γ') s' L) (hext : Ext (Kof b).pan Γ Γ')
    (hlc : ∀ y vi xs, Γh.lookup y = some vi → vi.dead = false → vi.ty.positionList? = some xs →
      xs ∉ lengthChangedIn b)
    (hlent : ∀ y vi, Γh.lookup y = some vi → vi.dead = false → y ∉ loanedIn b)
    (hown : ∀ y ∈ ownersTouched b, ∀ vi, Γ.lookup y = some vi → vi.role ≠ .withOwner)
    (hfr : ∀ y vi b0 b1, Γh.lookup y = some vi → vi.role = .withOwner → sh.env.lookup y = some b0 →
      s'.env.lookup y = some b1 → b0.val = none → b1.val = none) :
    TInvN p Γh s' L := by
  have hm : All2 (RV (Kof b).pan) Γ (restrict Γ Γ') := ext_restrict hext
  have hndr : NDE (restrict Γ Γ') := h.nd
  have hl1 : (restrict Γ Γ').length = Γ.length := hm.length'.symm
  have hl2 : Γh.length = Γ.length := hw.length'.symm
  refine h.weaken (All2.of_getElem? (by omega) fun i q a hq ha => ?_)
  obtain ⟨y', vi'⟩ := q
  obtain ⟨y, vh⟩ := a
  have hi : i < Γ.length := by have := (List.getElem?_eq_some_iff.mp ha).1; omega
  obtain ⟨⟨z, vi⟩, hz⟩ : ∃ c, Γ[i]? = some c := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨n1, t1, r1, d1⟩ := All2.getElem? hm hz hq
  obtain ⟨n2, t2, r2, d2, o2⟩ := All2.getElem? hw hz ha
  simp only at n1 t1 r1 d1 n2 t2 r2 d2 o2
  obtain rfl := n1.symm
  obtain rfl := n2.symm
  have hla : Γh.lookup z = some vh := lookup_of_mem_nd hh.nd (List.mem_of_getElem? ha)
  have hlq : (restrict Γ Γ').lookup z = some vi' := lookup_of_mem_nd hndr (List.mem_of_getElem? hq)
  have hlz : Γ.lookup z = some vi := lookup_of_mem_nd (hh.nd.of_names hw.wrel_names.symm) (List.mem_of_getElem? hz)
  have live : vh.dead = false → vi'.dead = false := by
    intro hv
    cases hq' : vi'.dead
    · rfl
    · exfalso
      rcases d1 hq' (d2 hv) with ⟨xs, hxs, hm'⟩ | hm' | ⟨hm', hr'⟩
      · exact hlc z vh xs hla hv (t2 ▸ hxs) hm'
      · exact hlent z vh hla hv hm'
      · exact hown z hm' vi hlz hr'
  refine ⟨rfl, t2.trans t1.symm, r2.trans r1.symm, live, fun hr' => ?_⟩
  cases hv : vh.dead
  · exact (live hv).symm
  · have hr0 : vh.role = .withOwner := r2.trans (r1.symm.trans hr')
    obtain ⟨b0, hb0⟩ := hh.inEnv hla
    obtain ⟨b1, hb1⟩ := h.inEnv hlq
    have h0 := ((hh.bind z vh b0 hla hb0).owner hr0).mp hv
    have h1 := hfr z vh b0 b1 hla hr0 hb0 hb1 h0
    exact (((h.bind z vi' b1 hlq hb1).owner hr').mpr h1).symm

/-! ## Joins of many paths -/

theorem WRel.trans {a b c : String × VarInfo} (h1 : WRel a b) (h2 : WRel b c) : WRel a c := by
  obtain ⟨n1, t1, r1, d1, o1⟩ := h1
  obtain ⟨n2, t2, r2, d2, o2⟩ := h2
  exact ⟨n2.trans n1, t2.trans t1, r2.trans r1, fun h => d1 (d2 h), fun hr => (o2 (r1.trans hr)).trans (o1 hr)⟩

theorem All2.wrel_trans {a b c : Env} (h1 : All2 WRel a b) (h2 : All2 WRel b c) : All2 WRel a c :=
  All2.trans'' (R := WRel) (fun _ _ _ h1 h2 => WRel.trans h1 h2) h1 h2

/-- `joinAll` is a weakening of each environment it joins. -/
theorem foldl_join_wrel {K : Kills} {Γ g0 : Env} : ∀ (rs : List (Option Env)) (acc o : Option Env),
    (∀ g, acc = some g → All2 (RV K) Γ g) → (∀ r ∈ rs, ∀ g, r = some g → All2 (RV K) Γ g) →
    rs.foldlM join acc = .ok o →
    ((∃ g, acc = some g ∧ All2 WRel g0 g) ∨ some g0 ∈ rs) → ∃ Γj, o = some Γj ∧ All2 WRel g0 Γj
  | [], acc, o, _, _, h, hw => by
      simp only [List.foldlM_nil, except_pure_eq_ok] at h; subst h
      rcases hw with ⟨g, rfl, hw⟩ | hm
      · exact ⟨g, rfl, hw⟩
      · cases hm
  | r :: rs, acc, o, ha, hr, h, hw => by
      simp only [List.foldlM_cons, except_bind_eq_ok] at h
      obtain ⟨acc', hj, hrest⟩ := h
      have ha' := join_ok hj ha (hr r (.head _))
      refine foldl_join_wrel rs acc' o ha' (fun r' hr' => hr r' (.tail _ hr')) hrest ?_
      rcases hw with ⟨g, rfl, hw⟩ | hm
      · obtain ⟨Γj, rfl, hw'⟩ := join_left_wrel hj (ha g rfl) (hr r (.head _))
        exact .inl ⟨Γj, rfl, hw.wrel_trans hw'⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · obtain ⟨Γj, rfl, hw'⟩ := join_right_wrel hj ha (hr _ (.head _) g0 rfl)
          exact .inl ⟨Γj, rfl, hw'⟩
        · exact .inr hm

theorem All2.rv_lookup' {K : Kills} : ∀ {Γ m : Env}, All2 (RV K) Γ m → ∀ {x : String} {vi' : VarInfo},
    m.lookup x = some vi' → ∃ vi, Γ.lookup x = some vi ∧ RV K (x, vi) (x, vi')
  | _, _, .nil, _, _, h => by simp at h
  | (y, a) :: _, (y', b) :: _, .cons hv rs, x, vi', h => by
      obtain ⟨hn, ht, hr, hd⟩ := hv
      have hn : y' = y := hn
      subst y'
      by_cases hx : x = y
      · subst hx
        refine ⟨a, by simp, ?_⟩
        simp at h
        subst h
        exact ⟨rfl, ht, hr, hd⟩
      · rw [lookup_cons_ne hx] at h ⊢
        exact All2.rv_lookup' rs h

/-! ## Dead after a `try` body -/

theorem loaned_assigned {b : List Stmt} {x : String} (h : x ∈ loanedIn b) : x ∈ assignedIn b := by
  simp only [loanedIn, assignedIn, List.mem_flatMap] at h ⊢
  obtain ⟨s', hs', hx⟩ := h
  refine ⟨s', hs', ?_⟩
  cases s' <;> first | exact hx | simp at hx

theorem markDead_live {Γ : Env} {L : List String} {y : String} {vi : VarInfo}
    (h : (markDead Γ L).lookup y = some vi) (hd : vi.dead = false) : y ∉ L ∧ Γ.lookup y = some vi := by
  rw [lookup_markDead] at h
  cases hl : Γ.lookup y with
  | none => rw [hl] at h; cases h
  | some w =>
      rw [hl] at h
      have h' : (if L.contains y then { w with dead := true } else w) = vi := Option.some.inj h
      by_cases hy : L.contains y = true
      · rw [if_pos hy] at h'; subst h'; simp at hd
      · rw [if_neg hy] at h'; subst h'
        exact ⟨fun hm => hy (by simp [hm]), rfl⟩

theorem kill_live {Γ : Env} {xs : List String} {y l : String} {vi : VarInfo}
    (h : (killPositions Γ xs).lookup y = some vi) (hd : vi.dead = false) (hp : vi.ty.positionList? = some l) :
    l ∉ xs := by
  unfold killPositions at h
  obtain ⟨hn, hl⟩ := markDead_live h hd
  exact fun hm => hn (List.mem_flatMap.mpr ⟨l, hm, mem_positionsOf hl hp⟩)

theorem restrict_len {Γ Γ' : Env} (h : Γ'.length = Γ.length) : restrict Γ' = restrict Γ := by
  funext g; unfold restrict; rw [h]

/-- A completion seen from a later view `Γ1` of the same statement, seen from `Γ`. -/
theorem tpost_pre {p : Program} {fc : FnCx} {Γ Γ1 : Env} {L : List HandleId} {b : List Stmt}
    {r r' : Option Env} {s1 : St} {q : Except Signal Unit × St} (h1 : AtP p b Γ L Γ1 s1)
    (hfall : ∀ Γ' s', r = some Γ' → AtP p b Γ L Γ' s' → ∃ Γ'', r' = some Γ'' ∧ AtP p b Γ L Γ'' s')
    (h : TPost p fc Γ1 L b r q) : TPost p fc Γ L b r' q := by
  have k := KSub.self b
  obtain ⟨q, s'⟩ := q
  cases q with
  | ok u => obtain ⟨Γ', hr, ha⟩ := h; exact hfall Γ' s' hr (h1.trans ha k k)
  | error e =>
      cases e with
      | next => obtain ⟨hd, Γ', hbl, ha⟩ := h; exact ⟨hd, Γ', hbl, h1.trans ha k k⟩
      | exit => obtain ⟨hd, Γ', hbl, ha⟩ := h; exact ⟨hd, Γ', hbl, h1.trans ha k k⟩
      | panic q => exact ⟨_, h1.transP h.choose_spec k k⟩
      | ret v => exact RetP.trans h1 h k k
      | fatal => trivial
      | fuel => trivial
      | stuck m => exact h.elim

/-! ## `try` -/

section try_
variable {cx : Ctx} {n : Nat}

theorem stmt1_try {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {body : List Stmt}
    {H : List (Catch × String × List Stmt)} {r : Option Env} (ihB : BlockOK1 cx n) (hP : fc.prog = cx.prog)
    (hs : TInvN cx.prog Γ s L) (hres : ResIn fc Γ) (hc : checkStmt fc Γ (.try body H) = .ok r) :
    TPost cx.prog fc Γ L [.try body H] r ((ExceptT.run (execStmt cx (n + 1) (.try body H))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok, except_pure_eq_ok] at hc
  obtain ⟨_, hown, rb, hrb, rh, hrh, rj, hj, rfl⟩ := hc
  have hKb : KSub body (Kof [.try body H]) := KSub.of_flat (fun _ h => flat_try_b h) (KSub.self _)
  have hKh : ∀ c x b, (c, x, b) ∈ H → KSub b (Kof [.try body H]) := fun c x b hm =>
    KSub.of_flat (fun _ h => flat_try_h hm h) (KSub.self _)
  have hext_all : ∀ Γj, (rj.map fun Γ' => markDead Γ' (loanedIn body)) = some Γj →
      Ext (Kof [.try body H]) Γ Γj ∧ NDE Γj := fun Γj hr => check_ext (KSub.self _) hs.nd (hr ▸ hc0)
  have hnm : NDE (markDead Γ (loanedIn body)) := hs.nd.map fun _ => by dsimp only; split <;> rfl
  have hΓh : Ext (Kof [.try body H]) Γ (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) :=
    ext_killPositions (ext_markDead (Ext.refl _ Γ) fun x hx => tryLoaned_try hx) hnm hKb.1
  have hndh : NDE (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) := by
    unfold killPositions markDead; exact hnm.map fun _ => by dsimp only; split <;> rfl
  have hrhExt := check_ext_all.2.1 fc _ H (Kof [.try body H]) hKh hndh rh hrh
  have hlist : ∀ r' ∈ (rb.map (restrict Γ)) :: rh.map (·.map (restrict Γ)), ∀ g, r' = some g →
      All2 (RV (Kof [.try body H])) Γ g := by
    intro r' hr' g hg
    rcases List.mem_cons.mp hr' with rfl | hr'
    · obtain ⟨g1, hg1, rfl⟩ := Option.map_eq_some_iff.mp hg
      exact ext_restrict (Ext.mono hKb (checkBlock_ext (KSub.self body) hs.nd (hg1 ▸ hrb)).1)
    · obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hr'
      obtain ⟨g1, hg1, rfl⟩ := Option.map_eq_some_iff.mp hg
      exact ext_restrict (hΓh.trans (hrhExt r1 hr1 g1 hg1).1)
  -- names lent by the body are `plain` (never owners)
  have hLΓ : ∀ x ∈ loanedIn body, ∀ vi, Γ.lookup x = some vi → vi.role ≠ .withOwner := fun x hx vi hl hr => by
    rw [checkBlock_loaned_plain hrb hs.nd hx hl (fun hm => ownersUntouched_ok (tryHead_owners hown) x hm vi hl)] at hr; cases hr
  -- a fall-through point of any path, completed into the `try`'s result
  have hfall : ∀ g0 s', some g0 ∈ (rb.map (restrict Γ)) :: rh.map (·.map (restrict Γ)) →
      AtP cx.prog [.try body H] Γ L g0 s' →
      ∃ Γj, (rj.map fun Γ' => markDead Γ' (loanedIn body)) = some Γj ∧ AtP cx.prog [.try body H] Γ L Γj s' := by
    intro g0 s' hm ha
    unfold joinAll at hj
    obtain ⟨Γjj, rfl, hw⟩ := foldl_join_wrel (g0 := g0) _ none rj (fun _ h => by cases h) hlist hj (.inr hm)
    obtain ⟨hej, _⟩ := hext_all _ rfl
    have hndj : NDE Γjj := by unfold NDE; rw [hw.wrel_names]; exact ha.1.nd
    have hrv := hlist _ hm g0 rfl
    have hL : ∀ x ∈ loanedIn body, ∀ vi, Γjj.lookup x = some vi → vi.role ≠ .withOwner := by
      intro x hx vi hl
      obtain ⟨vi0, hl0, w⟩ := hw.wrel_lookup hl
      obtain ⟨vi1, hl1, _, _, hro, _⟩ := hrv.rv_lookup' hl0
      have hro0 := w.2.2.1
      simp only at hro hro0
      rw [hro0, hro]; exact hLΓ x hx vi1 hl1
    exact ⟨_, rfl, atP_weaken ha (hw.wrel_trans (wrel_markDead hL hndj)) hej⟩
  have : execStmt cx (n + 1) (.try body H) = (do
      match ← attempt (withScope (execBlock cx n body)) with
      | .ok () => pure ()
      | .error (.panic p) =>
          match findHandler p H with
          | some (c, x, hbody) => withScope do
              declare x none (handlerPayload c p)
              execBlock cx n hbody
          | none => throw (.panic p)
      | .error e => throw e) := by rw [execStmt]; rfl
  rw [this]
  have hB := ihB fc Γ s L body rb hP hs hres hrb
  have hfr := (frameAt cx n).block (assignedIn body) body (fun _ h => h) s.env s (Frame.refl _ hs.ndEnv)
  refine run_bind_cases (fun q s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · rw [attempt_run] at h1; cases h1
  rw [attempt_run, withScope_run] at h1
  revert hB hfr h1
  generalize (ExceptT.run (execBlock cx n body)).run s = pr
  obtain ⟨qb, sb⟩ := pr
  intro hB hfr h1
  simp only [Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hsc := tpost_scope hs hres (Ext.refl _ Γ) (NoOwnerPushed.refl Γ) hKb hB
  cases q with
  | ok u =>
      obtain ⟨Γ', hrb', ha⟩ := hsc
      exact hfall Γ' _ (by rw [← hrb']; exact List.Mem.head _) ha
  | error e =>
      cases e with
      | panic p =>
          dsimp only
          split
          · rename_i c x hbody hfind
            -- the body's panic point, seen from the `try`'s frame
            obtain ⟨Γ', haB⟩ := hB
            have hpop := atPP_pop hs (Ext.refl _ Γ) (NoOwnerPushed.refl Γ) (KSub.self body) haB
            have hfr' : Frame (assignedIn body) s.env sb.env := hfr
            have hrel : All2 (VRel (assignedIn body)) s.env (kept s.env sb.env) := Frame.drop hfr'
            -- the handlers' entry view
            have hT0 := (hs.markDead hLΓ).killPositions (lengthChangedIn body)
            have hw : All2 WRel Γ (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) :=
              (wrel_markDead hLΓ hs.nd).wrel_trans
                (wrel_killPositions (hs.markDead hLΓ).nd fun x vi hl hr => ((hs.markDead hLΓ).wf x vi hl).owner hr)
            have hT1 := TInvN.back2 hT0 hw hpop.1 haB.2.1
              (fun y vi xs hl hd hxs => kill_live hl hd hxs)
              (fun y vi hl hd hy => by
                unfold killPositions at hl
                obtain ⟨_, hl'⟩ := markDead_live hl hd
                exact (markDead_live hl' hd).1 hy)
              (ownersUntouched_ok (tryHead_owners hown))
              (fun y vi b0 b1 hl hr hb0 hb1 hn => by
                obtain ⟨b, hb, _, _, hv⟩ := All2.lookup_vrel hrel hb1
                rw [hb0] at hb; cases hb
                rcases hv with hv | hv | hv
                · rw [hv]; exact hn
                · exact hv
                · exfalso
                  obtain ⟨vi0, hl0, w⟩ := hw.wrel_lookup hl
                  have hro := w.2.2.1
                  simp only at hro
                  rw [hro] at hr
                  exact checkBlock_assigned_nown hrb hs.nd hv hl0
                    (fun ht => ownersUntouched_ok (tryHead_owners hown) _ ht _ hl0 hr) hr)
            obtain ⟨hmh, hcat⟩ := findHandler_spec hfind
            obtain ⟨rhb, hrhb, u0, hfrx, hview, hcbx⟩ := checkHandlers_mem hrh hmh
            obtain ⟨hxΓ, hxr⟩ := fresh_ok1 hfrx
            have hxe := hT1.envNone hxΓ
            simp only [catchBinderOk, Bool.and_eq_true, Bool.not_eq_true'] at hview
            have hhfree : (handlerTy c).hasPosition = false := hview.1
            have hnoh : (handlerTy c).hasHandle = false := hview.2
            have hhok : (handlerTy c).positionOk = true := positionOk_sub hhfree
            have hhpl : (handlerTy c).positionList? = none := by cases c <;> rfl
            have hknown : c.known = true → WT cx.prog (handlerTy c) (handlerPayload c p) := by
              intro hk
              cases c with
              | group g =>
                  change WT cx.prog (.record g.name []) p.payload
                  rw [catches_group_payload hcat]
                  exact .record .nil
              | typedPayload name fields | observed arm =>
                  simp only [handlerTy, Catch.binderTy, handlerPayload]
                  split
                  · rename_i v hv; exact .some (valFits_wt (checkedPayload_some hv).2)
                  · exact .none _
              | payload nm => cases hk
              | others => cases hk
            have hkn : ∀ (vd : Bool), vd = !c.known → vd = false ∨ Role.readOnly ≠ Role.readOnly → c.known = true := by
              intro vd hvd hc
              rcases hc with hc | hc
              · subst hvd; simpa using hc
              · exact absurd rfl hc
            have hTx : TInvN cx.prog ((x, ⟨handlerTy c, .readOnly, !c.known⟩) ::
                killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body))
                { sb with env := (x, ⟨none, some (handlerPayload c p)⟩) :: kept s.env sb.env } L := by
              refine hT1.push hxΓ hxr rfl ⟨fun hc v hv => ?_, fun _ => rfl, fun _ v _ => .free hhfree,
                (fun h => by cases h), fun _ => rfl, (fun h => by cases h), fun h => by cases h⟩
                ⟨hhok, (fun xs hxs => by rw [hhpl] at hxs; cases hxs),
                  (fun h => by cases h), (fun h => by cases h), (fun xs _ hxs => by rw [hhpl] at hxs; cases hxs)⟩
                ?_ (fun _ hc v hv i hi => ?_) hT1.ownInv
              · simp only [Option.some.injEq] at hv
                subst hv
                exact hknown (hkn _ rfl hc)
              · rw [ownedOf_push hxΓ]
                simp only [ownerItem, reduceCtorEq, ↓reduceIte, List.nil_append]
                exact hT1.own
              · simp only [Option.some.injEq] at hv
                subst hv
                rw [WT.handles_nil (hknown (hkn _ rfl hc)) hnoh] at hi
                cases hi
            have hresx : ResIn fc ((x, ⟨handlerTy c, .readOnly, !c.known⟩) ::
                killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) :=
              (hres.ext hΓh hndh).ext (Ext.cons _ (Ext.refl (Kof [.try body H]) _)) (hndh.cons_fresh hxΓ)
            have hnob : NoOwnerPushed (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body))
                ((x, ⟨handlerTy c, .readOnly, !c.known⟩) ::
                  killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)) := fun y vi hy hn => by
              by_cases e : y = x
              · subst e; simp at hy; subst hy; simp
              · rw [lookup_cons_ne e] at hy; rw [hy] at hn; cases hn
            have hat : AtP cx.prog [.try body H] Γ L (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body))
                { sb with env := kept s.env sb.env } := ⟨hT1, hΓh, NoOwnerPushed.of_names hw.wrel_names⟩
            have hdecl : (ExceptT.run (declare x none (handlerPayload c p))).run { sb with env := kept s.env sb.env } =
                (.ok (), { sb with env := (x, ⟨none, some (handlerPayload c p)⟩) :: kept s.env sb.env }) :=
              tpost_of_hoare (P := fun q => q = ((.ok () : Except Signal Unit),
                  { sb with env := (x, ⟨none, some (handlerPayload c p)⟩) :: kept s.env sb.env }))
                (Hoare.conseq (declare_fresh (ty := none) (v := handlerPayload c p) hxe) (fun _ h => h)
                  (fun a s' h => by subst h; rfl) (fun _ _ h => h.elim))
            rw [withScope_run]
            refine run_bind_cases (P := fun q => TPost cx.prog fc Γ L [.try body H] _
              (q.1, { q.2 with env := kept (kept s.env sb.env) q.2.env })) (fun u s3 h3 => ?_) (fun e3 s3 h3 => ?_)
            rotate_left
            · have := congrArg Prod.fst (hdecl.symm.trans h3); cases this
            have h3' := hdecl.symm.trans h3
            cases h3'
            have hBh := ihB fc _ _ L hbody rhb hP hTx hresx hcbx
            revert hBh
            generalize (ExceptT.run (execBlock cx n hbody)).run
              { sb with env := (x, ⟨none, some (handlerPayload c p)⟩) :: kept s.env sb.env } = qh
            obtain ⟨qh, s4⟩ := qh
            intro hBh
            have hsh := tpost_scope hT1 (hres.ext hΓh hndh) (Ext.cons _ (Ext.refl _ _)) hnob (hKh c x hbody hmh) hBh
            refine tpost_pre hat (fun g0 s' hg ha => hfall g0 s' ?_ ha) hsh
            have hlen : (killPositions (markDead Γ (loanedIn body)) (lengthChangedIn body)).length = Γ.length := by
              simpa using congrArg List.length hw.wrel_names
            rw [restrict_len hlen] at hg
            rw [← hg]
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem hrhb)
          · exact tpost_err_any hsc
      | _ => exact tpost_err_any hsc

end try_

/-! ## `while` -/

/-- An abrupt completion other than `next`/`exit` does not depend on the loop depth. -/
theorem tpost_depth {p : Program} {fc fc' : FnCx} {Γ : Env} {L : List HandleId} {b : List Stmt}
    {r r' : Option Env} {e : Signal} {s' : St} (hfn : fc'.fn = fc.fn) (hn : e ≠ .next) (hx : e ≠ .exit)
    (h : TPost p fc' Γ L b r (.error e, s')) : TPost p fc Γ L b r' (.error e, s') := by
  cases e with
  | next => exact absurd rfl hn
  | exit => exact absurd rfl hx
  | panic q => exact h
  | ret v => unfold TPost RetP at h ⊢; rw [hfn] at h; exact h
  | fatal => trivial
  | fuel => trivial
  | stuck m => exact h.elim

/-- `Check`'s loop-head view already counts as dead everything the body may kill but the names lent
in a `try` that every loop-back finds live (`fcB.back`), and its view after the loop `Γx` is the
head's with what an `exit` may leave dead dead (R-00-MUTABLE-20): every other lent name live there
is live at every `exit` (`fcB.exitBack`). -/
structure HeadOK (fcB : FnCx) (Γd Γx : Env) (body : List Stmt) : Prop where
  lc : ∀ y vi xs, Γd.lookup y = some vi → vi.dead = false → vi.ty.positionList? = some xs →
    xs ∉ lengthChangedIn body
  lent : ∀ y vi, Γd.lookup y = some vi → vi.dead = false → y ∈ tryLoanedIn body → y ∈ fcB.back
  own : ∀ y ∈ ownersTouched body, ∀ vi, Γd.lookup y = some vi → vi.role ≠ .withOwner
  xw : All2 WRel Γd Γx
  xlent : ∀ y vi, Γx.lookup y = some vi → vi.dead = false → y ∈ tryLoanedIn body → y ∈ fcB.exitBack

/-- Loops of fuel `m`, from a head where the invariant holds at `Check`'s head view, the body checked
in `fcB` (`loopCx`), left in `Check`'s view `Γx`. -/
def LoopOK1 (cx : Ctx) (m : Nat) : Prop :=
  ∀ (fc fcB : FnCx) (Γd Γx : Env) (s : St) (L : List HandleId) (c : Expr) (invs : List Expr) (body : List Stmt)
    (rb : Option Env),
    fc.prog = cx.prog → fcB.prog = fc.prog → fcB.fn = fc.fn → TInvN cx.prog Γd s L → ResIn fc Γd →
    HeadOK fcB Γd Γx body → Ext (Kof [.while c invs body]) Γd Γx →
    check fc Γd false c .boolean = .ok () → (∀ inv ∈ invs, check fc Γd false inv .boolean = .ok ()) →
    checkBlock fcB Γd body = .ok rb → (∀ Γb, rb = some Γb → LiveAt fcB.back Γb) →
    TPost cx.prog fc Γd L [.while c invs body] (some Γx) ((ExceptT.run (execWhile cx m c invs body)).run s)

theorem loopOK1_zero (cx : Ctx) : LoopOK1 cx 0 := by
  unfold LoopOK1; intros; unfold execWhile; trivial

section loop
variable {cx : Ctx} {m : Nat}

theorem invs_ok1 (ihE : ExprOK1 cx m) {fc fc' : FnCx} {Γd : Env} {L : List HandleId} {b : List Stmt}
    {r : Option Env} (hP : fc.prog = cx.prog) :
    ∀ (invs : List Expr) (s : St), TInvN cx.prog Γd s L →
      (∀ inv ∈ invs, check fc Γd false inv .boolean = .ok ()) →
      Post (fun _ s' => TInvN cx.prog Γd s' L ∧ s'.env = s.env)
        (fun e s' => TPost cx.prog fc' Γd L b r (.error e, s'))
        ((ExceptT.run (forIn invs PUnit.unit fun inv _ => do
            match ← evalExpr cx m inv with
            | .bool true => pure (ForInStep.yield PUnit.unit)
            | .bool false => do raise .assertError; pure (ForInStep.yield PUnit.unit)
            | _ => do stuck "invariant is not Boolean"; pure (ForInStep.yield PUnit.unit))).run s)
  | [], s, hs, _ => ⟨hs, rfl⟩
  | inv :: rest, s, hs, hck => by
      rw [List.forIn_cons, bind_assoc]
      have hE := expr_hoare ihE hP hs.einv (.inr (hck inv (.head _))) s rfl
      refine run_bind_cases (fun v s1 h1 => ?_) (fun e1 s1 h1 => ?_)
      rotate_left
      · rw [h1] at hE
        obtain ⟨hE, he, ho⟩ := hE
        exact tpost_quiet hs he hE.2 ho hE.1
      rw [h1] at hE
      obtain ⟨hE, he, ho, _⟩ := hE
      have hs1 := hs.step he hE.2.2.2 ho
      obtain ⟨bv, rfl⟩ := hE.1.bool_inv
      cases bv
      · exact tpost_quiet (fc := fc') (r := r) (e := .panic (.runtime .assertError)) hs1 rfl (fun _ _ => List.Perm.refl _) hs1.ownInv trivial
      · dsimp only
        rw [pure_bind]
        have := invs_ok1 (fc' := fc') (b := b) (r := r) ihE hP rest s1 hs1 (fun i hi => hck i (.tail _ hi))
        exact post_mono (fun _ _ ⟨h1, h2⟩ => ⟨h1, h2.trans he⟩) (fun _ _ h => h) this

theorem rv_wrel {K : Kills} {p p' q : String × VarInfo} (hw : WRel p p') (hr : RV K p q) : RV K p' q := by
  obtain ⟨hn, ht, hro, hd, _⟩ := hw
  obtain ⟨hn', ht', hro', hdo⟩ := hr
  refine ⟨hn'.trans hn.symm, ht'.trans ht.symm, hro'.trans hro.symm, fun hq hp' => ?_⟩
  rcases hdo hq (hd hp') with ⟨xs, h1, h2⟩ | h | ⟨h1, h2⟩
  · exact .inl ⟨xs, by rw [ht]; exact h1, h2⟩
  · exact .inr (.inl (by rw [hn]; exact h))
  · exact .inr (.inr ⟨by rw [hn]; exact h1, by rw [hro]; exact h2⟩)

theorem All2.rv_of_wrel {K : Kills} : ∀ {Γd Γx m : Env}, All2 WRel Γd Γx → All2 (RV K) Γd m → All2 (RV K) Γx m
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hw ws, .cons hr rs => .cons (rv_wrel hw hr) (All2.rv_of_wrel ws rs)

/-- What a block reaches from a view, it reaches from a weaker view of the same bindings. -/
theorem Ext.of_wrel {K : Kills} {Γd Γx Γ' : Env} (hw : All2 WRel Γd Γx) (h : Ext K Γd Γ') : Ext K Γx Γ' := by
  obtain ⟨front, mid, he, hall⟩ := h
  exact ⟨front, mid, he, All2.rv_of_wrel hw hall⟩

/-- Back at the loop's head after an iteration that fell through or took `next`: the names the head
takes live are live there (R-00-MUTABLE-20). -/
theorem loop_back {fcB : FnCx} {Γd Γx Γ' : Env} {s2 sb : St} {L : List HandleId} {body : List Stmt}
    {rb : Option Env} (hs2 : TInvN cx.prog Γd s2 L) (hh : HeadOK fcB Γd Γx body)
    (hcb : checkBlock fcB Γd body = .ok rb)
    (hfr : Frame (assignedIn body) s2.env sb.env) (ha : AtP cx.prog body Γd L Γ' sb) (hbl : LiveAt fcB.back Γ') :
    TInvN cx.prog Γd { sb with env := kept s2.env sb.env } L := by
  have hpop := atP_pop hs2 (Ext.refl _ Γd) (NoOwnerPushed.refl Γd) (KSub.self body) ha
  have hrel : All2 (VRel (assignedIn body)) s2.env (kept s2.env sb.env) := Frame.drop hfr
  refine TInvN.back hs2 hpop.1 ha.2.1 ha.1.nd hh.lc
    (fun y vi hl hd hy vi' hl' => (hbl.pop ha.1.nd) y (hh.lent y vi hl hd hy) vi' hl') hh.own
    (fun y vi b0 b1 hl hr hb0 hb1 hn => ?_)
  obtain ⟨b, hb, _, _, hv⟩ := All2.lookup_vrel hrel hb1
  rw [hb0] at hb; cases hb
  rcases hv with hv | hv | hv
  · rw [hv]; exact hn
  · exact hv
  · exfalso
    exact checkBlock_assigned_nown hcb hs2.nd hv hl (fun ht => hh.own _ ht vi hl hr) hr

/-- Out of the loop by an `exit`: in `Check`'s view after it, the names its end takes live are live
there (R-00-MUTABLE-20). -/
theorem loop_exit {fcB : FnCx} {Γd Γx Γ' : Env} {s2 sb : St} {L : List HandleId} {body : List Stmt}
    {rb : Option Env} (hs2 : TInvN cx.prog Γd s2 L) (hh : HeadOK fcB Γd Γx body)
    (hcb : checkBlock fcB Γd body = .ok rb)
    (hfr : Frame (assignedIn body) s2.env sb.env) (ha : AtP cx.prog body Γd L Γ' sb) (hbl : LiveAt fcB.exitBack Γ') :
    TInvN cx.prog Γx { sb with env := kept s2.env sb.env } L := by
  have hpop := atP_pop hs2 (Ext.refl _ Γd) (NoOwnerPushed.refl Γd) (KSub.self body) ha
  have hrel : All2 (VRel (assignedIn body)) s2.env (kept s2.env sb.env) := Frame.drop hfr
  have hlen : Γx.length = Γd.length := by
    simpa using congrArg List.length hh.xw.wrel_names
  have hr : restrict Γx Γ' = restrict Γd Γ' := by unfold restrict; rw [hlen]
  have hsx := hs2.weaken hh.xw
  have back : ∀ {y vi'}, Γx.lookup y = some vi' → ∃ vi, Γd.lookup y = some vi ∧ WRel (y, vi) (y, vi') :=
    fun hl => hh.xw.wrel_lookup hl
  refine TInvN.back hsx (hr ▸ hpop.1) (Ext.of_wrel hh.xw ha.2.1) ha.1.nd
    (fun y vi xs hl hd hxs => by
      obtain ⟨vi0, hl0, _, ht, _, hd0, _⟩ := back hl
      simp only at ht hd0
      exact hh.lc y vi0 xs hl0 (hd0 hd) (by rw [← ht]; exact hxs))
    (fun y vi hl hd hy vi' hl' => by
      rw [hr] at hl'
      exact (hbl.pop ha.1.nd) y (hh.xlent y vi hl hd hy) vi' hl')
    (fun y hy vi hl => by
      obtain ⟨vi0, hl0, _, _, hro, _⟩ := back hl
      simp only at hro
      rw [hro]; exact hh.own y hy vi0 hl0)
    (fun y vi b0 b1 hl hr' hb0 hb1 hn => ?_)
  obtain ⟨b, hb, _, _, hv⟩ := All2.lookup_vrel hrel hb1
  rw [hb0] at hb; cases hb
  rcases hv with hv | hv | hv
  · rw [hv]; exact hn
  · exact hv
  · exfalso
    obtain ⟨vi0, hl0, _, _, hro, _⟩ := back hl
    simp only at hro
    rw [hro] at hr'
    exact checkBlock_assigned_nown hcb hs2.nd hv hl0 (fun ht => hh.own _ ht vi0 hl0 hr') hr'

theorem loopOK1_succ (ihE : ExprOK1 cx m) (ihB : BlockOK1 cx m) (ihL : LoopOK1 cx m) : LoopOK1 cx (m + 1) := by
  intro fc fcB Γd Γx s L c invs body rb hP hPB hfnB hs hres hh hxext hcc hci hcb hrb
  rw [execWhile]
  have hI := invs_ok1 (fc' := fc) (b := [.while c invs body]) (r := some Γx) ihE hP invs s hs hci
  refine run_bind_cases (fun u s1 h1 => ?_) (fun e1 s1 h1 => ?_)
  rotate_left
  · erw [h1] at hI; exact hI
  erw [h1] at hI
  obtain ⟨hs1, _⟩ := hI
  have hE := expr_hoare ihE hP hs1.einv (.inr hcc) s1 rfl
  refine run_bind_cases (fun v s2 h2 => ?_) (fun e2 s2 h2 => ?_)
  rotate_left
  · rw [h2] at hE
    obtain ⟨hE, he, ho⟩ := hE
    exact tpost_quiet hs1 he hE.2 ho hE.1
  rw [h2] at hE
  obtain ⟨hE, he, ho, _⟩ := hE
  have hs2 := hs1.step he hE.2.2.2 ho
  obtain ⟨bv, rfl⟩ := hE.1.bool_inv
  cases bv
  · exact ⟨Γx, rfl, hs2.weaken hh.xw, hxext, NoOwnerPushed.of_names hh.xw.wrel_names⟩
  dsimp only
  have hKb : KSub body (Kof [.while c invs body]) := KSub.of_flat (fun _ h => flat_while h) (KSub.self _)
  have hres' : ResIn fcB Γd := ⟨hfnB ▸ hres.1, hfnB ▸ hres.2, fun q hq hm vi hl => by
      have := hres.3 q (hfnB ▸ hq) hm vi hl; unfold FnCx.lentParam at this ⊢; rwa [hfnB],
    fun t ht => by rw [hPB]; exact hres.4 t (by rw [← hfnB]; exact ht)⟩
  have hB := ihB fcB Γd s2 L body rb (hPB.trans hP) hs2 hres' hcb
  have hfr := (frameAt cx m).block (assignedIn body) body (fun _ h => h) s2.env s2 (Frame.refl _ hs2.ndEnv)
  refine run_bind_cases (fun q s3 h3 => ?_) (fun e3 s3 h3 => ?_)
  rotate_left
  · rw [attempt_run] at h3; cases h3
  rw [attempt_run, withScope_run] at h3
  revert hB hfr h3
  generalize (ExceptT.run (execBlock cx m body)).run s2 = pr
  obtain ⟨qb, sb⟩ := pr
  intro hB hfr h3
  simp only [Prod.mk.injEq, Except.ok.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have hfr' : Frame (assignedIn body) s2.env sb.env := by cases q <;> exact hfr
  have hsc := tpost_scope hs2 hres' (Ext.refl _ Γd) (NoOwnerPushed.refl Γd) hKb hB
  cases q with
  | ok u =>
      obtain ⟨Γ', hr', ha⟩ := hB
      exact ihL fc fcB Γd Γx _ L c invs body rb hP hPB hfnB (loop_back hs2 hh hcb hfr' ha (hrb Γ' hr')) hres hh
        hxext hcc hci hcb hrb
  | error e =>
      cases e with
      | next =>
          obtain ⟨_, Γ', hbl, ha⟩ := hB
          exact ihL fc fcB Γd Γx _ L c invs body rb hP hPB hfnB (loop_back hs2 hh hcb hfr' ha hbl) hres hh
            hxext hcc hci hcb hrb
      | exit =>
          obtain ⟨_, Γ', hbl, ha⟩ := hB
          exact ⟨Γx, rfl, loop_exit hs2 hh hcb hfr' ha hbl, hxext,
            NoOwnerPushed.of_names hh.xw.wrel_names⟩
      | panic p => exact tpost_depth (fc' := fcB) hfnB (by simp) (by simp) hsc
      | ret v => exact tpost_depth (fc' := fcB) hfnB (by simp) (by simp) hsc
      | fatal => trivial
      | fuel => trivial
      | stuck msg => exact hsc.elim

end loop

theorem loopOK1 (cx : Ctx) (ihE : ∀ m, ExprOK1 cx m) (ihB : ∀ m, BlockOK1 cx m) : ∀ m, LoopOK1 cx m
  | 0 => loopOK1_zero cx
  | m + 1 => loopOK1_succ (ihE m) (ihB m) (loopOK1 cx ihE ihB m)

theorem stmt1_while {cx : Ctx} {n : Nat} {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {c : Expr}
    {invs : List Expr} {body : List Stmt} {r : Option Env} (ihL : LoopOK1 cx n) (hP : fc.prog = cx.prog)
    (hs : TInvN cx.prog Γ s L) (hres : ResIn fc Γ) (hc : checkStmt fc Γ (.while c invs body) = .ok r) :
    TPost cx.prog fc Γ L [.while c invs body] r
      ((ExceptT.run (execStmt cx (n + 1) (.while c invs body))).run s) := by
  obtain ⟨hown, hcc, hci, ⟨rb, hcb, hrb⟩, rfl⟩ := check_while_back hc
  obtain ⟨hextH, hndH⟩ := ext_loopHead (c := c) (invs := invs) (KSub.self _) hs.nd
  have plain_of : ∀ x ∈ loopCand Γ body, ∀ vi, Γ.lookup x = some vi → vi.role = .plain := by
    intro x hx vi hl
    have := (List.mem_filter.mp hx).2
    rw [hl] at this
    simpa using this
  have hL0 : ∀ x ∈ deadAtHead Γ body, ∀ vi, Γ.lookup x = some vi → vi.role ≠ .withOwner := by
    intro x hx vi hl hr
    have hc := (List.mem_filter.mp hx).1
    rw [plain_of x hc vi hl] at hr; cases hr
  have hw : All2 WRel Γ (loopHead Γ body) := (wrel_markDead hL0 hs.nd).wrel_trans
    (wrel_killPositions (hs.markDead hL0).nd fun x vi hl hr => ((hs.markDead hL0).wf x vi hl).owner hr)
  have hsd := hs.weaken hw
  -- after the loop: what an `exit` may leave dead (names lent in a `try`, plain)
  have hLx : ∀ x ∈ deadAtExit Γ body, ∀ vi, (loopHead Γ body).lookup x = some vi → vi.role ≠ .withOwner := by
    intro x hx vi hl hr
    have hc := (List.mem_filter.mp hx).1
    obtain ⟨vi0, hl0, w⟩ := hw.wrel_lookup hl
    have hro := w.2.2.1
    simp only at hro
    rw [hro, plain_of x hc vi0 hl0] at hr; cases hr
  have hxw : All2 WRel (loopHead Γ body) (loopExit Γ body) := wrel_markDead hLx hsd.nd
  have hxext : Ext (Kof [.while c invs body]) (loopHead Γ body) (loopExit Γ body) :=
    ext_markDead (Ext.refl _ _) fun y hy =>
      (KSub.of_flat (fun _ h => flat_while h) (KSub.self [.while c invs body])).2.1 y (mem_deadAtExit hy)
  have hlent : ∀ y vi, (loopHead Γ body).lookup y = some vi → vi.dead = false → y ∈ tryLoanedIn body →
      y ∈ loopBack Γ body := by
    intro y vi hl hd hy
    have hlH := hl
    unfold loopHead killPositions at hl
    obtain ⟨_, hl'⟩ := markDead_live hl hd
    obtain ⟨hn, hl0⟩ := markDead_live hl' hd
    have hpl := checkBlock_loaned_plain hcb hndH (tryLoaned_loaned hy) hlH
      (fun hm => ownersUntouched_ok hown y hm vi hl0)
    have hr0 : vi.role = .plain := hpl
    simp only [loopBack, loopCand, List.mem_filter, hl0, hr0, hd, List.contains_iff_mem, hn, hy]
    simp
    exact ⟨hn, hd⟩
  have hh : HeadOK (loopCx fc Γ body) (loopHead Γ body) (loopExit Γ body) body := by
    refine ⟨fun y vi xs hl hd hxs => kill_live hl hd hxs, hlent, fun y hy vi hl => ?_, hxw,
      fun y vi hl hd hy => ?_⟩
    · obtain ⟨vi0, hl0, w⟩ := hw.wrel_lookup hl
      have hro := w.2.2.1
      simp only at hro
      rw [hro]; exact ownersUntouched_ok hown y hy vi0 hl0
    · unfold loopExit at hl
      obtain ⟨hn, hl'⟩ := markDead_live hl hd
      have hb := hlent y vi hl' hd hy
      simp only [loopCx, loopExitBack, List.mem_filter, hb, List.contains_iff_mem, hn]
      simp
      exact hn
  have : execStmt cx (n + 1) (.while c invs body) = execWhile cx n c invs body := by rw [execStmt]
  rw [this]
  refine tpost_pre ⟨hsd, hextH, NoOwnerPushed.of_names hw.wrel_names⟩ (fun Γ' s' hr ha => ⟨Γ', hr, ha⟩)
    (ihL fc (loopCx fc Γ body) _ _ s L c invs body rb hP rfl rfl hsd (hres.ext hextH hndH) hh hxext hcc hci hcb
      fun Γb hb => liveIn_ok (hrb Γb hb))

end Core
