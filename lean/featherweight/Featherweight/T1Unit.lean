/-
Featherweight Brava — T1 and T2 for release units (LEAN-RELEASE-BODY, README, "Release functions" D8).

A release (`with` exit, `release` statement) releases the units of a value (`Val.relUnits`): a
handle by one oracle step, a record whose type declares a `release` function by one call of it.
`StepLive` says what T1 needs of a release step: from distinct live handles, the owner table loses
exactly the unit's handles (`RelPost`), and the step is never stuck. `releaseAll_liveG` and
`releaseUnwind_liveG` lift it to a list of units. `UnitOK` is what a release call needs of its unit
(arguments of the parameters' shapes, already bound to their types), and `relUnits_ok` gives it for
every unit of a well-typed, conformed value whose type `relTyOk` admits.
-/
import Featherweight.T1Cases

namespace Core

open Core.Proof

/-! ## Release steps -/

/-- The handles a release unit releases: a handle's own; a release call's, those its arguments
hold. -/
def RelUnit.handles : RelUnit → List HandleId
  | .handle h => [h]
  | .call _ vs => Val.handlesList vs

/-- A release step that releases exactly a unit's handles, for every unit `U` admits: from a state
where they are distinct and live and the owner table is consistent, the owner table loses exactly
them and the frame is unchanged; the step may fault or run out of fuel, never get stuck. -/
def StepLive {α : Type} (U : α → Prop) (hd : α → List HandleId) (step : α → M (Option Panic)) : Prop :=
  ∀ u s0, U u → (hd u).Nodup → (∀ i ∈ hd u, i ∈ s0.live) → OwnInv s0 →
    Hoare (· = s0) (step u) (fun _ s => RelPost (hd u) s0 s) (fun e _ => e = .fatal ∨ e = .fuel)

theorem relPost_nil (s : St) : RelPost [] s s := ⟨rfl, List.Perm.refl _, id⟩

theorem relPost_append {hs1 hs2 : List HandleId} {s0 s1 s : St} (h1 : RelPost hs1 s0 s1)
    (h2 : RelPost hs2 s1 s) : RelPost (hs1 ++ hs2) s0 s :=
  ⟨h2.1.trans h1.1, by rw [List.append_assoc]; exact h1.2.1.trans (h2.2.1.append_left hs1),
    fun h => h2.2.2 (h1.2.2 h)⟩

theorem relPost_live_tail {hs1 hs2 : List HandleId} {s0 s1 : St} (hnd : (hs1 ++ hs2).Nodup)
    (hl : ∀ i ∈ hs1 ++ hs2, i ∈ s0.live) (h1 : RelPost hs1 s0 s1) : ∀ i ∈ hs2, i ∈ s1.live := by
  intro i hi
  rcases List.mem_append.mp (h1.2.1.mem_iff.mp (hl i (List.mem_append_right _ hi))) with h | h
  · exact absurd rfl ((List.nodup_append.mp hnd).2.2 i h i hi)
  · exact h

/-- Releasing units while a panic unwinds: the owner table loses exactly their handles. -/
theorem releaseUnwind_liveG {α : Type} {U : α → Prop} {hd : α → List HandleId}
    {step : α → M (Option Panic)} (hS : StepLive U hd step) :
    ∀ {p : Panic} {us : List α} {s0 : St}, (∀ u ∈ us, U u) → (us.flatMap hd).Nodup →
    (∀ i ∈ us.flatMap hd, i ∈ s0.live) → OwnInv s0 →
    Hoare (· = s0) (releaseUnwind step p us) (fun _ s => RelPost (us.flatMap hd) s0 s)
      (fun e _ => e = .fatal ∨ e = .fuel)
  | _, [], s0, _, _, _, _ => by
      rw [releaseUnwind]; exact Hoare.pure' fun s h => by subst h; exact relPost_nil _
  | _, u :: us, s0, hU, hnd, hl, ho => by
      rw [releaseUnwind]
      rw [List.flatMap_cons] at hnd hl ⊢
      have hnd2 := (List.nodup_append.mp hnd).2.1
      refine Hoare.bind' (hS u s0 (hU u (.head _)) (List.nodup_append.mp hnd).1
        (fun i hi => hl i (List.mem_append_left _ hi)) ho) fun q => Hoare.intro fun s1 h1 => ?_
      have ht := relPost_live_tail hnd hl h1
      cases q <;> exact Hoare.post (releaseUnwind_liveG hS (fun u' hu' => hU u' (.tail _ hu')) hnd2 ht
        (h1.2.2 ho)) fun _ _ h => relPost_append h1 h

/-- Releasing units with no panic in flight: the owner table loses exactly their handles. -/
theorem releaseAll_liveG {α : Type} {U : α → Prop} {hd : α → List HandleId}
    {step : α → M (Option Panic)} (hS : StepLive U hd step) :
    ∀ {us : List α} {s0 : St}, (∀ u ∈ us, U u) → (us.flatMap hd).Nodup →
    (∀ i ∈ us.flatMap hd, i ∈ s0.live) → OwnInv s0 →
    Hoare (· = s0) (releaseAll step us) (fun _ s => RelPost (us.flatMap hd) s0 s)
      (fun e _ => e = .fatal ∨ e = .fuel)
  | [], s0, _, _, _, _ => by
      rw [releaseAll]; exact Hoare.pure' fun s h => by subst h; exact relPost_nil _
  | u :: us, s0, hU, hnd, hl, ho => by
      rw [releaseAll]
      rw [List.flatMap_cons] at hnd hl ⊢
      have hnd2 := (List.nodup_append.mp hnd).2.1
      refine Hoare.bind' (hS u s0 (hU u (.head _)) (List.nodup_append.mp hnd).1
        (fun i hi => hl i (List.mem_append_left _ hi)) ho) fun q => Hoare.intro fun s1 h1 => ?_
      have ht := relPost_live_tail hnd hl h1
      cases q with
      | none => exact Hoare.post (releaseAll_liveG hS (fun u' hu' => hU u' (.tail _ hu')) hnd2 ht
          (h1.2.2 ho)) fun _ _ h => relPost_append h1 h
      | some q => exact Hoare.map' (Hoare.post (releaseUnwind_liveG hS (fun u' hu' => hU u' (.tail _ hu'))
          hnd2 ht (h1.2.2 ho)) fun _ _ h => relPost_append h1 h)

/-- The handle step releases a handle unit's handle. -/
theorem releaseId_stepLive {cx : Ctx} {U : RelUnit → Prop} {call : Fn → List Val → M (Option Panic)}
    (hc : ∀ fn vs, U (.call fn vs) → ∀ s0, (Val.handlesList vs).Nodup → (∀ i ∈ Val.handlesList vs, i ∈ s0.live) →
      OwnInv s0 → Hoare (· = s0) (call fn vs) (fun _ s => RelPost (Val.handlesList vs) s0 s)
        (fun e _ => e = .fatal ∨ e = .fuel)) :
    StepLive U RelUnit.handles (relStepOf cx call) := by
  intro u s0 hU hnd hl ho
  cases u with
  | handle i =>
      have hi : i ∈ s0.live := hl i (.head _)
      exact Hoare.conseq (releaseId_live (cx := cx) hi) (fun _ h => h)
        (fun _ _ h => by subst h; exact relPost_cons hi (relPost_nil _)) (fun _ _ h => .inl h)
  | call fn vs => exact hc fn vs hU s0 hnd hl ho

/-! ## The units of a value -/

theorem handlesList_fieldVals : ∀ fvs : List (String × Val), Val.handlesList (fieldVals fvs) = Val.handlesFields fvs
  | [] => rfl
  | (_, v) :: fs => by rw [fieldVals, Val.handlesList, Val.handlesFields, handlesList_fieldVals fs]

mutual
/-- A value's release units release exactly its handles, in order. -/
theorem relUnits_handles (p : Program) : ∀ v : Val, (Val.relUnits p v).flatMap RelUnit.handles = v.handles
  | .handle _ => by simp [Val.relUnits, Val.handles, RelUnit.handles]
  | .record r fvs => by
      rw [Val.relUnits, Val.handles]
      cases p.releaseFn r with
      | some fn => simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RelUnit.handles,
          handlesList_fieldVals]
      | none => exact relUnitsFields_handles p fvs
  | .tagged _ v => by rw [Val.relUnits, Val.handles]; exact relUnits_handles p v
  | .some v => by rw [Val.relUnits, Val.handles]; exact relUnits_handles p v
  | .closure _ v => by rw [Val.relUnits, Val.handles]; exact relUnits_handles p v
  | .iter v _ => by rw [Val.relUnits, Val.handles]; exact relUnits_handles p v
  | .list vs => by rw [Val.relUnits, Val.handles]; exact relUnitsList_handles p vs
  | .set vs => by rw [Val.relUnits, Val.handles]; exact relUnitsList_handles p vs
  | .map es => by rw [Val.relUnits, Val.handles]; exact relUnitsPairs_handles p es
  | .int _ | .dec .. | .flt .. | .bool _ | .lit .. | .none => by
      rw [Val.relUnits, Val.handles]; rfl

theorem relUnitsFields_handles (p : Program) : ∀ fs : List (String × Val),
    (Val.relUnitsFields p fs).flatMap RelUnit.handles = Val.handlesFields fs
  | [] => rfl
  | (_, v) :: fs => by
      rw [Val.relUnitsFields, Val.handlesFields, List.flatMap_append, relUnits_handles p v,
        relUnitsFields_handles p fs]

theorem relUnitsList_handles (p : Program) : ∀ vs : List Val,
    (Val.relUnitsList p vs).flatMap RelUnit.handles = Val.handlesList vs
  | [] => rfl
  | v :: vs => by
      rw [Val.relUnitsList, Val.handlesList, List.flatMap_append, relUnits_handles p v,
        relUnitsList_handles p vs]

theorem relUnitsPairs_handles (p : Program) : ∀ es : List (Val × Val),
    (Val.relUnitsPairs p es).flatMap RelUnit.handles = Val.handlesPairs es
  | [] => rfl
  | (k, v) :: es => by
      rw [Val.relUnitsPairs, Val.handlesPairs, List.flatMap_append, List.flatMap_append, relUnits_handles p k,
        relUnits_handles p v, relUnitsPairs_handles p es]
end

/-! ## Bound values stay bound: inversions of `Conformed` -/

theorem run_ok_bind_inv {α β : Type} {x : M α} {f : α → M β} {s s' : St} {c : β}
    (h : (ExceptT.run (x >>= f)).run s = (.ok c, s')) :
    ∃ a s1, (ExceptT.run x).run s = (.ok a, s1) ∧ (ExceptT.run (f a)).run s1 = (.ok c, s') := by
  rw [run_bind_eq'] at h
  revert h
  rcases (ExceptT.run x).run s with ⟨r, s1⟩
  cases r with
  | ok a => exact fun h => ⟨a, s1, rfl, h⟩
  | error e => intro h; cases h

theorem run_ok_map_inv {α β : Type} {x : M α} {g : α → β} {s : St} {a : α}
    (hg : ∀ a', g a' = g a → a' = a) (hx : StPres x) (h : (ExceptT.run (g <$> x)).run s = (.ok (g a), s)) :
    (ExceptT.run x).run s = (.ok a, s) := by
  rw [run_map_eq'] at h
  have hs := hx s
  revert h hs
  rcases (ExceptT.run x).run s with ⟨r, s1⟩
  cases r with
  | ok a' =>
      intro h _
      rw [hg a' (Except.ok.inj (Prod.mk.inj h).1), (Prod.mk.inj h).2]
  | error e => intro h; cases h

theorem mapM_conformed_inv {γ : Type} {f : γ → M γ} (hst : ∀ b, StPres (f b)) :
    ∀ {bs : List γ}, (∀ s, (ExceptT.run (bs.mapM f)).run s = (.ok bs, s)) →
      ∀ b ∈ bs, ∀ s, (ExceptT.run (f b)).run s = (.ok b, s)
  | [], _, b, hb => by cases hb
  | c :: bs, h, b, hb => by
      have key : ∀ s, (ExceptT.run (f c)).run s = (.ok c, s) ∧
          (ExceptT.run (bs.mapM f)).run s = (.ok bs, s) := by
        intro s
        have h1 := h s
        rw [List.mapM_cons] at h1
        obtain ⟨a, s1, ha, h2⟩ := run_ok_bind_inv h1
        obtain ⟨as, s2, has, h3⟩ := run_ok_bind_inv h2
        have e1 : s1 = s := by have := hst c s; rw [ha] at this; exact this
        have e2 : s2 = s1 := by have := StPres.mapM' hst bs s1; rw [has] at this; exact this
        have h4 : (Except.ok (a :: as) : Except Signal (List γ)) = .ok (c :: bs) := congrArg Prod.fst h3
        obtain ⟨rfl, rfl⟩ := List.cons.inj (Except.ok.inj h4)
        rw [e1] at ha; rw [e2, e1] at has
        exact ⟨ha, has⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact fun s => (key s).1
      · exact mapM_conformed_inv hst (fun s => (key s).2) b hb

theorem conformed_record {r : String} {fts : List (String × Ty)} {fvs : List (String × Val)}
    (h : Conformed (.record r fts) (.record r fvs)) : ConformedFields fts fvs := by
  intro s
  have h1 := h s
  simp only [conform, beq_self_eq_true, ↓reduceIte] at h1
  exact run_ok_map_inv (g := Val.record r) (fun _ e => by cases e; rfl) (conformFields_st _ _) h1

theorem conformedFields_cons {f : String} {t : Ty} {v : Val} {fts : List (String × Ty)}
    {fvs : List (String × Val)} (h : ConformedFields ((f, t) :: fts) ((f, v) :: fvs)) :
    Conformed t v ∧ ConformedFields fts fvs := by
  have key : ∀ s, (ExceptT.run (conform t v)).run s = (.ok v, s) ∧
      (ExceptT.run (conformFields fts fvs)).run s = (.ok fvs, s) := by
    intro s
    have h1 := h s
    simp only [conformFields, beq_self_eq_true, ↓reduceIte] at h1
    obtain ⟨a, s1, ha, h2⟩ := run_ok_bind_inv h1
    obtain ⟨as, s2, has, h3⟩ := run_ok_bind_inv h2
    have e1 : s1 = s := by have := conform_st t v s; rw [ha] at this; exact this
    have e2 : s2 = s1 := by have := conformFields_st fts fvs s1; rw [has] at this; exact this
    have h4 : (Except.ok ((f, a) :: as) : Except Signal (List (String × Val))) = .ok ((f, v) :: fvs) :=
      congrArg Prod.fst h3
    obtain ⟨h5, rfl⟩ := List.cons.inj (Except.ok.inj h4)
    obtain ⟨-, rfl⟩ := Prod.mk.inj h5
    rw [e1] at ha; rw [e2, e1] at has
    exact ⟨ha, has⟩
  exact ⟨fun s => (key s).1, fun s => (key s).2⟩

theorem conformMember_inv {tag : String} {v : Val} :
    ∀ {ms : List (String × Ty)} {t : Ty}, ms.lookup tag = some t →
      (∀ s, (ExceptT.run (conformMember tag v ms)).run s = (.ok v, s)) → Conformed t v
  | [], _, hl, _ => by simp at hl
  | (m, t') :: ms, t, hl, h => by
      by_cases hm : m = tag
      · subst hm
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl
        subst hl
        intro s; have := h s; simp only [conformMember, beq_self_eq_true, ↓reduceIte] at this; exact this
      · have e1 : (tag == m) = false := by simpa using Ne.symm hm
        have e2 : (m == tag) = false := by simpa using hm
        simp only [List.lookup_cons, e1] at hl
        exact conformMember_inv hl fun s => by have := h s; simp only [conformMember, e2] at this; exact this

/-! ## What a release call needs of its unit -/

/-- A release unit fit for its step: a handle; or a call of a declared `release` function of the
program with arguments of the parameters' shapes, those that carry a handle already bound to the
parameters' types. -/
def UnitOK (p : Program) : RelUnit → Prop
  | .handle _ => True
  | .call fn vs => fn ∈ p.fns ∧ fn.releases.isSome ∧
      All2 (fun (q : Param) v => WT p q.ty v ∧ (q.ty.hasHandle = true → Conformed q.ty v)) fn.params vs

theorem fieldsHaveHandle_of_lookup : ∀ {ms : List (String × Ty)} {tag : String} {t : Ty},
    ms.lookup tag = some t → t.hasHandle = true → fieldsHaveHandle ms = true
  | [], _, _, hl, _ => by simp at hl
  | (m, t') :: ms, tag, t, hl, hh => by
      by_cases hm : tag = m
      · subst hm; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl; subst hl
        simp [fieldsHaveHandle, hh]
      · have e : (tag == m) = false := by simpa using hm
        simp only [List.lookup_cons, e] at hl
        simp [fieldsHaveHandle, fieldsHaveHandle_of_lookup hl hh]

theorem releaseFn_some {p : Program} {r : String} {fn : Fn} (h : p.releaseFn r = some fn) :
    fn ∈ p.fns ∧ fn.releases = some r := by
  unfold Program.releaseFn at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem fields_all2 {p : Program} : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)} {ps : List Param},
    WTFields p fts fvs → (fieldsHaveHandle fts = true → ConformedFields fts fvs) → ps.map (·.ty) = fts.map (·.2) →
    All2 (fun (q : Param) v => WT p q.ty v ∧ (q.ty.hasHandle = true → Conformed q.ty v)) ps (fieldVals fvs)
  | _, _, [], .nil, _, _ => .nil
  | _, _, _ :: _, .nil, _, he => by simp at he
  | _, _, [], .cons _ _, _, he => by simp at he
  | _, _, q :: ps, .cons hw hws, hc, he => by
      simp only [List.map_cons, List.cons.injEq] at he
      rw [fieldVals]
      obtain ⟨he1, he2⟩ := he
      subst he1
      refine .cons ⟨hw, fun hh => ?_⟩ (fields_all2 hws (fun hf =>
        (conformedFields_cons (hc (by simp [fieldsHaveHandle, hf]))).2) he2)
      exact (conformedFields_cons (hc (by simp [fieldsHaveHandle, hh]))).1

theorem relTyFields_lookup {p : Program} : ∀ {ms : List (String × Ty)} {tag : String} {t : Ty},
    relTyFields p ms = true → ms.lookup tag = some t → relTyOk p t = true
  | [], _, _, _, hl => by simp at hl
  | (m, t') :: ms, tag, t, h, hl => by
      simp only [relTyFields, Bool.and_eq_true] at h
      by_cases hm : tag = m
      · subst hm; simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hl; subst hl; exact h.1
      · have e : (tag == m) = false := by simpa using hm
        simp only [List.lookup_cons, e] at hl
        exact relTyFields_lookup h.2 hl

theorem units_noRel {p : Program} (h : p.fns.all (·.releases.isNone) = true) (v : Val) :
    ∀ u ∈ Val.relUnits p v, UnitOK p u := by
  have hn : NoRelease p := fun fn hf => by
    have := List.all_eq_true.mp h fn hf; simpa using this
  intro u hu
  rw [relUnits_noRel hn] at hu
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
  trivial

/-- A group member holds a handle when its closed definition does. -/
theorem hasHandle_named_of_unfold {n : String} {g : List (String × Ty)} {u : Ty}
    (hu : (Ty.named n g).unfold = some u) (h : u.hasHandle = true) : (Ty.named n g).hasHandle = true := by
  cases hh : (Ty.named n g).hasHandle
  · rw [Ty.unfold_hasHandle hu hh] at h; exact h
  · rfl

theorem conformed_named_record {n nm : String} {g fts : List (String × Ty)} {fvs : List (String × Val)}
    (hl : g.lookup n = some (.record nm fts)) (h : Conformed (.named n g) (.record nm fvs)) :
    ConformedFields (Ty.closeFields g fts) fvs := by
  intro s
  have h1 := h s
  simp only [conform, hl, beq_self_eq_true, ↓reduceIte] at h1
  exact run_ok_map_inv (g := Val.record nm) (fun _ e => by cases e; rfl) (conformFields_st _ _) h1

theorem conformed_named_union {n nm tag : String} {g mems : List (String × Ty)} {v : Val}
    (hl : g.lookup n = some (.union nm mems)) (h : Conformed (.named n g) (.tagged tag v)) :
    ∀ s, (ExceptT.run (conformMember tag v (Ty.closeFields g mems))).run s = (.ok v, s) := by
  intro s
  have h1 := h s
  simp only [conform, hl] at h1
  exact run_ok_map_inv (g := Val.tagged tag) (fun _ e => by cases e; rfl) (conformMember_st _ _ _) h1

/-- Rebinding the payload moved from a conformed wrapper adds no range check. -/
theorem splitOwner_conformed {t a : Ty} {v w : Val}
    (hc : Conformed t v) (h : splitOwner t v = some (.inl (a, w))) : Conformed a w := by
  rcases splitOwner_success_shape h with ⟨rfl, rfl⟩ | ⟨nm, et, rfl, rfl⟩
  · intro s
    have h' := hc s
    rw [conform] at h'
    exact run_ok_map_inv (g := Val.some) (fun _ e => by cases e; rfl) (conform_st _ _) h'
  · have hc' : Conformed (.record "Ok" [("value", a)]) (.record "Ok" [("value", w)]) := by
      intro s
      have h' := hc s
      simp only [conform, conformMember, beq_self_eq_true, ↓reduceIte] at h'
      have hrec : conform (.record "Ok" [("value", a)]) (.record "Ok" [("value", w)]) =
          Val.record "Ok" <$> conformFields [("value", a)] [("value", w)] := by
        rw [conform]; simp
      rw [← hrec] at h'
      exact run_ok_map_inv (g := Val.tagged "Ok") (fun _ e => by cases e; rfl) (conform_st _ _) h'
    exact (conformedFields_cons (conformed_record hc')).1

/-- A well-typed transit wrapper always selects an arm, whose payload remains typed. -/
theorem splitOwner_typed {p : Program} {t a : Ty} {et : Option Ty} {v : Val}
    (ht : fallibleOwner t = some (a, et)) (hw : WT p t v) :
    (∃ w, splitOwner t v = some (.inl (a, w)) ∧ WT p a w) ∨
      ((et = none ∧ splitOwner t v = some (.inr none)) ∨
        ∃ e w, et = some e ∧ splitOwner t v = some (.inr (some w)) ∧ WT p e w) := by
  rcases fallibleOwner_shape ht with ⟨rfl, rfl⟩ | ⟨nm, e, rfl, rfl⟩
  · cases hw with
    | none => exact .inr (.inl ⟨rfl, rfl⟩)
    | some h => exact .inl ⟨_, rfl, h⟩
  · cases hw with
    | union htag hp =>
        rename_i tag u v
        simp only [List.lookup_cons] at htag
        split at htag
        · rename_i h
          have htag' : tag = "Ok" := by simpa using h
          subst htag'
          cases htag
          cases hp with
          | record fields =>
              cases fields with
              | cons h rest =>
                  cases rest
                  exact .inl ⟨_, rfl, h⟩
        · split at htag
          · rename_i h
            have htag' : tag = "Err" := by simpa using h
            subst htag'
            cases htag
            cases hp with
            | record fields =>
                cases fields with
                | cons h rest =>
                    cases rest
                    exact .inr (.inr ⟨_, _, rfl, rfl, h⟩)
          · simp at htag

mutual
/-- **Every release unit of a bound value is fit for its step**, when its type's records are released
by their own `release` (`relTyOk`). -/
theorem relUnits_ok {p : Program} : ∀ (v : Val) {t : Ty}, relTyOk p t = true → WT p t v →
    (t.hasHandle = true → Conformed t v) →
    ∀ u ∈ Val.relUnits p v, UnitOK p u
  | .handle _, _, _, _, _, u, hu => by
      simp only [Val.relUnits, List.mem_singleton] at hu; subst hu; trivial
  | .record r fvs, _, ht, hw, hc, u, hu => by
      cases hw with
      | record hws =>
        have hcf : fieldsHaveHandle _ = true → ConformedFields _ fvs := fun hh =>
          conformed_record (hc (by simpa [Ty.hasHandle] using hh))
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        cases hf : p.releaseFn r with
        | some fn =>
            rw [hf] at hu ht
            simp only [List.mem_singleton] at hu; subst hu
            obtain ⟨hm, hr⟩ := releaseFn_some hf
            exact ⟨hm, by rw [hr]; rfl, fields_all2 hws hcf (by simpa using ht)⟩
        | none =>
            rw [hf] at hu ht
            exact relUnitsFields_ok fvs ht hws hcf u hu
      | namedRecord hl hws =>
        -- a recursive group's member (#897): its definition closed with the group, a record
        rename_i g' fts'
        have hun := unfold_of_record hl
        have ht' := relTyOk_unfold ht hun
        have hcf : fieldsHaveHandle (Ty.closeFields g' fts') = true → ConformedFields (Ty.closeFields g' fts') fvs :=
          fun hh => conformed_named_record hl (hc (hasHandle_named_of_unfold hun (by simpa [Ty.hasHandle] using hh)))
        simp only [relTyOk] at ht'
        rw [Val.relUnits] at hu
        cases hf : p.releaseFn r with
        | some fn =>
            rw [hf] at hu ht'
            simp only [List.mem_singleton] at hu; subst hu
            obtain ⟨hm, hr⟩ := releaseFn_some hf
            exact ⟨hm, by rw [hr]; rfl, fields_all2 hws hcf (by simpa using ht')⟩
        | none =>
            rw [hf] at hu ht'
            exact relUnitsFields_ok fvs ht' hws hcf u hu
  | .tagged tag v, _, ht, hw, hc, u, hu => by
      cases hw with
      | union hl hw' =>
        rename_i mems t'
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        have hc' : t'.hasHandle = true → Conformed t' v := fun hh => conformMember_inv hl fun s => by
          have h1 := hc (by simpa [Ty.hasHandle] using fieldsHaveHandle_of_lookup hl hh) s
          simp only [conform] at h1
          exact run_ok_map_inv (g := Val.tagged tag) (fun _ e => by cases e; rfl) (conformMember_st _ _ _) h1
        exact relUnits_ok v (relTyFields_lookup ht hl) hw' hc' u hu
      | namedUnion hl hm hw' =>
        have hun := unfold_of_union hl
        have ht' := relTyOk_unfold ht hun
        simp only [relTyOk] at ht'
        rw [Val.relUnits] at hu
        rename_i g' mems' t'
        have hc' : t'.hasHandle = true → Conformed t' v := fun hh => conformMember_inv hm
          (conformed_named_union hl (hc (hasHandle_named_of_unfold hun (by
            simpa [Ty.hasHandle] using fieldsHaveHandle_of_lookup hm hh))))
        exact relUnits_ok v (relTyFields_lookup ht' hm) hw' hc' u hu
  | .some v, _, ht, hw, hc, u, hu => by
      cases hw with
      | some hw' =>
        rename_i t'
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        have hc' : t'.hasHandle = true → Conformed t' v := fun hh s => by
          have h1 := hc (by simpa [Ty.hasHandle] using hh) s
          simp only [conform] at h1
          exact run_ok_map_inv (g := Val.some) (fun _ e => by cases e; rfl) (conform_st _ _) h1
        exact relUnits_ok v ht hw' hc' u hu
  | .closure _ v, _, ht, hw, _, u, hu => by
      cases hw with
      | fn => exact units_noRel (by simpa [relTyOk] using ht) _ u hu
  | .iter v k, _, ht, hw, hc, u, hu => by
      cases hw with
      | iterList hw' =>
        rename_i t'
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        have hc' : (Ty.list t').hasHandle = true → Conformed (.list t') v := fun hh => by
          obtain ⟨xs, rfl, _⟩ := WT.list_inv hw'
          have hm : ∀ s, (ExceptT.run (xs.mapM (conform t'))).run s = (.ok xs, s) := fun s => by
            have h1 := hc (by simpa [Ty.hasHandle] using hh) s
            simp only [conform] at h1
            exact run_ok_map_inv (g := fun ys => Val.iter (.list ys) k) (fun _ e => by cases e; rfl)
              (StPres.mapM' (fun a => conform_st _ a) _) h1
          intro s
          simp only [conform]
          rw [run_map_eq', hm s]
        exact relUnits_ok v (t := .list t') (by simpa [relTyOk] using ht) hw' hc' u hu
  | .list vs, _, ht, hw, hc, u, hu => by
      cases hw with
      | list hw' =>
        rename_i t'
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        have hm : t'.hasHandle = true → ∀ s, (ExceptT.run (vs.mapM (conform t'))).run s = (.ok vs, s) :=
          fun hh s => by
          have h1 := hc (by simpa [Ty.hasHandle] using hh) s
          simp only [conform] at h1
          exact run_ok_map_inv (g := Val.list) (fun _ e => by cases e; rfl)
            (StPres.mapM' (fun a => conform_st _ a) _) h1
        exact relUnitsList_ok vs ht hw' (fun hh => mapM_conformed_inv (fun a => conform_st _ a) (hm hh)) u hu
  | .set vs, _, ht, hw, hc, u, hu => by
      cases hw with
      | set hw' =>
        rename_i t'
        simp only [relTyOk] at ht
        rw [Val.relUnits] at hu
        have hm : t'.hasHandle = true → ∀ s, (ExceptT.run (vs.mapM (conform t'))).run s = (.ok vs, s) :=
          fun hh s => by
          have h1 := hc (by simpa [Ty.hasHandle] using hh) s
          simp only [conform] at h1
          exact run_ok_map_inv (g := Val.set) (fun _ e => by cases e; rfl)
            (StPres.mapM' (fun a => conform_st _ a) _) h1
        exact relUnitsList_ok vs ht hw' (fun hh => mapM_conformed_inv (fun a => conform_st _ a) (hm hh)) u hu
  | .map es, _, ht, hw, hc, u, hu => by
      cases hw with
      | map hk hv =>
        rename_i kt vt
        simp only [relTyOk, Bool.and_eq_true] at ht
        rw [Val.relUnits] at hu
        have hst : ∀ kv : Val × Val, StPres (do pure ((← conform kt kv.1), (← conform vt kv.2)) : M (Val × Val)) :=
          fun kv => StPres.bind' (conform_st _ _) fun _ => StPres.bind' (conform_st _ _) fun _ => StPres.pure' _
        have hm : (Ty.map kt vt).hasHandle = true →
            ∀ s, (ExceptT.run (es.mapM fun kv => do pure ((← conform kt kv.1), (← conform vt kv.2)))).run s
            = (.ok es, s) := fun hh s => by
          have h1 := hc hh s
          simp only [conform] at h1
          exact run_ok_map_inv (g := Val.map) (fun _ e => by cases e; rfl) (StPres.mapM' hst _) h1
        have hkv : (Ty.map kt vt).hasHandle = true → ∀ kv ∈ es, Conformed kt kv.1 ∧ Conformed vt kv.2 := by
          intro hh kv hkv
          have hpair := mapM_conformed_inv hst (hm hh)
          have key : ∀ s, (ExceptT.run (conform kt kv.1)).run s = (.ok kv.1, s) ∧
              (ExceptT.run (conform vt kv.2)).run s = (.ok kv.2, s) := by
            intro s
            have h1 := hpair kv hkv s
            obtain ⟨a, s1, ha, h2⟩ := run_ok_bind_inv h1
            obtain ⟨b, s2, hb, h3⟩ := run_ok_bind_inv h2
            have e1 : s1 = s := by have := conform_st kt kv.1 s; rw [ha] at this; exact this
            have e2 : s2 = s1 := by have := conform_st vt kv.2 s1; rw [hb] at this; exact this
            have h4 : (Except.ok (a, b) : Except Signal (Val × Val)) = .ok kv := congrArg Prod.fst h3
            have h5 := Except.ok.inj h4
            subst h5
            rw [e1] at ha; rw [e2, e1] at hb
            exact ⟨ha, hb⟩
          exact ⟨fun s => (key s).1, fun s => (key s).2⟩
        exact relUnitsPairs_ok es ht.1 ht.2 hk hv
          (fun hh kv h => (hkv (by simp [Ty.hasHandle, hh]) kv h).1)
          (fun hh kv h => (hkv (by simp [Ty.hasHandle, hh]) kv h).2) u hu
  | .int _, _, _, _, _, u, hu | .dec .., _, _, _, _, u, hu | .flt .., _, _, _, _, u, hu
  | .bool _, _, _, _, _, u, hu | .lit .., _, _, _, _, u, hu
  | .none, _, _, _, _, u, hu => by simp [Val.relUnits] at hu

theorem relUnitsFields_ok {p : Program} : ∀ (fvs : List (String × Val)) {fts : List (String × Ty)},
    relTyFields p fts = true → WTFields p fts fvs → (fieldsHaveHandle fts = true → ConformedFields fts fvs) →
    ∀ u ∈ Val.relUnitsFields p fvs, UnitOK p u
  | [], _, _, _, _, u, hu => by simp [Val.relUnitsFields] at hu
  | (f, v) :: fvs, _, ht, hw, hc, u, hu => by
      cases hw with
      | cons hw1 hws =>
        simp only [relTyFields, Bool.and_eq_true] at ht
        rw [Val.relUnitsFields, List.mem_append] at hu
        rcases hu with hu | hu
        · exact relUnits_ok v ht.1 hw1 (fun hh => (conformedFields_cons (hc (by simp [fieldsHaveHandle, hh]))).1) u hu
        · exact relUnitsFields_ok fvs ht.2 hws
            (fun hh => (conformedFields_cons (hc (by simp [fieldsHaveHandle, hh]))).2) u hu

theorem relUnitsList_ok {p : Program} : ∀ (vs : List Val) {t : Ty}, relTyOk p t = true →
    (∀ w ∈ vs, WT p t w) → (t.hasHandle = true → ∀ w ∈ vs, Conformed t w) → ∀ u ∈ Val.relUnitsList p vs, UnitOK p u
  | [], _, _, _, _, u, hu => by simp [Val.relUnitsList] at hu
  | v :: vs, _, ht, hw, hc, u, hu => by
      rw [Val.relUnitsList, List.mem_append] at hu
      rcases hu with hu | hu
      · exact relUnits_ok v ht (hw v (.head _)) (fun hh => hc hh v (.head _)) u hu
      · exact relUnitsList_ok vs ht (fun w h => hw w (.tail _ h)) (fun hh w h => hc hh w (.tail _ h)) u hu

theorem relUnitsPairs_ok {p : Program} : ∀ (es : List (Val × Val)) {kt vt : Ty}, relTyOk p kt = true →
    relTyOk p vt = true → (∀ kv ∈ es, WT p kt kv.1) → (∀ kv ∈ es, WT p vt kv.2) →
    (kt.hasHandle = true → ∀ kv ∈ es, Conformed kt kv.1) → (vt.hasHandle = true → ∀ kv ∈ es, Conformed vt kv.2) →
    ∀ u ∈ Val.relUnitsPairs p es, UnitOK p u
  | [], _, _, _, _, _, _, _, _, u, hu => by simp [Val.relUnitsPairs] at hu
  | (k, v) :: es, _, _, hkt, hvt, hk, hv, hck, hcv, u, hu => by
      rw [Val.relUnitsPairs, List.mem_append, List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · exact relUnits_ok k hkt (hk _ (.head _)) (fun hh => hck hh _ (.head _)) u hu
      · exact relUnits_ok v hvt (hv _ (.head _)) (fun hh => hcv hh _ (.head _)) u hu
      · exact relUnitsPairs_ok es hkt hvt (fun kv h => hk kv (.tail _ h)) (fun kv h => hv kv (.tail _ h))
          (fun hh kv h => hck hh kv (.tail _ h)) (fun hh kv h => hcv hh kv (.tail _ h)) u hu
end

/-! ## Statements that release -/

mutual
/-- With no release function, every definition of a recursive group is read `relTyG`-ok. -/
theorem relTyG_noRel {p : Program} (h : NoRelease p) (g : List (String × Ty)) : ∀ t : Ty, relTyG p g t = true
  | .record r fts => by simp only [relTyG, h.releaseFn r]; exact relFieldsG_noRel h g fts
  | .union _ ms => by simp only [relTyG]; exact relFieldsG_noRel h g ms
  | .named _ [] => by simp [relTyG]
  | .named _ (m :: g') => by simp only [relTyG]; exact relFieldsG_noRel h (m :: g') (m :: g')
  | .opt t | .list t | .set t | .iter t => by simp only [relTyG]; exact relTyG_noRel h g t
  | .map k v => by simp only [relTyG, relTyG_noRel h g k, relTyG_noRel h g v, Bool.and_self]
  | .fn .. => by simp only [relTyG]; exact List.all_eq_true.mpr fun fn hf => by simp [h fn hf]
  | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum .. | .handle _
  | .position _ | .opaque .. | .enumSub .. => by simp [relTyG]
theorem relFieldsG_noRel {p : Program} (h : NoRelease p) (g : List (String × Ty)) :
    ∀ fs : List (String × Ty), relFieldsG p g fs = true
  | [] => rfl
  | (_, t) :: fs => by simp only [relFieldsG, relTyG_noRel h g t, relFieldsG_noRel h g fs, Bool.and_self]
end

mutual
/-- With no release function, every type's records release themselves. -/
theorem relTyOk_noRel {p : Program} (h : NoRelease p) : ∀ t : Ty, relTyOk p t = true
  | .record r fts => by simp only [relTyOk, h.releaseFn r]; exact relTyFields_noRel h fts
  | .union _ ms => by simp only [relTyOk]; exact relTyFields_noRel h ms
  | .opt t => by simp only [relTyOk]; exact relTyOk_noRel h t
  | .list t => by simp only [relTyOk]; exact relTyOk_noRel h t
  | .set t => by simp only [relTyOk]; exact relTyOk_noRel h t
  | .iter t => by simp only [relTyOk]; exact relTyOk_noRel h t
  | .map k v => by simp only [relTyOk, relTyOk_noRel h k, relTyOk_noRel h v, Bool.and_self]
  | .named _ g => by simp only [relTyOk]; exact relFieldsG_noRel h g g
  | .fn .. => by simp only [relTyOk]; exact List.all_eq_true.mpr fun fn hf => by simp [h fn hf]
  | .range .. | .integral | .decimal .. | .float .. | .boolean | .enum .. | .handle _
  | .position _ | .opaque .. | .enumSub .. => by simp [relTyOk]
theorem relTyFields_noRel {p : Program} (h : NoRelease p) : ∀ fs : List (String × Ty), relTyFields p fs = true
  | [] => rfl
  | (_, t) :: fs => by simp only [relTyFields, relTyOk_noRel h t, relTyFields_noRel h fs, Bool.and_self]
end

section simple3
variable {cx : Ctx} {n : Nat}

/-- **`release h`**: every unit of the owner's value released (a handle's oracle step, a record's
declared `release` call), the owner dead whether or not a release panics. -/
theorem stmt1_release {fc : FnCx} {Γ : Env} {s : St} {L : List HandleId} {h : String} {r : Option Env}
    (ihR : StepLive (UnitOK cx.prog) RelUnit.handles (relStepOf cx (callRelease cx n)))
    (hrt : ∀ vi, Γ.lookup h = some vi → relTyOk cx.prog vi.ty = true)
    (hs : TInvN cx.prog Γ s L) (hc : checkStmt fc Γ (.release h) = .ok r) :
    TPost cx.prog fc Γ L [.release h] r ((ExceptT.run (execStmt cx (n + 1) (.release h))).run s) := by
  have hc0 := hc
  simp only [checkStmt, except_bind_eq_ok] at hc
  obtain ⟨vi, hlv, hc⟩ := hc
  obtain ⟨hl, hd⟩ := lookupVar_ok hlv
  have hrt0 := checkRelease_relTy hc0 vi hl
  -- `Check` releases only an owner that lends nothing to an iteration in scope (R-15-WITH-17)
  have hrl : Env.lentFrom Γ h = false ∧ vi.role = .withOwner := by
    cases hrr : (!Γ.lentFrom h && vi.role == .withOwner)
    · simp [hrr, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hc
    · simpa using hrr
  obtain ⟨hlf, hr⟩ := hrl
  have hlp : fc.lentParam h = false := by
    cases hq : fc.lentParam h
    · rfl
    · simp [hq, hlf, hr, fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hc
  simp only [hr, hrt0, hlf, hlp, Bool.not_false, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    except_pure_eq_ok] at hc
  subst hc
  obtain ⟨b, hb⟩ := hs.inEnv hl
  have hB := hs.bind h vi b hl hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hB.live hd)
  have hil : ∀ i ∈ v.handles, i ∈ s.live := hs.einv.hlive h vi b v hl hd hb hv
  have hnd := hs.owned_nodup hl hr hb hv
  have hU : ∀ u ∈ v.relUnits cx.prog, UnitOK cx.prog u :=
    relUnits_ok v (hrt vi hl) (hB.wt (.inl hd) v hv) (fun _ => hB.conf hr v hv)
  rw [execStmt]
  apply tpost_of_hoare
  refine Hoare.bind' (lookup_live hb).anyE fun b' => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst s1; subst b'
  simp only [hv]
  have hbt : b.ty = some vi.ty := hB.typed (VarInfo.typedB_of_role (by rw [hr]; decide))
  have hhh := ((hs.wf h vi hl).owner hr).1
  rw [if_pos (by rw [hbt]; simp [hhh])]
  refine Hoare.bind' (Hoare.conseq (releaseAll_liveG ihR hU (by rw [relUnits_handles]; exact hnd)
    (by rw [relUnits_handles]; exact hil) hs.ownInv) (fun _ h => h) (fun _ _ h => h)
    (fun e _ h => by rcases h with rfl | rfl <;> trivial)) fun q =>
    Hoare.intro fun s2 ⟨he2, hp2, ho2⟩ => ?_
  rw [relUnits_handles] at hp2
  refine Hoare.bind' setVal_eq.anyE fun _ => Hoare.intro fun s3 h3 => ?_
  subst h3
  have hA : AtP cx.prog [.release h] Γ L (Γ.modify h fun vi => { vi with dead := true })
      { s2 with env := updateEnv h (fun b => { b with val := none }) s2.env } := by
    refine ⟨TInvN.release hs hl hr hlf hb hv (by simp only [he2]) hp2 (ho2 hs.ownInv), ?_, ?_⟩
    · exact ext_release (Ext.refl _ Γ) hs.nd hl hr (by simp [Kof, ownersTouched, flattenBlock, Stmt.flatten])
    · intro y vi' hy hΓ
      have := isSome_iff_mem.mpr ((same_modify Γ h (f := fun vi => { vi with dead := true })
        fun _ => ⟨rfl, rfl⟩).same_names ▸ mem_names_of_lookup hy)
      rw [hΓ] at this; cases this
  cases q with
  | none => exact Hoare.pure' fun _ h => by subst h; exact ⟨_, rfl, hA⟩
  | some p => exact Hoare.throw' fun _ h => by subst h; exact ⟨_, hA⟩

end simple3

end Core
