/-
Featherweight Brava — binding is sound (towards T7).

Obligation 1: binding a value to a range or bounded decimal type stays in
range. `bindTo t a = ok a'` is the analysis's check; `conform t v` (then
`checkPos t v`) is the run's. If `a` admits `v`, the run raises no
`RangeOverflow`, and the value it binds is admitted by `a'` and is a value of
`t` (`HasTy`). Also `topOf t` admits every value of `t` that fits.
-/
import Featherweight.RefineSound

namespace Core

open Core.Proof

/-! ## `conform` -/

theorem normFloat_idem {b b' : UInt64} (h : normFloat b = some b') : normFloat b' = some b' := by
  unfold normFloat at h ⊢
  split at h
  · cases h
  · split at h
    · cases h; decide
    · cases h; simp [*]

/-- `mapM` relating each result to its argument. -/
theorem Hoare.mapM2 {α β : Type} {l : List α} {f : α → M β} {I : St → Prop} {E : Signal → St → Prop}
    {R : α → β → Prop} (hf : ∀ a ∈ l, Hoare I (f a) (fun b s => I s ∧ R a b) E) :
    Hoare I (l.mapM f) (fun bs s => I s ∧ All2 R l bs) E := by
  induction l with
  | nil => exact Hoare.pure' fun _ h => ⟨h, .nil⟩
  | cons a l ih =>
      simp only [List.mapM_cons]
      refine Hoare.bind' (hf a (List.mem_cons_self ..)) fun b => ?_
      refine Hoare.bind' (Hoare.keep (R := R a b) (ih fun a ha => hf a (List.mem_cons_of_mem _ ha))) fun bs => ?_
      exact Hoare.pure' fun _ ⟨⟨hs, hbs⟩, hb⟩ => ⟨hs, .cons hb hbs⟩

theorem All2.eq_of {l : List α} {bs : List α} {R : α → α → Prop} (hr : ∀ a b, R a b → b = a) :
    All2 R l bs → bs = l
  | .nil => rfl
  | .cons h t => by rw [hr _ _ h, All2.eq_of hr t]

theorem All2.mem_right {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs →
    ∀ b ∈ bs, ∃ a ∈ as, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons r rs, b, h => by
      cases h with
      | head => exact ⟨_, List.mem_cons_self .., r⟩
      | tail _ h =>
          obtain ⟨a, ha, hr⟩ := rs.mem_right b h
          exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- What `conform` guarantees. On success: the result is a value of `t`
when `t` has no position in it, and on an unchecked type it is the value
itself. On an abrupt end: an unchecked type never raises `RangeOverflow`
(only ranges, decimals and floats are range-checked). The state is
unchanged. -/
def ConformOk (t : Ty) (v v' : Val) : Prop :=
  (t.hasPosition = false → HasTy t v') ∧ (t.checked = false → v' = v)

def ConformErr (t : Ty) (e : Signal) : Prop :=
  t.checked = false → e ≠ .panic (.runtime .rangeOverflow)

/-- A stateless computation (#897) keeps the state; what it returns or raises is any value or
signal. -/
theorem Hoare.stateless' {α : Type} {x : M α} {s0 : St} {Q : α → Prop} {E : Signal → Prop}
    (h : Stateless x) (hq : ∀ a, Q a) (he : ∀ e, E e) :
    Hoare (· = s0) x (fun a s => s = s0 ∧ Q a) (fun e s => s = s0 ∧ E e) := by
  intro s hs; obtain ⟨r, hr⟩ := h; rw [hr s]; cases r
  · exact ⟨hs, he _⟩
  · exact ⟨hs, hq _⟩

macro "cleaf" : tactic => `(tactic| first
  | exact Hoare.stuck' fun _ h => ⟨h, fun _ e => by cases e⟩
  | exact Hoare.raise' fun _ h => ⟨h, fun hc => by simp [Ty.checked] at hc⟩)

mutual
theorem conform_spec : ∀ (t : Ty) (v : Val) (s0 : St),
    Hoare (· = s0) (conform t v) (fun v' s => s = s0 ∧ ConformOk t v v') (fun e s => s = s0 ∧ ConformErr t e)
  | t, v, s0 => by
    unfold conform
    split
    · -- range
      split
      · rename_i hr
        exact Hoare.pure' fun _ h => ⟨h, fun _ => .range hr.1 hr.2.1 hr.2.2, fun hc => by simp [Ty.checked] at hc⟩
      · cleaf
    · exact Hoare.pure' fun _ h => ⟨h, fun _ => .integral _, fun _ => rfl⟩
    · -- decimal
      split
      · cleaf
      · split
        · rename_i nm p lo hi _ u q hpq hr
          have : p = q := by simpa using hpq
          subst this
          exact Hoare.pure' fun _ h => ⟨h, fun _ => .decimal hr.1 hr.2, fun hc => by simp [Ty.checked] at hc⟩
        · cleaf
    · -- float
      split
      · cleaf
      · rename_i nm d lo hi _ f b hf
        have hf : f = Fmt.ofDigits d := by simpa using hf
        subst hf
        split
        · rename_i b' hb
          split
          · rename_i hr
            exact Hoare.pure' fun _ h => ⟨h, fun _ => .float (normFloat_idem hb) hr.1 hr.2,
              fun hc => by simp [Ty.checked] at hc⟩
          · cleaf
        · cleaf
    · exact Hoare.pure' fun _ h => ⟨h, fun _ => .boolean _, fun _ => rfl⟩
    · -- enumeration
      split
      · rename_i nm lits e o hc
        obtain ⟨hn, ho⟩ := hc
        have : nm = e := by simpa using hn
        subst this
        exact Hoare.pure' fun _ h => ⟨h, fun _ => .enum ho, fun _ => rfl⟩
      · cleaf
    · -- record
      split
      · rename_i name fts m fvs hnm
        have : name = m := by simpa using hnm
        subst this
        refine Hoare.map' (Hoare.conseq (conformFields_spec fts fvs s0) (fun _ h => h)
          (fun fvs' _ ⟨e, h1, h2⟩ => ⟨e, fun hp => .record (h1 (by simpa [Ty.hasPosition] using hp)),
            fun hc => by rw [h2 (by simpa [Ty.checked] using hc)]⟩)
          (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simpa [Ty.checked] using hc)⟩))
      · cleaf
    · -- union
      rename_i nm mems tag p
      refine Hoare.map' (Hoare.conseq (conformMember_spec tag p mems s0) (fun _ h => h)
        (fun v' _ ⟨e, h1, h2⟩ => ⟨e, fun hp => by
            obtain ⟨t, ht, hv⟩ := h1 (by simpa [Ty.hasPosition] using hp)
            exact .union ht hv,
          fun hc => by rw [h2 (by simpa [Ty.checked] using hc)]⟩)
        (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simpa [Ty.checked] using hc)⟩))
    · -- a member of a recursive group (#897) whose definition is a record: its fields, closed
      -- with the group (the recursion is on the value)
      rename_i n g m fvs
      split
      · rename_i name fts hl
        split
        · rename_i hnm
          have : name = m := by simpa using hnm
          subst this
          refine Hoare.map' (Hoare.conseq (conformFields_spec (Ty.closeFields g fts) fvs s0) (fun _ h => h)
            (fun fvs' _ ⟨e, h1, _⟩ => ⟨e, fun hp =>
                .namedRecord hl (h1 (named_fields_noPosition (by simpa [Ty.hasPosition] using hp) hl)),
              fun hc => by simp [Ty.checked] at hc⟩)
            (fun _ _ ⟨e, _⟩ => ⟨e, fun hc => by simp [Ty.checked] at hc⟩))
        · cleaf
      · cleaf
    · -- a member of a recursive group whose definition is a union
      rename_i n g tag p
      split
      · rename_i nm mems hl
        refine Hoare.map' (Hoare.conseq (conformMember_spec tag p (Ty.closeFields g mems) s0) (fun _ h => h)
          (fun v' _ ⟨e, h1, _⟩ => ⟨e, fun hp => by
              obtain ⟨t, ht, hv⟩ := h1 (named_members_noPosition (by simpa [Ty.hasPosition] using hp) hl)
              exact .namedUnion hl ht hv,
            fun hc => by simp [Ty.checked] at hc⟩)
          (fun _ _ ⟨e, _⟩ => ⟨e, fun hc => by simp [Ty.checked] at hc⟩))
      · cleaf
    · exact Hoare.pure' fun _ h => ⟨h, fun _ => .none _, fun _ => rfl⟩
    · -- present
      rename_i t w
      refine Hoare.map' (Hoare.conseq (conform_spec t w s0) (fun _ h => h)
        (fun w' _ ⟨e, h1, h2⟩ => ⟨e, fun hp => .some (h1 (by simpa [Ty.hasPosition] using hp)),
          fun hc => by rw [h2 (by simpa [Ty.checked] using hc)]⟩)
        (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simpa [Ty.checked] using hc)⟩))
    · -- list
      rename_i t vs
      refine Hoare.map' (Hoare.conseq (Hoare.mapM2 (I := (· = s0)) (R := ConformOk t)
          fun w _ => Hoare.conseq (conform_spec t w s0) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h))
        (fun _ h => h)
        (fun vs' _ ⟨e, h⟩ => ⟨e, fun hp => .list fun w' hw' => by
            obtain ⟨w, _, hr⟩ := h.mem_right w' hw'
            exact hr.1 (by simpa [Ty.hasPosition] using hp),
          fun hc => by rw [All2.eq_of (fun a b hr => hr.2 (by simpa [Ty.checked] using hc)) h]⟩)
        (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simpa [Ty.checked] using hc)⟩))
    · -- set
      rename_i t vs
      refine Hoare.map' (Hoare.conseq (Hoare.mapM2 (I := (· = s0)) (R := ConformOk t)
          fun w _ => Hoare.conseq (conform_spec t w s0) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h))
        (fun _ h => h)
        (fun vs' _ ⟨e, h⟩ => ⟨e, fun hp => .set fun w' hw' => by
            obtain ⟨w, _, hr⟩ := h.mem_right w' hw'
            exact hr.1 (by simpa [Ty.hasPosition] using hp),
          fun hc => by rw [All2.eq_of (fun a b hr => hr.2 (by simpa [Ty.checked] using hc)) h]⟩)
        (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simpa [Ty.checked] using hc)⟩))
    · -- map
      rename_i k vt es
      have errK : ∀ e s, s = s0 ∧ ConformErr k e → s = s0 ∧ ConformErr (.map k vt) e :=
        fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simp [Ty.checked] at hc; exact hc.1)⟩
      have errV : ∀ e s, s = s0 ∧ ConformErr vt e → s = s0 ∧ ConformErr (.map k vt) e :=
        fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simp [Ty.checked] at hc; exact hc.2)⟩
      refine Hoare.map' (Hoare.post (Hoare.mapM2 (I := (· = s0))
          (R := fun kv kv' => ConformOk k kv.1 kv'.1 ∧ ConformOk vt kv.2 kv'.2) fun kv _ => ?_) ?_)
      · refine Hoare.bind' (Hoare.conseq (conform_spec k kv.1 s0) (fun _ h => h) (fun _ _ h => h) errK) fun k' => ?_
        refine Hoare.bind' (Hoare.conseq (Hoare.keep (R := ConformOk k kv.1 k') (conform_spec vt kv.2 s0))
          (fun _ h => h) (fun _ _ h => h) errV) fun v' => ?_
        exact Hoare.pure' fun _ ⟨⟨e, hv⟩, hk⟩ => ⟨e, hk, hv⟩
      · intro es' _ ⟨e, h⟩
        refine ⟨e, fun hp => ?_, fun hc => ?_⟩
        · simp [Ty.hasPosition] at hp
          exact .map (fun kv' hkv => by
              obtain ⟨kv, _, hr⟩ := h.mem_right kv' hkv
              exact hr.1.1 hp.1)
            (fun kv' hkv => by
              obtain ⟨kv, _, hr⟩ := h.mem_right kv' hkv
              exact hr.2.1 hp.2)
        · simp [Ty.checked] at hc
          rw [All2.eq_of (fun a b hr => Prod.ext (hr.1.2 hc.1) (hr.2.2 hc.2)) h]
    · exact Hoare.pure' fun _ h => ⟨h, fun hp => by simp [Ty.hasPosition] at hp, fun _ => rfl⟩
    · -- a closure: its environment holds no handle
      split
      · rename_i he
        exact Hoare.pure' fun _ h => ⟨h, fun _ => .fn (by simpa using he), fun _ => rfl⟩
      · cleaf
    · -- an iterator: the elements it goes through
      rename_i t xs k
      refine Hoare.map' (Hoare.conseq (Hoare.mapM2 (I := (· = s0)) (R := ConformOk t)
          fun w _ => Hoare.conseq (conform_spec t w s0) (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h))
        (fun _ h => h)
        (fun vs' _ ⟨e, h⟩ => ⟨e, fun hp => .iter fun w' hw' => by
            obtain ⟨w, _, hr⟩ := h.mem_right w' hw'
            exact hr.1 (by simpa [Ty.hasPosition] using hp),
          fun hc => by rw [All2.eq_of (fun a b hr => hr.2 (by simpa [Ty.checked] using hc)) h]⟩)
        (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simpa [Ty.checked] using hc)⟩))
    · exact Hoare.pure' fun _ h => ⟨h, fun _ => .handle, fun _ => rfl⟩
    · cleaf
termination_by t v s0 => (sizeOf v, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformFields_spec : ∀ (fts : List (String × Ty)) (fvs : List (String × Val)) (s0 : St),
    Hoare (· = s0) (conformFields fts fvs)
      (fun fvs' s => s = s0 ∧ (fieldsHavePosition fts = false → HasTyFields fts fvs') ∧
        (fieldsChecked fts = false → fvs' = fvs))
      (fun e s => s = s0 ∧ (fieldsChecked fts = false → e ≠ .panic (.runtime .rangeOverflow)))
  | fts, fvs, s0 => by
    unfold conformFields
    split
    · exact Hoare.pure' fun _ h => ⟨h, fun _ => .nil, fun _ => rfl⟩
    · split
      · rename_i f t fts g v fvs hfg
        have : f = g := by simpa using hfg
        subst this
        refine Hoare.bind' (Hoare.conseq (conform_spec t v s0) (fun _ h => h) (fun _ _ h => h)
          (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simp [fieldsChecked] at hc; exact hc.1)⟩)) fun v' => ?_
        refine Hoare.bind' (Hoare.conseq (Hoare.keep (R := ConformOk t v v') (conformFields_spec fts fvs s0))
          (fun _ ⟨e, h⟩ => ⟨e, h⟩) (fun _ _ h => h)
          (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simp [fieldsChecked] at hc; exact hc.2)⟩)) fun fvs' => ?_
        exact Hoare.pure' fun _ ⟨⟨e, h1, h2⟩, h3, h4⟩ => ⟨e,
          fun hp => .cons (h3 (by simp [fieldsHavePosition] at hp; exact hp.1))
            (h1 (by simp [fieldsHavePosition] at hp; exact hp.2)),
          fun hc => by
            simp [fieldsChecked] at hc
            rw [h4 hc.1, h2 hc.2]⟩
      · exact Hoare.stuck' fun _ h => ⟨h, fun _ e => by cases e⟩
    · exact Hoare.stuck' fun _ h => ⟨h, fun _ e => by cases e⟩
termination_by fts fvs s0 => (sizeOf fvs, 0)
decreasing_by all_goals (simp_wf; conform_dec)

theorem conformMember_spec : ∀ (tag : String) (p : Val) (ms : List (String × Ty)) (s0 : St),
    Hoare (· = s0) (conformMember tag p ms)
      (fun v' s => s = s0 ∧ (fieldsHavePosition ms = false → ∃ t, ms.lookup tag = some t ∧ HasTy t v') ∧
        (fieldsChecked ms = false → v' = p))
      (fun e s => s = s0 ∧ (fieldsChecked ms = false → e ≠ .panic (.runtime .rangeOverflow)))
  | tag, p, ms, s0 => by
    unfold conformMember
    split
    · exact Hoare.stuck' fun _ h => ⟨h, fun _ e => by cases e⟩
    · rename_i m t ms
      split
      · rename_i hm
        have hmt : m = tag := by simpa using hm
        subst hmt
        refine Hoare.conseq (conform_spec t p s0) (fun _ h => h)
          (fun v' _ ⟨e, h1, h2⟩ => ⟨e, fun hp => ⟨t, by simp [List.lookup_cons],
              h1 (by simp [fieldsHavePosition] at hp; exact hp.1)⟩,
            fun hc => h2 (by simp [fieldsChecked] at hc; exact hc.1)⟩)
          (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simp [fieldsChecked] at hc; exact hc.1)⟩)
      · rename_i hm
        refine Hoare.conseq (conformMember_spec tag p ms s0) (fun _ h => h)
          (fun v' _ ⟨e, h1, h2⟩ => ⟨e, fun hp => by
              obtain ⟨t', ht', hv⟩ := h1 (by simp [fieldsHavePosition] at hp; exact hp.2)
              refine ⟨t', ?_, hv⟩
              have : (tag == m) = false := by
                cases h : tag == m
                · rfl
                · exact absurd (by simp at h; subst h; simp) hm
              simp [List.lookup_cons, this, ht'],
            fun hc => h2 (by simp [fieldsChecked] at hc; exact hc.2)⟩)
          (fun _ _ ⟨e, h⟩ => ⟨e, fun hc => h (by simp [fieldsChecked] at hc; exact hc.2)⟩)
termination_by tag p ms s0 => (sizeOf p, ms.length + 1)
decreasing_by all_goals (simp_wf; conform_dec)
end

/-- A value of `t` is bound to `t` unchanged, with no panic. -/
theorem mapM_id {α : Type} {l : List α} {f : α → M α} {s0 : St}
    (hf : ∀ a ∈ l, Hoare (· = s0) (f a) (fun b s => s = s0 ∧ b = a) (fun _ _ => False)) :
    Hoare (· = s0) (l.mapM f) (fun bs s => s = s0 ∧ bs = l) (fun _ _ => False) :=
  Hoare.post (Hoare.mapM2 (R := fun a b => b = a) hf) fun _ _ ⟨e, h⟩ => ⟨e, All2.eq_of (fun _ _ h => h) h⟩

/-- A member's conform, when the tag names it. -/
theorem conformMember_lookup {tag : String} {w : Val} {s0 : St} {Q : Val → St → Prop} {E : Signal → St → Prop} :
    ∀ {mems : List (String × Ty)} {mt : Ty}, mems.lookup tag = some mt →
      Hoare (· = s0) (conform mt w) Q E → Hoare (· = s0) (conformMember tag w mems) Q E
  | [], _, ht, _ => by simp at ht
  | (m, t') :: ms, mt, ht, h => by
      rw [conformMember]
      simp only [List.lookup_cons] at ht
      by_cases hm : m = tag
      · subst hm
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht ⊢
        subst ht; exact h
      · have h1 : (m == tag) = false := by simpa using hm
        have h2 : (tag == m) = false := by
          cases h : tag == m
          · rfl
          · exact absurd (by simp at h; exact h.symm) hm
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at ht ⊢
        exact conformMember_lookup ht h

/-- Binding a record to a group member whose definition is a record binds its fields to the
definition's, closed (#897). -/
theorem conform_namedRecord_of {n nm : String} {g fts : List (String × Ty)} {fvs : List (String × Val)}
    {s0 : St} {E : Signal → St → Prop} (hl : g.lookup n = some (.record nm fts))
    (h : Hoare (· = s0) (conformFields (Ty.closeFields g fts) fvs) (fun fvs' s => s = s0 ∧ fvs' = fvs) E) :
    Hoare (· = s0) (conform (.named n g) (.record nm fvs)) (fun v' s => s = s0 ∧ v' = .record nm fvs) E := by
  rw [conform]; simp only [hl, beq_self_eq_true, ↓reduceIte]
  exact Hoare.map' (Hoare.post h fun _ _ ⟨e, h⟩ => ⟨e, by rw [h]⟩)

/-- Binding a union value to a group member whose definition is a union binds the payload to the
member's type, closed (#897). -/
theorem conform_namedUnion_of {n nm tag : String} {g mems : List (String × Ty)} {t : Ty} {p : Val}
    {s0 : St} {E : Signal → St → Prop} (hl : g.lookup n = some (.union nm mems))
    (ht : (Ty.closeFields g mems).lookup tag = some t)
    (h : Hoare (· = s0) (conform t p) (fun v' s => s = s0 ∧ v' = p) E) :
    Hoare (· = s0) (conform (.named n g) (.tagged tag p)) (fun v' s => s = s0 ∧ v' = .tagged tag p) E := by
  rw [conform]; simp only [hl]
  exact Hoare.map' (Hoare.post (conformMember_lookup ht h) fun _ _ ⟨e, h⟩ => ⟨e, by rw [h]⟩)

mutual
theorem conform_of_hasTy : ∀ {t : Ty} {v : Val} (s0 : St), HasTy t v →
    Hoare (· = s0) (conform t v) (fun v' s => s = s0 ∧ v' = v) (fun _ _ => False)
  | _, _, s0, .range h1 h2 h3 => by
      rw [conform]; rw [if_pos ⟨h1, h2, h3⟩]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .integral _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .decimal h1 h2 => by
      rw [conform]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos ⟨h1, h2⟩]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .float hb h1 h2 => by
      rw [conform]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hb]
      rw [if_pos ⟨h1, h2⟩]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .boolean _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .enum ho => by
      rw [conform]; rw [if_pos ⟨by simp, ho⟩]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .record hf => by
      rw [conform]; simp only [beq_self_eq_true, ↓reduceIte]
      exact Hoare.map' (Hoare.post (conformFields_of_hasTy s0 hf) fun _ _ ⟨e, h⟩ => ⟨e, by rw [h]⟩)
  | _, _, s0, .union ht hp => by
      rw [conform]
      exact Hoare.map' (Hoare.post (conformMember_lookup ht (conform_of_hasTy s0 hp)) fun _ _ ⟨e, h⟩ => ⟨e, by rw [h]⟩)
  | _, _, s0, .none _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .some h => by
      rw [conform]
      exact Hoare.map' (Hoare.post (conform_of_hasTy s0 h) fun _ _ ⟨e, h⟩ => ⟨e, by rw [h]⟩)
  | _, _, s0, .list h => by
      rw [conform]
      exact Hoare.map' (Hoare.post (mapM_id fun w hw => conform_of_hasTy s0 (h w hw))
        fun _ _ ⟨e, h⟩ => ⟨e, by rw [h]⟩)
  | _, _, s0, .set h => by
      rw [conform]
      exact Hoare.map' (Hoare.post (mapM_id fun w hw => conform_of_hasTy s0 (h w hw))
        fun _ _ ⟨e, h⟩ => ⟨e, by rw [h]⟩)
  | _, _, s0, .map hk hv => by
      rw [conform]
      refine Hoare.map' (Hoare.post (mapM_id fun kv hkv => ?_) fun _ _ ⟨e, h⟩ => ⟨e, by rw [h]⟩)
      refine Hoare.bind' (conform_of_hasTy s0 (hk kv hkv)) fun k' => ?_
      refine Hoare.bind' (Hoare.keep (R := k' = kv.1) (conform_of_hasTy s0 (hv kv hkv))) fun v' => ?_
      exact Hoare.pure' fun _ ⟨⟨e, h2⟩, h1⟩ => ⟨e, by rw [h1, h2]⟩
  | _, _, s0, .position _ _ => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .fn he => by rw [conform, if_pos (by simp [he])]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .iter h => by
      rw [conform]
      exact Hoare.map' (Hoare.post (mapM_id fun w hw => conform_of_hasTy s0 (h w hw))
        fun _ _ ⟨e, h⟩ => ⟨e, by rw [h]⟩)
  | _, _, s0, .handle => by rw [conform]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .namedRecord hl hf => conform_namedRecord_of hl (conformFields_of_hasTy s0 hf)
  | _, _, s0, .namedUnion hl ht hp => conform_namedUnion_of hl ht (conform_of_hasTy s0 hp)

theorem conformFields_of_hasTy : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)} (s0 : St),
    HasTyFields fts fvs →
    Hoare (· = s0) (conformFields fts fvs) (fun fvs' s => s = s0 ∧ fvs' = fvs) (fun _ _ => False)
  | _, _, s0, .nil => by rw [conformFields]; exact Hoare.pure' fun _ h => ⟨h, rfl⟩
  | _, _, s0, .cons h hs => by
      rw [conformFields]; simp only [beq_self_eq_true, ↓reduceIte]
      refine Hoare.bind' (conform_of_hasTy s0 h) fun v' => ?_
      refine Hoare.bind' (Hoare.keep (R := v' = _) (conformFields_of_hasTy s0 hs)) fun fvs' => ?_
      exact Hoare.pure' fun _ ⟨⟨e, h2⟩, h1⟩ => ⟨e, by rw [h1, h2]⟩
end

theorem fieldsHavePosition_lookup {tag : String} {t : Ty} :
    ∀ {ms : List (String × Ty)}, fieldsHavePosition ms = false → ms.lookup tag = some t →
      t.hasPosition = false
  | [], _, h => by simp at h
  | (m, t') :: ms, hp, h => by
      simp only [fieldsHavePosition, Bool.or_eq_false_iff] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsHavePosition_lookup hp.2 h

/-- The abstraction of a union's member listed for its tag (finding #894). -/
theorem topFields_mem_lookup {tag : String} {t : Ty} :
    ∀ {ms : List (String × Ty)}, ms.lookup tag = some t → (tag, topOf t) ∈ topFields ms
  | [], h => by simp at h
  | (m, t') :: ms, h => by
      rw [topFields]
      simp only [List.lookup_cons] at h
      split at h
      · rename_i heq
        cases h
        have : tag = m := by simpa using heq
        subst this
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (topFields_mem_lookup h)

/-- Each listed member a binding of a union value keeps: its type, and the bound payload
(finding #894). -/
theorem bindTags_mem {what : String} {mems : List (String × Ty)} :
    ∀ {ms rs : List (String × AVal)} {tag : String} {a : AVal}, bindTags what mems ms = .ok rs →
      (tag, a) ∈ ms → ∃ mt a', mems.lookup tag = some mt ∧ bindTo what mt a = .ok a' ∧ (tag, a') ∈ rs
  | [], _, _, _, _, hm => by cases hm
  | (t, p) :: ms, rs, tag, a, h, hm => by
      unfold bindTags at h
      split at h
      · rename_i mt hmt
        obtain ⟨p', hp', h2⟩ := except_bind_ok h
        obtain ⟨rest, hrest, h3⟩ := except_bind_ok h2
        cases h3
        rcases List.mem_cons.mp hm with he | hm'
        · cases he
          exact ⟨mt, p', hmt, hp', List.mem_cons_self ..⟩
        · obtain ⟨mt', a', h1, h2, h3⟩ := bindTags_mem hrest hm'
          exact ⟨mt', a', h1, h2, List.mem_cons_of_mem _ h3⟩
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at h

/-! ## What `topOf` admits -/

theorem len_of_fits {n : Nat} (h : n ≤ MAX_LENGTH) : Itv.len.mem n := len_mem h

mutual
/-- Every value of a position-free type that fits is admitted by the type's
declared range (R-00-VERIFY-5). -/
theorem topOf_conc : ∀ {t : Ty} {v : Val}, t.hasPosition = false → HasTy t v → Fits v → Conc (topOf t) v
  | _, _, _, .range (ex := ex) h1 h2 h3, _ => by
      cases ex with
      | nil => rw [topOf]; exact .int (Itv.mem_range h1 h2)
      | cons _ _ => simp only [topOf]; exact .ofTy (.range h1 h2 h3)
  | _, _, _, h@(.integral _), _ => by rw [topOf]; exact .ofTy h
  | _, _, _, .decimal h1 h2, _ => by rw [topOf]; exact .dec _ (Itv.mem_range h1 h2)
  | _, _, _, .float hb h1 h2, _ => by
      rw [topOf]; exact .fltv ⟨IeeeSound.nan_of_norm hb, h1, h2⟩
  | _, _, _, h@(.boolean _), _ => .ofTy h
  | _, _, _, h@(.enum _), _ => .ofTy h
  | _, _, hp, .record h, hf => by
      rw [topOf]; cases hf
      exact .record _ (topFields_conc (by simpa [Ty.hasPosition] using hp) h ‹_›)
  | _, _, hp, .union ht hpay, hf => by
      rw [topOf]
      cases hf
      exact .tags (topFields_mem_lookup ht)
        (topOf_conc (fieldsHavePosition_lookup (by simpa [Ty.hasPosition] using hp) ht) hpay ‹_›)
  | _, _, _, .none _, _ => by rw [topOf]; exact .none _
  | _, _, hp, .some h, hf => by
      rw [topOf]; cases hf
      exact .some (topOf_conc (by simpa [Ty.hasPosition] using hp) h ‹_›)
  | _, _, hp, .list h, hf => by
      rw [topOf]; cases hf
      exact .list (len_of_fits ‹_›) fun w hw =>
        topOf_conc (by simpa [Ty.hasPosition] using hp) (h w hw) (‹∀ w ∈ _, Fits w› w hw)
  | _, _, hp, .set h, hf => by
      rw [topOf]; cases hf
      exact .set (len_of_fits ‹_›) fun w hw =>
        topOf_conc (by simpa [Ty.hasPosition] using hp) (h w hw) (‹∀ w ∈ _, Fits w› w hw)
  | _, _, hp, .map hk hv, hf => by
      rw [topOf]
      obtain ⟨hl, hfk, hfv⟩ := hf.map_inv
      simp [Ty.hasPosition] at hp
      exact .dict (len_of_fits hl) (fun kv hkv => topOf_conc hp.1 (hk kv hkv) (hfk kv hkv))
        (fun kv hkv => topOf_conc hp.2 (hv kv hkv) (hfv kv hkv)) (fun _ h => by cases h)
  | _, _, hp, .position _ _, _ => by simp [Ty.hasPosition] at hp
  | _, _, _, h@(.fn _), _ => .ofTy h
  | _, _, hp, .iter h, hf => by
      rw [topOf]
      cases hf with
      | iter _ _ hs =>
          exact .iter fun w hw =>
            topOf_conc (by simpa [Ty.hasPosition] using hp) (h w hw) (hs.list_inv.2 w hw)
  | _, _, _, h@.handle, _ => .ofTy h
  | _, _, _, h@(.namedRecord _ _), _ => .ofTy h
  | _, _, _, h@(.namedUnion _ _ _), _ => .ofTy h

theorem topFields_conc : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)},
    fieldsHavePosition fts = false → HasTyFields fts fvs → (∀ p ∈ fvs, Fits p.2) →
    ConcFields (topFields fts) fvs
  | _, _, _, .nil, _ => by rw [topFields]; exact .nil
  | _, _, hp, .cons h hs, hf => by
      rw [topFields]
      simp [fieldsHavePosition] at hp
      exact .cons (topOf_conc hp.1 h (hf _ (List.mem_cons_self ..)))
        (topFields_conc hp.2 hs fun p hq => hf p (List.mem_cons_of_mem _ hq))
end

/-- For a type a binding may have (R51 confinement: a position is the whole
type, or `@` of it), `topOf` admits every value of the type that fits. -/
theorem topOf_conc' {t : Ty} {v : Val} (hok : t.positionOk = true) (h : HasTy t v) (hf : Fits v) :
    Conc (topOf t) v := by
  cases h with
  | position h1 h2 =>
      rw [topOf]; exact .int (Itv.mem_range h1 (by rw [← maxLength_eq]; exact_mod_cast h2))
  | none t' => rw [topOf]; exact .none _
  | some h' =>
      rename_i t' w
      cases t' with
      | position xs =>
          cases h' with
          | position h1 h2 =>
              rw [topOf, topOf]; exact .some (.int (Itv.mem_range h1 (by rw [← maxLength_eq]; exact_mod_cast h2)))
      | _ => exact topOf_conc (by simpa [Ty.positionOk] using hok) (.some h') hf
  | _ =>
      refine topOf_conc ?_ (by constructor <;> assumption) hf
      simpa [Ty.positionOk] using hok

/-! ## Positions at binding -/

/-- A position bound to its type is in `1..MAX_LENGTH`: `checkPos` checked it
against its list, and lists fit (R51, R-07-COLL-6). Other types: nothing. -/
def PosBound (t : Ty) (v : Val) : Prop :=
  match t with
  | .position _ => ∃ n, v = .int n ∧ 1 ≤ n ∧ n ≤ (MAX_LENGTH : Int)
  | .opt (.position _) => v = .none ∨ ∃ n, v = .some (.int n) ∧ 1 ≤ n ∧ n ≤ (MAX_LENGTH : Int)
  | _ => True

theorem posBound_free {t : Ty} {v : Val} (h : t.hasPosition = false) : PosBound t v := by
  unfold PosBound
  split
  · simp [Ty.hasPosition] at h
  · simp [Ty.hasPosition] at h
  · trivial

theorem positionOk_free {t : Ty} (hok : t.positionOk = true) (hp : ¬ ∃ xs, t = .position xs)
    (hq : ¬ ∃ xs, t = .opt (.position xs)) : t.hasPosition = false := by
  unfold Ty.positionOk at hok
  split at hok
  · exact absurd ⟨_, rfl⟩ hp
  · exact absurd ⟨_, rfl⟩ hq
  · simpa using hok

/-- `conform` on a type a binding may have: with the position bound, the
result is a value of the type. -/
theorem conform_spec' (t : Ty) (v : Val) (s0 : St) (hok : t.positionOk = true) :
    Hoare (· = s0) (conform t v)
      (fun v' s => s = s0 ∧ (PosBound t v' → HasTy t v') ∧ (t.checked = false → v' = v))
      (fun e s => s = s0 ∧ ConformErr t e) := by
  by_cases hp : ∃ xs, t = .position xs
  · obtain ⟨xs, rfl⟩ := hp
    cases v <;> simp only [conform] <;> first
      | exact Hoare.pure' fun _ h => ⟨h, fun ⟨n, e, h1, h2⟩ => by cases e; exact .position h1 h2, fun _ => rfl⟩
      | exact Hoare.stuck' fun _ h => ⟨h, fun _ e => by cases e⟩
  · by_cases hq : ∃ xs, t = .opt (.position xs)
    · obtain ⟨xs, rfl⟩ := hq
      cases v with
      | none => simp only [conform]; exact Hoare.pure' fun _ h => ⟨h, fun _ => .none _, fun _ => rfl⟩
      | some w =>
          simp only [conform]
          refine Hoare.map' ?_
          cases w <;> simp only [conform] <;> first
            | exact Hoare.pure' fun _ h => ⟨h, fun hb => by
                rcases hb with hb | ⟨n, e, h1, h2⟩
                · cases hb
                · cases e; exact .some (.position h1 h2), fun _ => rfl⟩
            | exact Hoare.stuck' fun _ h => ⟨h, fun _ e => by cases e⟩
      | _ => simp only [conform]; exact Hoare.stuck' fun _ h => ⟨h, fun _ e => by cases e⟩
    · have hf := positionOk_free hok hp hq
      exact Hoare.post (conform_spec t v s0) fun v' _ ⟨e, h1, h2⟩ => ⟨e, fun _ => h1 hf, h2⟩

/-! ## Binding -/

theorem All2.length_eq {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, All2 R as bs → bs.length = as.length
  | _, _, .nil => rfl
  | _, _, .cons _ t => by simp [All2.length_eq t]

/-- What binding guarantees: no `RangeOverflow`, and a bound value (with the
position bound) admitted by what the analysis now knows and of the type. -/
def BindPost (t : Ty) (a' : AVal) (v' : Val) : Prop := PosBound t v' → Conc a' v' ∧ HasTy t v'

def NoOverflow (e : Signal) : Prop := e ≠ .panic (.runtime .rangeOverflow)

theorem positionOk_sub {t : Ty} (h : t.hasPosition = false) : t.positionOk = true := by
  unfold Ty.positionOk
  split
  · simp [Ty.hasPosition] at h
  · simp [Ty.hasPosition] at h
  · simpa using h

theorem stuck_bind {t : Ty} {a' : AVal} {s0 : St} {msg : String} :
    Hoare (· = s0) (stuck msg : M Val) (fun v' s => s = s0 ∧ BindPost t a' v') (fun e s => s = s0 ∧ NoOverflow e) :=
  Hoare.stuck' fun _ h => ⟨h, fun e => by cases e⟩

theorem except_map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β} (h : f <$> x = .ok b) :
    ∃ a, x = .ok a ∧ b = f a := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

/-! ### Binding that keeps the value (`Ty.confId`, findings #814, #819)

`conform` returns the value it checks for every scalar type but a float and for a record of
such types: a call atom's argument renames through a parameter of such a type, and a map's keys
stay the keys it holds (finding #878). -/

theorem conform_flat_id {t : Ty} {v w : Val} {s s' : St} (ht : t.confId = true)
    (hr : ∀ n fts, t ≠ .record n fts) (hl : ∀ u, t ≠ .list u)
    (h : (ExceptT.run (conform t v)).run s = (.ok w, s')) : w = v := by
  cases t <;> simp [Ty.confId] at ht
  all_goals first
    | (exact absurd rfl (hr _ _))
    | (exact absurd rfl (hl _))
    | (cases v <;> unfold conform at h <;> (try split at h) <;> (try split at h) <;>
        simp_all [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run, raise, stuck,
          throw, throwThe, MonadExceptOf.throw] <;>
        (first | (cases h; rfl) | (cases h) | exact absurd (congrArg Prod.fst h) (by simp)))

theorem conf_stuck_ne {α : Type} {msg : String} {s s' : St} {a : α} :
    (ExceptT.run (stuck msg : M α)).run s ≠ (.ok a, s') := by
  simp [stuck, throw, throwThe, MonadExceptOf.throw, ExceptT.run, StateT.run, ExceptT.mk, pure, StateT.pure]
  intro h; cases h

/-- `mapM (conform t)` keeps a list when each `conform t` keeps its value. -/
theorem conformList_id {t : Ty}
    (H : ∀ v w s s', (ExceptT.run (conform t v)).run s = (.ok w, s') → w = v) :
    ∀ (vs ws : List Val) (s s' : St), (ExceptT.run (vs.mapM (conform t))).run s = (.ok ws, s') → ws = vs
  | [], ws, s, s', h => by
      simp [List.mapM_nil, pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run,
        Prod.mk.injEq] at h
      cases h; rfl
  | v :: vs, ws, s, s', h => by
      simp only [List.mapM_cons] at h
      obtain ⟨w, s1, h1, h2⟩ := bind_ok h
      obtain ⟨ws', s2, h3, h4⟩ := bind_ok h2
      have e1 := H v w s s1 h1
      have e2 := conformList_id H vs ws' s1 s2 h3
      simp [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run] at h4
      cases h4
      rw [e1, e2]

mutual
theorem conform_id : ∀ (t : Ty) (v w : Val) (s s' : St), t.confId = true →
    (ExceptT.run (conform t v)).run s = (.ok w, s') → w = v
  | .record name fts, v, w, s, s', ht, h => by
      cases v with
      | record m fvs =>
        unfold conform at h
        split at h
        · rename_i hnm
          simp only [Ty.confId] at ht
          rw [show (ExceptT.run (Val.record name <$> conformFields fts fvs)).run s =
              (match (ExceptT.run (conformFields fts fvs)).run s with
               | (.ok a, q) => (.ok (.record name a), q)
               | (.error e, q) => (.error e, q)) from by
            simp only [ExceptT.run_map, StateT.run_map]
            generalize (ExceptT.run (conformFields fts fvs)).run s = p
            obtain ⟨r, _⟩ := p; cases r <;> rfl] at h
          generalize hp : (ExceptT.run (conformFields fts fvs)).run s = p at h
          obtain ⟨r, s1⟩ := p
          cases r with
          | error e => cases h
          | ok a =>
            simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have := conformFields_id fts fvs a s _ ht hp
            subst this
            have : name = m := by simpa using hnm
            subst this; rfl
        · exact absurd h conf_stuck_ne
      | _ => unfold conform at h; exact absurd h conf_stuck_ne
  | .list el, v, w, s, s', ht, h => by
      cases v with
      | list vs =>
        unfold conform at h
        simp only [Ty.confId] at ht
        rw [show (ExceptT.run (Val.list <$> vs.mapM (conform el))).run s =
            (match (ExceptT.run (vs.mapM (conform el))).run s with
             | (.ok a, q) => (.ok (.list a), q)
             | (.error e, q) => (.error e, q)) from by
          simp only [ExceptT.run_map, StateT.run_map]
          generalize (ExceptT.run (vs.mapM (conform el))).run s = p
          obtain ⟨r, _⟩ := p; cases r <;> rfl] at h
        generalize hp : (ExceptT.run (vs.mapM (conform el))).run s = p at h
        obtain ⟨r, s1⟩ := p
        cases r with
        | error e => cases h
        | ok a =>
          simp only [Prod.mk.injEq, Except.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [conformList_id (fun v w s s' h => conform_id el v w s s' ht h) vs a s _ hp]
      | _ => unfold conform at h; exact absurd h conf_stuck_ne
  | .range .., v, w, s, s', ht, h | .integral, v, w, s, s', ht, h | .decimal .., v, w, s, s', ht, h
  | .boolean, v, w, s, s', ht, h | .enum .., v, w, s, s', ht, h
  | .position _, v, w, s, s', ht, h =>
      conform_flat_id ht (fun _ _ he => by cases he) (fun _ he => by cases he) h
  | .float .., _, _, _, _, ht, _ | .union .., _, _, _, _, ht, _ | .opt _, _, _, _, _, ht, _
  | .set _, _, _, _, _, ht, _ | .map .., _, _, _, _, ht, _
  | .fn .., _, _, _, _, ht, _ | .iter _, _, _, _, _, ht, _ | .handle _, _, _, _, _, ht, _ => by
      simp [Ty.confId] at ht
theorem conformFields_id : ∀ (fts : List (String × Ty)) (fvs ws : List (String × Val)) (s s' : St),
    Ty.confIdFs fts = true → (ExceptT.run (conformFields fts fvs)).run s = (.ok ws, s') → ws = fvs
  | [], [], ws, s, s', _, h => by
      simp [conformFields, pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run,
        Prod.mk.injEq] at h
      cases h; rfl
  | (f, t) :: fts, (g, v) :: fvs, ws, s, s', ht, h => by
      simp only [Ty.confIdFs, Bool.and_eq_true] at ht
      unfold conformFields at h
      split at h
      · rename_i hfg
        obtain ⟨w, s1, h1, h2⟩ := bind_ok h
        obtain ⟨ws', s2, h3, h4⟩ := bind_ok h2
        have e1 := conform_id t v w s s1 ht.1 h1
        have e2 := conformFields_id fts fvs ws' s1 s2 ht.2 h3
        simp [pure, ExceptT.pure, ExceptT.run, ExceptT.mk, StateT.pure, StateT.run] at h4
        cases h4
        rw [e1, e2]
        have : f = g := by simpa using hfg
        rw [this]
      · exact absurd h conf_stuck_ne
  | [], _ :: _, ws, s, s', _, h | _ :: _, [], ws, s, s', _, h => by
      unfold conformFields at h; exact absurd h conf_stuck_ne
end

/-- A Hoare triple strengthened by a fact every successful run gives. -/
theorem Hoare.and_run {α : Type} {x : M α} {P : St → Prop} {Q : α → St → Prop} {E : Signal → St → Prop}
    {R : α → Prop} (h : Hoare P x Q E) (hr : ∀ s s' a, (ExceptT.run x).run s = (.ok a, s') → R a) :
    Hoare P x (fun a s => Q a s ∧ R a) E := by
  intro s hs
  have := h s hs
  revert this
  generalize hx : (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  cases r with
  | ok a => exact fun q => ⟨q, hr _ _ _ hx⟩
  | error e => exact id

/-- Entries related key to key by equality have the same keys. -/
theorem All2.map_fst_eq {R : Val × Val → Val × Val → Prop} (hr : ∀ a b, R a b → b.1 = a.1) :
    ∀ {es fs : List (Val × Val)}, All2 R es fs → fs.map Prod.fst = es.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp [hr _ _ h, All2.map_fst_eq hr t]

mutual
/-- **Obligation 1 is sound.** If `a` admits `v` and `bindTo t a = ok a'`,
`conform t v` raises no `RangeOverflow`, and what it binds is admitted by
`a'` and is a value of `t` (given the position bound `checkPos` checks). -/
theorem bindTo_sound : ∀ (t : Ty) (what : String) (a a' : AVal) (v : Val) (s0 : St),
    t.positionOk = true → Conc a v → Fits v → bindTo what t a = .ok a' →
    Hoare (· = s0) (conform t v) (fun v' s => s = s0 ∧ BindPost t a' v') (fun e s => s = s0 ∧ NoOverflow e)
  | t, what, a, a', v, s0, hok, hc, hf, hb => by
    unfold bindTo at hb
    split at hb
    · cases hc
    · -- a range
      rename_i nm lo hi _ ex i
      split at hb
      · rename_i hsub
        simp only [Bool.and_eq_true] at hsub
        cases hb
        cases hc with
        | int hm =>
            have := Itv.mem_of_subset hsub.1 hm
            have hx := Itv.missesAll_mem hsub.2 hm
            simp only [conform]
            rw [if_pos ⟨Itv.mem_lo this rfl, Itv.mem_hi this rfl, hx⟩]
            exact Hoare.pure' fun _ h => ⟨h, fun _ => ⟨.int hm, .range (Itv.mem_lo this rfl) (Itv.mem_hi this rfl) hx⟩⟩
        | dec p hm => simp only [conform]; exact stuck_bind
        | flt _ _ _ => simp only [conform]; exact stuck_bind
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- a decimal
      rename_i nm p lo hi _ i
      split at hb
      · rename_i hsub
        cases hb
        cases hc with
        | int hm => simp only [conform]; exact stuck_bind
        | dec q hm =>
            have := Itv.mem_of_subset hsub hm
            simp only [conform]
            split
            · exact stuck_bind
            · rename_i hpq
              have : p = q := by simpa using hpq
              subst this
              rw [if_pos ⟨Itv.mem_lo this rfl, Itv.mem_hi this rfl⟩]
              exact Hoare.pure' fun _ h => ⟨h, fun _ =>
                ⟨.dec _ hm, .decimal (Itv.mem_lo this rfl) (Itv.mem_hi this rfl)⟩⟩
        | flt _ _ _ => simp only [conform]; exact stuck_bind
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- Integral
      cases hb
      cases hc with
      | int hm => simp only [conform]; exact Hoare.pure' fun _ h => ⟨h, fun _ => ⟨.int hm, .integral _⟩⟩
      | dec p hm => simp only [conform]; exact stuck_bind
      | flt _ _ _ => simp only [conform]; exact stuck_bind
    · -- a list
      rename_i t l e
      obtain ⟨e', he', rfl⟩ := except_map_ok hb
      have hfree : t.hasPosition = false := by simpa [Ty.positionOk, Ty.hasPosition] using hok
      cases hc with
      | list hl hel =>
          have hx := hf.list_inv
          simp only [conform]
          refine Hoare.map' (Hoare.post (Hoare.mapM2 (I := (· = s0)) (R := fun _ w' => BindPost t e' w')
            fun w hw => bindTo_sound t what e e' w s0 (positionOk_sub hfree) (hel w hw) (hx.2 w hw) he') ?_)
          intro vs' _ ⟨h, hall⟩
          refine ⟨h, fun _ => ⟨.list (hall.length_eq ▸ hl) fun w' hw' => ?_, .list fun w' hw' => ?_⟩⟩
          · obtain ⟨w, _, hr⟩ := hall.mem_right w' hw'; exact (hr (posBound_free hfree)).1
          · obtain ⟨w, _, hr⟩ := hall.mem_right w' hw'; exact (hr (posBound_free hfree)).2
      | set _ _ => simp only [conform]; exact stuck_bind
      | iter _ => simp only [conform]; exact stuck_bind
    · -- a set
      rename_i t l e
      obtain ⟨e', he', rfl⟩ := except_map_ok hb
      have hfree : t.hasPosition = false := by simpa [Ty.positionOk, Ty.hasPosition] using hok
      cases hc with
      | set hl hel =>
          have hx := hf.set_inv
          simp only [conform]
          refine Hoare.map' (Hoare.post (Hoare.mapM2 (I := (· = s0)) (R := fun _ w' => BindPost t e' w')
            fun w hw => bindTo_sound t what e e' w s0 (positionOk_sub hfree) (hel w hw) (hx.2 w hw) he') ?_)
          intro vs' _ ⟨h, hall⟩
          refine ⟨h, fun _ => ⟨.set (hall.length_eq ▸ hl) fun w' hw' => ?_, .set fun w' hw' => ?_⟩⟩
          · obtain ⟨w, _, hr⟩ := hall.mem_right w' hw'; exact (hr (posBound_free hfree)).1
          · obtain ⟨w, _, hr⟩ := hall.mem_right w' hw'; exact (hr (posBound_free hfree)).2
      | list _ _ => simp only [conform]; exact stuck_bind
      | iter _ => simp only [conform]; exact stuck_bind
    · -- an iterator: the elements it goes through
      rename_i t l e
      obtain ⟨e', he', rfl⟩ := except_map_ok hb
      have hfree : t.hasPosition = false := by simpa [Ty.positionOk, Ty.hasPosition] using hok
      cases hc with
      | iter hel =>
          rename_i xs k
          have hfs : Fits (.list xs) := by cases hf; assumption
          have hx := hfs.list_inv
          simp only [conform]
          refine Hoare.map' (Hoare.post (Hoare.mapM2 (I := (· = s0)) (R := fun _ w' => BindPost t e' w')
            fun w hw => bindTo_sound t what e e' w s0 (positionOk_sub hfree) (hel w hw) (hx.2 w hw) he') ?_)
          intro vs' _ ⟨h, hall⟩
          refine ⟨h, fun _ => ⟨.iter fun w' hw' => ?_, .iter fun w' hw' => ?_⟩⟩
          · obtain ⟨w, _, hr⟩ := hall.mem_right w' hw'; exact (hr (posBound_free hfree)).1
          · obtain ⟨w, _, hr⟩ := hall.mem_right w' hw'; exact (hr (posBound_free hfree)).2
      | list _ _ => simp only [conform]; exact stuck_bind
      | set _ _ => simp only [conform]; exact stuck_bind
    · -- a map
      rename_i kt vt l k vv hs
      obtain ⟨k', hk', hb⟩ := except_bind_ok hb
      obtain ⟨v', hv', hb⟩ := except_bind_ok hb
      cases hb
      have hfree : kt.hasPosition = false ∧ vt.hasPosition = false := by
        simpa [Ty.positionOk, Ty.hasPosition] using hok
      cases hc with
      | dict hl hk hel hh =>
          have hx := hf.map_inv
          simp only [conform]
          refine Hoare.map' (Hoare.post (Hoare.mapM2 (I := (· = s0))
            (R := fun kv kv' => BindPost kt k' kv'.1 ∧ BindPost vt v' kv'.2 ∧ (kt.confId = true → kv'.1 = kv.1))
            fun kv hkv => ?_) ?_)
          · refine Hoare.bind' (Hoare.and_run (R := fun a1 => kt.confId = true → a1 = kv.1)
              (Hoare.conseq (bindTo_sound kt what k k' kv.1 s0 (positionOk_sub hfree.1)
              (hk kv hkv) (hx.2.1 kv hkv) hk') (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h))
              (fun s s' a h hc => conform_id kt kv.1 a s s' hc h)) fun a1 => ?_
            refine Hoare.bind' (Hoare.conseq (Hoare.keep (R := BindPost kt k' a1 ∧ (kt.confId = true → a1 = kv.1))
              (bindTo_sound vt what vv v' kv.2 s0 (positionOk_sub hfree.2) (hel kv hkv) (hx.2.2 kv hkv) hv'))
              (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ h => h) (fun _ _ h => h)) fun a2 => ?_
            exact Hoare.pure' fun _ ⟨⟨h, h2⟩, h1, h3⟩ => ⟨h, h1, h2, h3⟩
          · intro es' _ ⟨h, hall⟩
            refine ⟨h, fun _ => ⟨.dict (hall.length_eq ▸ hl) (fun kv' hkv => ?_) (fun kv' hkv => ?_) (fun x hx' => ?_),
              .map (fun kv' hkv => ?_) (fun kv' hkv => ?_)⟩⟩
            · obtain ⟨_, _, hr⟩ := hall.mem_right kv' hkv; exact (hr.1 (posBound_free hfree.1)).1
            · obtain ⟨_, _, hr⟩ := hall.mem_right kv' hkv; exact (hr.2.1 (posBound_free hfree.2)).1
            · split at hx'
              · rename_i hcid
                rw [All2.map_fst_eq (fun a b hr => hr.2.2 hcid) hall]
                exact hh x hx'
              · cases hx'
            · obtain ⟨_, _, hr⟩ := hall.mem_right kv' hkv; exact (hr.1 (posBound_free hfree.1)).2
            · obtain ⟨_, _, hr⟩ := hall.mem_right kv' hkv; exact (hr.2.1 (posBound_free hfree.2)).2
    · -- a record
      rename_i nm fts fs
      obtain ⟨fs', hfs', rfl⟩ := except_map_ok hb
      have hfree : fieldsHavePosition fts = false := by simpa [Ty.positionOk, Ty.hasPosition] using hok
      cases hc with
      | record m hcf =>
          rename_i fvs
          simp only [conform]
          split
          · rename_i hnm
            have : nm = m := by simpa using hnm
            subst this
            have hfv : ∀ p ∈ fvs, Fits p.2 := by cases hf; assumption
            exact Hoare.map' (Hoare.post (bindFields_sound fts what fs fs' fvs s0 hfree hcf hfv hfs')
              fun _ _ ⟨h, hc', hh⟩ => ⟨h, fun _ => ⟨.record _ hc', .record hh⟩⟩)
          · exact stuck_bind
    · -- an optional
      rename_i t e
      obtain ⟨e', he', rfl⟩ := except_map_ok hb
      cases hc with
      | none _ => simp only [conform]; exact Hoare.pure' fun _ h => ⟨h, fun _ => ⟨.none _, .none _⟩⟩
      | some hw =>
          rename_i w
          simp only [conform]
          have hok' : t.positionOk = true := by
            by_cases hp : ∃ xs, t = .position xs
            · obtain ⟨xs, rfl⟩ := hp; rfl
            · apply positionOk_sub
              unfold Ty.positionOk at hok
              split at hok
              · rename_i h; cases h
              · rename_i xs h; cases h; exact absurd ⟨xs, rfl⟩ hp
              · simpa [Ty.hasPosition] using hok
          have hfw : Fits w := by cases hf; assumption
          refine Hoare.map' (Hoare.post (bindTo_sound t what e e' w s0 hok' hw hfw he') ?_)
          intro w' _ ⟨h, hp⟩
          refine ⟨h, fun hpb => ?_⟩
          have hpb' : PosBound t w' := by
            cases t with
            | position xs =>
                rcases hpb with hpb | ⟨n, e, h1, h2⟩
                · cases hpb
                · cases e; exact ⟨n, rfl, h1, h2⟩
            | _ => exact posBound_free (by simpa [Ty.positionOk, Ty.hasPosition] using hok)
          exact ⟨.some (hp hpb').1, .some (hp hpb').2⟩
    · -- a present optional (`x?` held, or a literal `some`)
      rename_i t e
      obtain ⟨e', he', rfl⟩ := except_map_ok hb
      cases hc with
      | present hw =>
          rename_i w
          simp only [conform]
          have hok' : t.positionOk = true := by
            by_cases hp : ∃ xs, t = .position xs
            · obtain ⟨xs, rfl⟩ := hp; rfl
            · apply positionOk_sub
              unfold Ty.positionOk at hok
              split at hok
              · rename_i h; cases h
              · rename_i xs h; cases h; exact absurd ⟨xs, rfl⟩ hp
              · simpa [Ty.hasPosition] using hok
          have hfw : Fits w := by cases hf; assumption
          refine Hoare.map' (Hoare.post (bindTo_sound t what e e' w s0 hok' hw hfw he') ?_)
          intro w' _ ⟨h, hp⟩
          refine ⟨h, fun hpb => ?_⟩
          have hpb' : PosBound t w' := by
            cases t with
            | position xs =>
                rcases hpb with hpb | ⟨n, e, h1, h2⟩
                · cases hpb
                · cases e; exact ⟨n, rfl, h1, h2⟩
            | _ => exact posBound_free (by simpa [Ty.positionOk, Ty.hasPosition] using hok)
          exact ⟨.present (hp hpb').1, .some (hp hpb').2⟩
    · -- a union member
      rename_i nm mems tag p
      split at hb
      · rename_i mt hmt
        obtain ⟨p', hp', rfl⟩ := except_map_ok hb
        have hfree : fieldsHavePosition mems = false := by simpa [Ty.positionOk, Ty.hasPosition] using hok
        have hmfree : mt.hasPosition = false := fieldsHavePosition_lookup hfree hmt
        cases hc with
        | tagged _ hw =>
            rename_i w
            simp only [conform]
            have hfw : Fits w := by cases hf; assumption
            refine Hoare.map' (conformMember_lookup hmt (Hoare.post
              (bindTo_sound mt what p p' w s0 (positionOk_sub hmfree) hw hfw hp') ?_))
            intro w' _ ⟨h, hr⟩
            have := hr (posBound_free hmfree)
            exact ⟨h, fun _ => ⟨.tagged _ this.1, .union hmt this.2⟩⟩
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- a union value of one of several members (finding #894)
      rename_i nm mems ms
      obtain ⟨rs, hrs, rfl⟩ := except_map_ok hb
      have hfree : fieldsHavePosition mems = false := by simpa [Ty.positionOk, Ty.hasPosition] using hok
      cases hc with
      | @tags _ tag a w hm hw =>
          have hlt : sizeOf a < sizeOf (AVal.tags ms) := by
            have := List.sizeOf_lt_of_mem hm
            simp only [AVal.tags.sizeOf_spec, Prod.mk.sizeOf_spec] at this ⊢
            omega
          obtain ⟨mt, a', hmt, ha', hmem⟩ := bindTags_mem hrs hm
          have hmfree : mt.hasPosition = false := fieldsHavePosition_lookup hfree hmt
          simp only [conform]
          have hfw : Fits w := by cases hf; assumption
          refine Hoare.map' (conformMember_lookup hmt (Hoare.post
            (bindTo_sound mt what a a' w s0 (positionOk_sub hmfree) hw hfw ha') ?_))
          intro w' _ ⟨h, hr⟩
          have := hr (posBound_free hmfree)
          exact ⟨h, fun _ => ⟨.tags hmem this.1, .union hmt this.2⟩⟩
    · -- a member of a recursive group (#897) known as a record: bound to its definition, closed
      -- with the group
      rename_i n g fs
      have hg : fieldsHavePosition g = false := by simpa [Ty.positionOk, Ty.hasPosition] using hok
      split at hb
      · rename_i nm fts hl
        obtain ⟨fs', hfs', rfl⟩ := except_map_ok hb
        have hfree := named_fields_noPosition hg hl
        cases hc with
        | record m hcf =>
            rename_i fvs
            simp only [conform, hl]
            split
            · rename_i hnm
              have : nm = m := by simpa using hnm
              subst this
              have hfv : ∀ p ∈ fvs, Fits p.2 := by cases hf; assumption
              exact Hoare.map' (Hoare.post
                (bindFields_sound (Ty.closeFields g fts) what fs fs' fvs s0 hfree hcf hfv hfs')
                fun _ _ ⟨h, hc', hh⟩ => ⟨h, fun _ => ⟨.record _ hc', .namedRecord hl hh⟩⟩)
            · exact stuck_bind
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- known as a union member
      rename_i n g tag p
      have hg : fieldsHavePosition g = false := by simpa [Ty.positionOk, Ty.hasPosition] using hok
      split at hb
      · rename_i nm mems hl
        have hfree := named_members_noPosition hg hl
        split at hb
        · rename_i mt hmt
          obtain ⟨p', hp', rfl⟩ := except_map_ok hb
          have hmfree : mt.hasPosition = false := fieldsHavePosition_lookup hfree hmt
          cases hc with
          | tagged _ hw =>
              rename_i w
              simp only [conform, hl]
              have hfw : Fits w := by cases hf; assumption
              refine Hoare.map' (conformMember_lookup hmt (Hoare.post
                (bindTo_sound mt what p p' w s0 (positionOk_sub hmfree) hw hfw hp') ?_))
              intro w' _ ⟨h, hr⟩
              have := hr (posBound_free hmfree)
              exact ⟨h, fun _ => ⟨.tagged _ this.1, .namedUnion hl hmt this.2⟩⟩
        · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- known as one of several union members (finding #894)
      rename_i n g ms
      have hg : fieldsHavePosition g = false := by simpa [Ty.positionOk, Ty.hasPosition] using hok
      split at hb
      · rename_i nm mems hl
        have hfree := named_members_noPosition hg hl
        obtain ⟨rs, hrs, rfl⟩ := except_map_ok hb
        cases hc with
        | @tags _ tag a w hm hw =>
            have hlt : sizeOf a < sizeOf (AVal.tags ms) := by
              have := List.sizeOf_lt_of_mem hm
              simp only [AVal.tags.sizeOf_spec, Prod.mk.sizeOf_spec] at this ⊢
              omega
            obtain ⟨mt, a', hmt, ha', hmem⟩ := bindTags_mem hrs hm
            have hmfree : mt.hasPosition = false := fieldsHavePosition_lookup hfree hmt
            simp only [conform, hl]
            have hfw : Fits w := by cases hf; assumption
            refine Hoare.map' (conformMember_lookup hmt (Hoare.post
              (bindTo_sound mt what a a' w s0 (positionOk_sub hmfree) hw hfw ha') ?_))
            intro w' _ ⟨h, hr⟩
            have := hr (posBound_free hmfree)
            exact ⟨h, fun _ => ⟨.tags hmem this.1, .namedUnion hl hmt this.2⟩⟩
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- a float known by its keys, finite, bound to a float type of its format whose
      -- bounds contain them (finding #480)
      split at hb
      · rename_i nm d lo hi _ f l h hcond
        cases hb
        obtain ⟨hfd, hlo, hhi, hl, hh⟩ := hcond
        subst hfd
        cases hc with
        | fltv hk =>
            rename_i y
            obtain ⟨hn, h1, h2⟩ := hk
            obtain ⟨y', hy', hk', hn'⟩ := IeeeSound.normFloat_finite (b := y) (by omega) (by omega)
            simp only [conform, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hy']
            rw [if_pos ⟨by omega, by omega⟩]
            exact Hoare.pure' fun _ hs => ⟨hs, fun _ =>
              ⟨.fltv ⟨hn', by omega, by omega⟩, .float (normFloat_idem hy') (by omega) (by omega)⟩⟩
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- a float known by its bounds, bound to a float type whose bounds contain them
      split at hb
      · rename_i hsub
        cases hb
        cases hc with
        | ofTy hty =>
            cases hty with
            | float hn hl hh =>
                simp only [conform, hsub.1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn]
                have h1 := Int.le_trans hsub.2.1 hl
                have h2 := Int.le_trans hh hsub.2.2
                rw [if_pos ⟨h1, h2⟩]
                exact Hoare.pure' fun _ h => ⟨h, fun _ => ⟨.ofTy (.float hn h1 h2), .float hn h1 h2⟩⟩
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- a literal bound to a subset of its enumeration (finding #2780): no value has the type,
      -- so the interpreter is stuck on the binding
      rename_i nm ls w e o
      split at hb
      · cases hb
        cases hc
        simp only [conform]
        exact stuck_bind
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- literals, one of several, bound to a subset of their enumeration (finding #2780)
      rename_i nm ls w e os
      split at hb
      · cases hb
        cases hc
        simp only [conform]
        exact stuck_bind
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- known only by its type
      rename_i t' _
      split at hb
      · rename_i hcond
        cases hb
        cases hc with
        | ofTy hty =>
            by_cases heq : t = t'
            · subst heq
              exact Hoare.conseq (conform_of_hasTy s0 hty) (fun _ h => h)
                (fun v' _ ⟨h, e⟩ => ⟨h, fun _ => by subst e; exact ⟨.ofTy hty, hty⟩⟩) (fun _ _ h => h.elim)
            · have hun : t.checked = false := by
                simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
                exact hcond.resolve_left heq
              exact Hoare.conseq (conform_spec' t v s0 hok) (fun _ h => h)
                (fun v' _ ⟨h, h1, _⟩ => ⟨h, fun hpb => ⟨.ofTy (h1 hpb), h1 hpb⟩⟩)
                (fun _ _ ⟨h, h2⟩ => ⟨h, h2 hun⟩)
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · -- anything else: no logic check, or unproven
      split at hb
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
      · rename_i hun
        have hun : t.checked = false := by simpa using hun
        cases hb
        exact Hoare.conseq (conform_spec' t v s0 hok) (fun _ h => h)
          (fun v' _ ⟨h, h1, h2⟩ => ⟨h, fun hpb => by
            have e := h2 hun
            subst e
            refine ⟨?_, h1 hpb⟩
            split
            · exact topOf_conc' hok (h1 hpb) hf
            · exact hc⟩)
          (fun _ _ ⟨h, h2⟩ => ⟨h, h2 hun⟩)

theorem bindFields_sound : ∀ (fts : List (String × Ty)) (what : String) (fs fs' : List (String × AVal))
    (fvs : List (String × Val)) (s0 : St), fieldsHavePosition fts = false → ConcFields fs fvs →
    (∀ p ∈ fvs, Fits p.2) → bindFields what fts fs = .ok fs' →
    Hoare (· = s0) (conformFields fts fvs)
      (fun fvs' s => s = s0 ∧ ConcFields fs' fvs' ∧ HasTyFields fts fvs') (fun e s => s = s0 ∧ NoOverflow e)
  | fts, what, fs, fs', fvs, s0, hp, hc, hf, hb => by
    unfold bindFields at hb
    split at hb
    · cases hb; cases hc
      rw [conformFields]; exact Hoare.pure' fun _ h => ⟨h, .nil, .nil⟩
    · rename_i f t fts g a fs
      split at hb
      · rename_i hfg
        have : f = g := by simpa using hfg
        subst this
        obtain ⟨a', ha', hb⟩ := except_bind_ok hb
        obtain ⟨rest, hrest, hb⟩ := except_bind_ok hb
        cases hb
        cases hc with
        | cons hca hcs =>
            rename_i v fvs
            simp only [fieldsHavePosition, Bool.or_eq_false_iff] at hp
            rw [conformFields]
            simp only [beq_self_eq_true, ↓reduceIte]
            refine Hoare.bind' (bindTo_sound t _ a a' v s0 (positionOk_sub hp.1) hca
              (hf _ (List.mem_cons_self ..)) ha') fun v' => ?_
            refine Hoare.bind' (Hoare.conseq (Hoare.keep (R := BindPost t a' v')
              (bindFields_sound fts what fs rest fvs s0 hp.2 hcs (fun q hq => hf q (List.mem_cons_of_mem _ hq)) hrest))
              (fun _ h => h) (fun _ _ h => h) (fun _ _ h => h)) fun fvs' => ?_
            exact Hoare.pure' fun _ ⟨⟨h, hc', hh⟩, hv⟩ =>
              ⟨h, .cons (hv (posBound_free hp.1)).1 hc', .cons (hv (posBound_free hp.1)).2 hh⟩
      · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
    · simp [unproven, throw, throwThe, MonadExceptOf.throw] at hb
end

/-- A field of a record of values of its fields' types is a value of the field's type. -/
theorem HasTyFields.lookup : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)}, HasTyFields fts fvs →
    ∀ {f : String} {t : Ty} {w : Val}, fts.lookup f = some t → fvs.lookup f = some w → HasTy t w
  | _, _, .nil, _, _, _, ht, _ => by simp at ht
  | _, _, .cons (f := g) hv rest, f, t, w, ht, hw => by
      by_cases hfg : f = g
      · subst hfg
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at ht hw
        subst ht; subst hw; exact hv
      · have e : (f == g) = false := by simpa using hfg
        simp only [List.lookup_cons, e] at ht hw
        exact HasTyFields.lookup rest ht hw

mutual
/-- Every value of a type that fits is admitted by the type's declared range
(positions are within `1..MAX_LENGTH`). -/
theorem topOf_conc_any : ∀ {t : Ty} {v : Val}, HasTy t v → Fits v → Conc (topOf t) v
  | _, _, .range (ex := ex) h1 h2 h3, _ => by
      cases ex with
      | nil => rw [topOf]; exact .int (Itv.mem_range h1 h2)
      | cons _ _ => simp only [topOf]; exact .ofTy (.range h1 h2 h3)
  | _, _, h@(.integral _), _ => by rw [topOf]; exact .ofTy h
  | _, _, .decimal h1 h2, _ => by rw [topOf]; exact .dec _ (Itv.mem_range h1 h2)
  | _, _, .float hb h1 h2, _ => by
      rw [topOf]; exact .fltv ⟨IeeeSound.nan_of_norm hb, h1, h2⟩
  | _, _, h@(.boolean _), _ => .ofTy h
  | _, _, h@(.enum _), _ => .ofTy h
  | _, _, .record h, hf => by
      rw [topOf]; cases hf
      exact .record _ (topFields_conc_any h ‹_›)
  | _, _, .union ht hpay, hf => by
      rw [topOf]
      cases hf
      exact .tags (topFields_mem_lookup ht) (topOf_conc_any hpay ‹_›)
  | _, _, .none _, _ => by rw [topOf]; exact .none _
  | _, _, .some h, hf => by
      rw [topOf]; cases hf
      exact .some (topOf_conc_any h ‹_›)
  | _, _, .list h, hf => by
      rw [topOf]; cases hf
      exact .list (len_of_fits ‹_›) fun w hw => topOf_conc_any (h w hw) (‹∀ w ∈ _, Fits w› w hw)
  | _, _, .set h, hf => by
      rw [topOf]; cases hf
      exact .set (len_of_fits ‹_›) fun w hw => topOf_conc_any (h w hw) (‹∀ w ∈ _, Fits w› w hw)
  | _, _, .map hk hv, hf => by
      rw [topOf]
      obtain ⟨hl, hfk, hfv⟩ := hf.map_inv
      exact .dict (len_of_fits hl) (fun kv hkv => topOf_conc_any (hk kv hkv) (hfk kv hkv))
        (fun kv hkv => topOf_conc_any (hv kv hkv) (hfv kv hkv)) (fun _ h => by cases h)
  | _, _, .position h1 h2, _ => by
      rw [topOf]; exact .int (Itv.mem_range h1 (by rw [← maxLength_eq]; exact_mod_cast h2))
  | _, _, h@(.fn _), _ => .ofTy h
  | _, _, .iter h, hf => by
      rw [topOf]
      cases hf with
      | iter _ _ hs => exact .iter fun w hw => topOf_conc_any (h w hw) (hs.list_inv.2 w hw)
  | _, _, h@.handle, _ => .ofTy h
  | _, _, h@(.namedRecord _ _), _ => .ofTy h
  | _, _, h@(.namedUnion _ _ _), _ => .ofTy h

theorem topFields_conc_any : ∀ {fts : List (String × Ty)} {fvs : List (String × Val)},
    HasTyFields fts fvs → (∀ p ∈ fvs, Fits p.2) → ConcFields (topFields fts) fvs
  | _, _, .nil, _ => by rw [topFields]; exact .nil
  | _, _, .cons h hs, hf => by
      rw [topFields]
      exact .cons (topOf_conc_any h (hf _ (List.mem_cons_self ..)))
        (topFields_conc_any hs fun p hq => hf p (List.mem_cons_of_mem _ hq))
end

end Core
