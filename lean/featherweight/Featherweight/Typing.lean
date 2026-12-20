/-
Featherweight Brava — what a static type says of a run-time value, for
positions (R51; towards T7).

`ValTy env t v`: if `t` mentions a position type, every position inside `v`
is a valid position of the current value of its list in `env`. A type with
no position says nothing here (`free`). `Check` keeps this true of every
live binding (positions of a list that may have changed length are dead),
and the typing rules keep it true of every expression. The proof layer
relies on it for a positioned subscript (the index is a valid position) and
for the position operations.
-/
import Featherweight.Agree

namespace Core

open Core.Proof

/-- Every position inside the value is valid for its list's current value. -/
inductive ValTy (env : List (String × Binding)) : Ty → Val → Prop
  | free {t : Ty} {v : Val} : t.hasPosition = false → ValTy env t v
  | pos {xs : String} {n : Int} {b : Binding} {vs : List Val} :
      env.lookup xs = some b → b.val = some (.list vs) → 1 ≤ n → n ≤ vs.length →
      ValTy env (.position xs) (.int n)
  | none (t : Ty) : ValTy env (.opt t) .none
  | some {t : Ty} {w : Val} : ValTy env t w → ValTy env (.opt t) (.some w)
  | list {t : Ty} {ws : List Val} : (∀ w ∈ ws, ValTy env t w) → ValTy env (.list t) (.list ws)
  | set {t : Ty} {ws : List Val} : (∀ w ∈ ws, ValTy env t w) → ValTy env (.set t) (.set ws)
  | map {k vt : Ty} {es : List (Val × Val)} :
      (∀ kv ∈ es, ValTy env k kv.1) → (∀ kv ∈ es, ValTy env vt kv.2) → ValTy env (.map k vt) (.map es)
  | record {n m : String} {fts : List (String × Ty)} {fvs : List (String × Val)} :
      (∀ f t w, fts.lookup f = some t → fvs.lookup f = some w → ValTy env t w) →
      ValTy env (.record n fts) (.record m fvs)
  | union {n : String} {ms : List (String × Ty)} {tag : String} {p : Val} :
      (∀ t, ms.lookup tag = some t → ValTy env t p) → ValTy env (.union n ms) (.tagged tag p)
  /-- A member of a recursive group (#897): as its definition, closed with the group. -/
  | named {n : String} {g : List (String × Ty)} {u : Ty} {v : Val} :
      (Ty.named n g).unfold = some u → ValTy env u v → ValTy env (.named n g) v

namespace ValTy

variable {env : List (String × Binding)}

/-- A valid position: its list is a live list binding, and it lies in
`1..count`. -/
def Valid (env : List (String × Binding)) (xs : String) (n : Int) : Prop :=
  ∃ (b : Binding) (vs : List Val), env.lookup xs = Option.some b ∧ b.val = Option.some (Val.list vs) ∧ 1 ≤ n ∧ n ≤ vs.length

theorem position_inv {xs : String} {v : Val} (h : ValTy env (.position xs) v) :
    ∃ n, v = .int n ∧ Valid env xs n := by
  cases h with
  | free h => simp [Ty.hasPosition] at h
  | pos hb hv h1 h2 => exact ⟨_, rfl, _, _, hb, hv, h1, h2⟩

theorem opt_inv {t : Ty} {w : Val} (h : ValTy env (.opt t) (Val.some w)) : ValTy env t w := by
  cases h with
  | free h => exact .free (by simpa [Ty.hasPosition] using h)
  | some h => exact h

theorem list_inv {t : Ty} {ws : List Val} (h : ValTy env (.list t) (.list ws)) :
    ∀ w ∈ ws, ValTy env t w := by
  cases h with
  | free h => exact fun _ _ => .free (by simpa [Ty.hasPosition] using h)
  | list h => exact h

theorem set_inv {t : Ty} {ws : List Val} (h : ValTy env (.set t) (.set ws)) :
    ∀ w ∈ ws, ValTy env t w := by
  cases h with
  | free h => exact fun _ _ => .free (by simpa [Ty.hasPosition] using h)
  | set h => exact h

theorem map_inv {k vt : Ty} {es : List (Val × Val)} (h : ValTy env (.map k vt) (.map es)) :
    ∀ kv ∈ es, ValTy env k kv.1 ∧ ValTy env vt kv.2 := by
  cases h with
  | free h =>
      simp [Ty.hasPosition] at h
      exact fun _ _ => ⟨.free h.1, .free h.2⟩
  | map h1 h2 => exact fun kv hkv => ⟨h1 kv hkv, h2 kv hkv⟩

theorem fieldsHavePosition_lookup' {f : String} {t : Ty} :
    ∀ {fts : List (String × Ty)}, fieldsHavePosition fts = false → fts.lookup f = Option.some t →
      t.hasPosition = false
  | [], _, h => by simp at h
  | (g, t') :: fts, hp, h => by
      simp only [fieldsHavePosition, Bool.or_eq_false_iff] at hp
      simp only [List.lookup_cons] at h
      split at h
      · cases h; exact hp.1
      · exact fieldsHavePosition_lookup' hp.2 h

theorem record_inv {n m : String} {fts : List (String × Ty)} {fvs : List (String × Val)}
    (h : ValTy env (.record n fts) (.record m fvs)) :
    ∀ f t w, fts.lookup f = Option.some t → fvs.lookup f = Option.some w → ValTy env t w := by
  cases h with
  | free h =>
      intro f t w ht _
      exact .free (fieldsHavePosition_lookup' (by simpa [Ty.hasPosition] using h) ht)
  | record h => exact h

theorem union_inv {n : String} {ms : List (String × Ty)} {tag : String} {p : Val}
    (h : ValTy env (.union n ms) (.tagged tag p)) : ∀ t, ms.lookup tag = Option.some t → ValTy env t p := by
  cases h with
  | free h =>
      intro t ht
      exact .free (fieldsHavePosition_lookup' (by simpa [Ty.hasPosition] using h) ht)
  | union h => exact h

/-- A value of a recursive group's member, as its definition (#897). -/
theorem named_inv {n : String} {g : List (String × Ty)} {u : Ty} {v : Val}
    (hu : (Ty.named n g).unfold = Option.some u) (h : ValTy env (.named n g) v) : ValTy env u v := by
  cases h with
  | free h => exact .free (Ty.unfold_hasPosition hu h)
  | named hu' hw => rw [hu] at hu'; cases hu'; exact hw

end ValTy

/-! ## `fits` keeps what a type says -/

mutual
/-- A type a position-free type fits is position-free (`fits` never turns an
integer into a position). -/
theorem fits_free : ∀ {a b : Ty}, fits a b = true → a.hasPosition = false → b.hasPosition = false
  | a, b, h, ha => by
    unfold fits at h
    split at h <;> (try simp only [Bool.and_eq_true, beq_iff_eq] at h) <;> (try simp [Ty.hasPosition] at ha ⊢)
    all_goals first
      | rfl
      | (cases h; simp_all [Ty.hasPosition])
      | (obtain ⟨rfl, h⟩ := h; exact fieldsFit_free h ha)
      | exact fits_free h ha
      | (obtain ⟨h1, h2⟩ := h; exact ⟨fits_free h1 ha.1, fits_free h2 ha.2⟩)
      | (subst h; simp_all [Ty.hasPosition])
      | simp_all [Ty.hasPosition]

theorem fieldsFit_free : ∀ {fa fb : List (String × Ty)}, fieldsFit fa fb = true →
    fieldsHavePosition fa = false → fieldsHavePosition fb = false
  | [], [], _, _ => rfl
  | (f, a) :: fa, (g, b) :: fb, h, ha => by
      simp only [fieldsFit, Bool.and_eq_true, beq_iff_eq] at h
      simp only [fieldsHavePosition, Bool.or_eq_false_iff] at ha ⊢
      exact ⟨fits_free h.1.2 ha.1, fieldsFit_free h.2 ha.2⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [fieldsFit] at h
end

mutual
theorem fits_valTy {env : List (String × Binding)} : ∀ {a b : Ty} {v : Val}, fits a b = true →
    ValTy env a v → ValTy env b v
  | a, b, v, h, hv => by
    by_cases hb : b.hasPosition = false
    · exact .free hb
    cases hv with
    | free ha => exact absurd (fits_free h ha) hb
    | pos hb' hv' h1 h2 =>
        cases b <;> simp [fits] at h
        all_goals first | (subst h; exact .pos hb' hv' h1 h2) | (simp [Ty.hasPosition] at hb)
    | none t => cases b <;> simp [fits] at h; exact .none _
    | some hw => cases b <;> simp [fits] at h; exact .some (fits_valTy h hw)
    | list hw => cases b <;> simp [fits] at h; exact .list fun w hm => fits_valTy h (hw w hm)
    | set hw => cases b <;> simp [fits] at h; exact .set fun w hm => fits_valTy h (hw w hm)
    | map hk hw =>
        cases b <;> simp [fits] at h
        exact .map (fun kv hm => fits_valTy h.1 (hk kv hm)) (fun kv hm => fits_valTy h.2 (hw kv hm))
    | record hf =>
        cases b <;> simp [fits] at h
        exact .record fun f t w ht hw => fieldsFit_valTy h.2 f t w ht fun ta hta => hf f ta w hta hw
    | union hf =>
        cases b <;> simp [fits] at h
        exact .union fun t ht => fieldsFit_valTy h.2 _ t _ ht fun ta hta => hf ta hta
    | named hu hw =>
        cases b <;> simp [fits] at h
        obtain ⟨rfl, rfl⟩ := h; exact .named hu hw

theorem fieldsFit_valTy {env : List (String × Binding)} : ∀ {fa fb : List (String × Ty)},
    fieldsFit fa fb = true → ∀ (f : String) (tb : Ty) (w : Val), fb.lookup f = some tb →
    (∀ ta, fa.lookup f = some ta → ValTy env ta w) → ValTy env tb w
  | [], [], _, f, tb, w, ht, _ => by simp at ht
  | (g, a) :: fa, (g', b) :: fb, h, f, tb, w, ht, hf => by
      simp only [fieldsFit, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hab⟩, hrest⟩ := h
      simp only [List.lookup_cons] at ht hf
      split at ht
      · cases ht; rename_i hfg; simp only [hfg] at hf
        exact fits_valTy hab (hf a rfl)
      · rename_i hfg; simp only [hfg] at hf
        exact fieldsFit_valTy hrest f tb w ht hf
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => by simp [fieldsFit] at h

end

/-- A valid position stays valid where its list keeps its length. -/
theorem ValTy.relist {env env' : List (String × Binding)} {t : Ty} {w : Val} (hok : t.positionOk = true)
    (hl : ∀ (xs : String), t.positionList? = Option.some xs → ∀ (c : Binding) (vs : List Val),
      env.lookup xs = Option.some c → c.val = Option.some (Val.list vs) →
      ∃ (c' : Binding) (vs' : List Val), env'.lookup xs = Option.some c' ∧ c'.val = Option.some (Val.list vs') ∧
        vs'.length = vs.length)
    (h : ValTy env t w) : ValTy env' t w := by
  by_cases hp : ∃ xs, t = .position xs ∨ t = .opt (.position xs)
  · obtain ⟨xs, rfl | rfl⟩ := hp
    · obtain ⟨n, rfl, c, vs, hc, hv, h1, h2⟩ := h.position_inv
      obtain ⟨c', vs', hc', hv', hlen⟩ := hl xs rfl c vs hc hv
      exact .pos hc' hv' h1 (by rw [hlen]; exact h2)
    · cases w with
      | none => exact .none _
      | some w =>
          obtain ⟨n, rfl, c, vs, hc, hv, h1, h2⟩ := h.opt_inv.position_inv
          obtain ⟨c', vs', hc', hv', hlen⟩ := hl xs rfl c vs hc hv
          exact .some (.pos hc' hv' h1 (by rw [hlen]; exact h2))
      | _ => cases h with | free h => exact .free h
  · have hf : t.hasPosition = false := by
      unfold Ty.positionOk at hok
      split at hok
      · exact absurd ⟨_, .inl rfl⟩ hp
      · exact absurd ⟨_, .inr rfl⟩ hp
      · simpa using hok
    exact .free hf

end Core
