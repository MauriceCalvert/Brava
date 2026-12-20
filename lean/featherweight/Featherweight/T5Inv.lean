/-
Featherweight Brava — T5: the frame invariant under the frame operations.
-/
import Featherweight.T5Sim
import Featherweight.T4

namespace Core
namespace Deloan

open Core.Proof

theorem mem_of_lookup : ∀ {e : BEnv} {x : String} {b : Binding}, e.lookup x = some b → (x, b) ∈ e
  | [], _, _, h => by cases h
  | (y, c) :: e, x, b, h => by
      simp only [List.lookup_cons] at h
      split at h
      · rename_i hy
        have : x = y := by simpa using hy
        subst this; cases h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem lookup_none_iff {e : BEnv} {x : String} : e.lookup x = none ↔ x ∉ e.map Prod.fst := by
  induction e with
  | nil => simp
  | cons q e ih =>
      obtain ⟨y, b⟩ := q
      simp only [List.lookup_cons, List.map_cons, List.mem_cons, not_or]
      by_cases h : x = y
      · subst h; simp
      · have : (x == y) = false := by simpa using h
        simp [this, h, ih]

theorem lookup_of_mem_nd : ∀ {e : BEnv} {x : String} {b : Binding}, (e.map Prod.fst).Nodup → (x, b) ∈ e →
    e.lookup x = some b
  | [], _, _, _, h => by cases h
  | (y, c) :: e, x, b, hn, h => by
      simp only [List.map_cons, List.nodup_cons] at hn
      simp only [List.lookup_cons]
      cases h with
      | head => simp
      | tail _ h =>
          have hx : x ≠ y := fun he => hn.1 (by subst he; exact List.mem_map_of_mem (f := Prod.fst) h)
          have : (x == y) = false := by simpa using hx
          simp only [this]
          exact lookup_of_mem_nd hn.2 h

theorem mem_updateEnv {x : String} {f : Binding → Binding} : ∀ {e : BEnv} {y : String} {b' : Binding},
    (y, b') ∈ updateEnv x f e → (y, b') ∈ e ∨ (y = x ∧ ∃ b, (x, b) ∈ e ∧ b' = f b)
  | [], _, _, h => by cases h
  | (z, c) :: e, y, b', h => by
      unfold updateEnv at h
      split at h
      · rename_i hz
        have hz : z = x := by simpa using hz
        subst hz
        cases h with
        | head => exact .inr ⟨rfl, c, List.mem_cons_self .., rfl⟩
        | tail _ h => exact .inl (List.mem_cons_of_mem _ h)
      · cases h with
        | head => exact .inl (List.mem_cons_self ..)
        | tail _ h =>
            rcases mem_updateEnv h with h | ⟨hy, b, hb, he⟩
            · exact .inl (List.mem_cons_of_mem _ h)
            · exact .inr ⟨hy, b, List.mem_cons_of_mem _ hb, he⟩

theorem lookup_updateEnv_eq {x : String} {f : Binding → Binding} :
    ∀ {e : BEnv} {b : Binding}, e.lookup x = some b → (updateEnv x f e).lookup x = some (f b)
  | [], _, h => by cases h
  | (z, c) :: e, b, h => by
      by_cases hz : z = x
      · subst hz
        have h' : c = b := by
          rw [List.lookup_cons, beq_self_eq_true] at h; exact Option.some.inj h
        subst h'
        show (if (z == z) = true then (z, f c) :: e else (z, c) :: updateEnv z f e).lookup z = some (f c)
        rw [beq_self_eq_true, if_pos rfl, List.lookup_cons, beq_self_eq_true]
      · have hzx : (z == x) = false := beq_false_of_ne hz
        have hxz : (x == z) = false := beq_false_of_ne (Ne.symm hz)
        have h' : e.lookup x = some b := by rw [List.lookup_cons, hxz] at h; exact h
        show (if (z == x) = true then (z, f c) :: e else (z, c) :: updateEnv x f e).lookup x = some (f b)
        rw [hzx]
        simp only [Bool.false_eq_true, ↓reduceIte, List.lookup_cons, hxz]
        exact lookup_updateEnv_eq h'

/-- Values that the lent and mutable variables may hold: not handles. -/
theorem Inv.notHandle {p : Program} {F : Fn} {e : BEnv} (hI : Inv p F e) {x : String} {b : Binding} {t : Ty}
    {v : Val} (hm : (x, b) ∈ e) (ht : b.ty = some t) (hl : LoanTy t) (hv : b.val = some v)
    (hxl : x ∈ loanedNames p) : ∀ i, v ≠ .handle i :=
  not_handle_of_loanTy hl (hI.typed x b hm (.inl hxl) t v ht hl.1 hv)

theorem Inv.cons' {p : Program} {F : Fn} {e : BEnv} (hI : Inv p F e) {x : String} {ty : Option Ty} {v : Val}
    (hx : x ∉ e.map Prod.fst) (hf : FreshName x)
    (ht : TypedName p F x → ∀ t, ty = some t → t.hasPosition = false → HasTy t v)
    (hl : x ∈ loanedNames p → ∀ t, ty = some t → LoanTy t)
    (hp : ∀ q ∈ F.params, x = q.name → ty = some q.ty) :
    Inv p F ((x, ⟨ty, some v⟩) :: e) where
  nd := by simp only [List.map_cons, List.nodup_cons]; exact ⟨hx, hI.nd⟩
  typed := by
    intro y b hm hy t w hb hpos hw
    cases hm with
    | head => simp only at hw hb; cases hw; exact ht hy t hb hpos
    | tail _ hm => exact hI.typed y b hm hy t w hb hpos hw
  fresh := by
    intro y hy
    simp only [List.map_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hf
    · exact hI.fresh y hy
  lent := by
    intro y b hm hyl t hb
    cases hm with
    | head => exact hl hyl t hb
    | tail _ hm => exact hI.lent y b hm hyl t hb
  params := by
    intro y b hm q hq hy
    cases hm with
    | head => exact hp q hq hy
    | tail _ hm => exact hI.params y b hm q hq hy

theorem Inv.cons {p : Program} {F : Fn} {e : BEnv} (hI : Inv p F e) {x : String} {ty : Option Ty} {v : Val}
    (hx : x ∉ e.map Prod.fst) (hf : FreshName x)
    (ht : ∀ t, ty = some t → t.hasPosition = false → HasTy t v)
    (hl : x ∈ loanedNames p → ∀ t, ty = some t → LoanTy t)
    (hp : ∀ q ∈ F.params, x = q.name → ty = some q.ty) :
    Inv p F ((x, ⟨ty, some v⟩) :: e) :=
  hI.cons' hx hf (fun _ => ht) hl hp

theorem Inv.update {p : Program} {F : Fn} {e : BEnv} (hI : Inv p F e) {x : String} {o : Option Val}
    (ht : ∀ b v, (x, b) ∈ e → o = some v → ∀ t, b.ty = some t → t.hasPosition = false → HasTy t v) :
    Inv p F (updateEnv x (fun b => { b with val := o }) e) where
  nd := by rw [updateEnv_fst]; exact hI.nd
  typed := by
    intro y b' hm hy t w hb hpos hw
    rcases mem_updateEnv hm with hm | ⟨rfl, b, hb0, rfl⟩
    · exact hI.typed y b' hm hy t w hb hpos hw
    · exact ht b w hb0 hw t hb hpos
  fresh := by rw [updateEnv_fst]; exact hI.fresh
  lent := by
    intro y b' hm hyl t hb
    rcases mem_updateEnv hm with hm | ⟨rfl, b, hb0, rfl⟩
    · exact hI.lent y b' hm hyl t hb
    · exact hI.lent _ b hb0 hyl t hb
  params := by
    intro y b' hm q hq hy
    rcases mem_updateEnv hm with hm | ⟨rfl, b, hb0, rfl⟩
    · exact hI.params y b' hm q hq hy
    · exact hI.params _ b hb0 q hq hy

/-- `Inv.update`, asking the value's type only of a name `Inv.typed` constrains. -/
theorem Inv.update' {p : Program} {F : Fn} {e : BEnv} (hI : Inv p F e) {x : String} {o : Option Val}
    (ht : ∀ b v, (x, b) ∈ e → TypedName p F x → o = some v → ∀ t, b.ty = some t → t.hasPosition = false →
      HasTy t v) :
    Inv p F (updateEnv x (fun b => { b with val := o }) e) where
  nd := by rw [updateEnv_fst]; exact hI.nd
  typed := by
    intro y b' hm hy t w hb hpos hw
    rcases mem_updateEnv hm with hm | ⟨rfl, b, hb0, rfl⟩
    · exact hI.typed y b' hm hy t w hb hpos hw
    · exact ht b w hb0 hy hw t hb hpos
  fresh := by rw [updateEnv_fst]; exact hI.fresh
  lent := by
    intro y b' hm hyl t hb
    rcases mem_updateEnv hm with hm | ⟨rfl, b, hb0, rfl⟩
    · exact hI.lent y b' hm hyl t hb
    · exact hI.lent _ b hb0 hyl t hb
  params := by
    intro y b' hm q hq hy
    rcases mem_updateEnv hm with hm | ⟨rfl, b, hb0, rfl⟩
    · exact hI.params y b' hm q hq hy
    · exact hI.params _ b hb0 q hq hy

theorem Inv.suffix {p : Program} {F : Fn} {e e' : BEnv} (hI : Inv p F e) (hs : e' <:+ e) : Inv p F e' where
  nd := hI.nd.sublist (hs.sublist.map _)
  typed := fun y b hm => hI.typed y b (hs.subset hm)
  fresh := fun y hy => hI.fresh y ((hs.sublist.map Prod.fst).subset hy)
  lent := fun y b hm => hI.lent y b (hs.subset hm)
  params := fun y b hm => hI.params y b (hs.subset hm)

/-! ## Live parameters (in a loan copy) -/

theorem LiveP.cons {ps : List Param} {e : BEnv} (h : LiveP ps e) {x : String} {b : Binding}
    (hx : x ∉ ps.map (·.name)) : LiveP ps ((x, b) :: e) := by
  intro q hq
  obtain ⟨c, v, h1, h2⟩ := h q hq
  have : (q.name == x) = false := by
    have : q.name ≠ x := fun he => hx (he ▸ List.mem_map_of_mem hq)
    simpa using this
  exact ⟨c, v, by simp [List.lookup_cons, this, h1], h2⟩

theorem LiveP.update {ps : List Param} {e : BEnv} (h : LiveP ps e) (x : String) (v : Val) :
    LiveP ps (updateEnv x (fun b => { b with val := some v }) e) := by
  intro q hq
  obtain ⟨c, w, h1, h2⟩ := h q hq
  by_cases hx : q.name = x
  · subst hx
    exact ⟨_, v, lookup_updateEnv_eq h1, rfl⟩
  · exact ⟨c, w, by rw [t4_noAlias x q.name _ hx]; exact h1, h2⟩

theorem LiveP.suffix {ps : List Param} {e e' : BEnv} (h : LiveP ps e) (hs : e' <:+ e) (hn : (e.map Prod.fst).Nodup)
    (hin : ∀ q ∈ ps, q.name ∈ e'.map Prod.fst) : LiveP ps e' := by
  intro q hq
  obtain ⟨c, v, h1, h2⟩ := h q hq
  have hm := hin q hq
  obtain ⟨⟨y, c'⟩, hm', hy⟩ := List.mem_map.mp hm
  simp only at hy
  subst hy
  have h3 := lookup_of_mem_nd hn (hs.subset hm')
  rw [h1] at h3
  cases h3
  exact ⟨c, v, lookup_of_mem_nd (hn.sublist (hs.sublist.map _)) hm', h2⟩

/-- In a suffix of a frame with distinct names, a binding found is the frame's. -/
theorem lookup_suffix {e e' : BEnv} (hs : e' <:+ e) (hn : (e.map Prod.fst).Nodup) {x : String} {b : Binding}
    (h : e'.lookup x = some b) : e.lookup x = some b :=
  lookup_of_mem_nd hn (hs.subset (mem_of_lookup h))

theorem mapM_mono {g g' : Param → Option Val} (hg : ∀ q v, g' q = some v → g q = some v) :
    ∀ {ps : List Param} {fins : List Val}, ps.mapM g' = some fins → ps.mapM g = some fins
  | [], _, h => h
  | q :: ps, fins, h => by
      rw [List.mapM_cons] at h ⊢
      cases h1 : g' q with
      | none => rw [h1] at h; simp at h
      | some v =>
          rw [h1] at h
          rw [hg q v h1]
          cases h2 : ps.mapM g' with
          | none => rw [h2] at h; simp at h
          | some vs =>
              rw [h2] at h
              rw [mapM_mono hg h2]
              exact h

theorem readAll_suffix {ps : List Param} {e e' : BEnv} (hs : e' <:+ e) (hn : (e.map Prod.fst).Nodup)
    {fins : List Val} (h : readAll ps e' = some fins) : readAll ps e = some fins := by
  unfold readAll at h ⊢
  refine mapM_mono (fun q v hv => ?_) h
  cases h1 : e'.lookup q.name with
  | none => rw [h1] at hv; cases hv
  | some b => rw [h1] at hv; rw [lookup_suffix hs hn h1]; exact hv

end Deloan
end Core
