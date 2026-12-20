import Counted.Holders

/-!
# The counting invariant (every program)

`InvA s`: every live cell is below `next`; a live cell that is not immortal has a count equal to
its number of holders, and at least one; every holder is live; an immortal cell's children are
immortal; and the cells are acyclic (a rank that falls along every reference field). The
lemmas below give it for each kind of heap change: none (`of_count`), `dup`s (`of_incAll`), an
`acquire` (`of_alloc`), an in-place update of a unique cell (`of_inplace`) and a drain step
(`of_drain`).
-/

namespace Counted

set_option linter.deprecated false

structure InvA (s : St) : Prop where
  bound : ∀ a c, s.heap a = some c → a < s.next
  count : ∀ a c, s.heap a = some c → c.immortal = false →
    c.count = (holders s).count a ∧ 0 < c.count
  live : ∀ a ∈ holders s, (s.heap a).isSome = true
  imm : ∀ a c, s.heap a = some c → c.immortal = true →
    ∀ b ∈ refsOf c.fields, ∃ c', s.heap b = some c' ∧ c'.immortal = true
  acyc : ∃ rk : Nat → Nat, ∀ a c, s.heap a = some c → ∀ b ∈ refsOf c.fields, rk b < rk a

theorem isSome_iff' {o : Option Cell} : o.isSome = true ↔ ∃ c, o = some c := by
  cases o <;> simp

theorem InvA.lt_of_live {s : St} (hi : InvA s) {a : Nat} (h : (s.heap a).isSome = true) : a < s.next := by
  obtain ⟨c, hc⟩ := isSome_iff'.mp h; exact hi.bound a c hc

theorem InvA.next_free {s : St} (hi : InvA s) : s.heap s.next = none := by
  cases h : s.heap s.next with
  | none => rfl
  | some c => exact absurd (hi.bound _ c h) (Nat.lt_irrefl _)

theorem InvA.count_next {s : St} (hi : InvA s) : (holders s).count s.next = 0 := by
  rcases Nat.eq_zero_or_pos ((holders s).count s.next) with h | h
  · exact h
  · have := hi.live _ (List.count_pos_iff.mp h)
    rw [hi.next_free] at this; simp at this

theorem mem_of_count {l : List Nat} {a : Nat} (h : 0 < l.count a) : a ∈ l := List.count_pos_iff.mp h
theorem count_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : 0 < l.count a := List.count_pos_iff.mpr h

theorem InvA.cell_children_held {s : St} (hi : InvA s) {a : Nat} {c : Cell} (hc : s.heap a = some c)
    {b : Nat} (hb : b ∈ refsOf c.fields) : b ∈ holders s := by
  have : b ∈ cellRefs s.heap s.next := mem_cellRefs_of (hi.bound a c hc) hc hb
  simp [holders, this]

theorem InvA.child_live {s : St} (hi : InvA s) {a : Nat} {c : Cell} (hc : s.heap a = some c)
    {b : Nat} (hb : b ∈ refsOf c.fields) : (s.heap b).isSome = true :=
  hi.live b (hi.cell_children_held hc hb)

/-- No heap change, the same holders. -/
theorem InvA.of_count {s s' : St} (hi : InvA s) (hh : s'.heap = s.heap) (hn : s'.next = s.next)
    (hc : ∀ z, (holders s').count z = (holders s).count z) : InvA s' where
  bound a c h := by rw [hh] at h; rw [hn]; exact hi.bound a c h
  count a c h hm := by rw [hh] at h; rw [hc]; exact hi.count a c h hm
  live a ha := by
    rw [hh]; exact hi.live a (mem_of_count (by rw [← hc]; exact count_of_mem ha))
  imm a c h hm := by rw [hh] at h ⊢; exact hi.imm a c h hm
  acyc := by obtain ⟨rk, hr⟩ := hi.acyc; exact ⟨rk, fun a c h => by rw [hh] at h; exact hr a c h⟩

/-- `dup` of each of `L` (live cells). -/
theorem InvA.of_incAll {s s' : St} (L : List Nat) (hi : InvA s) (hL : ∀ b ∈ L, (s.heap b).isSome = true)
    (hh : s'.heap = incAll s.heap L) (hn : s'.next = s.next)
    (hc : ∀ z, (holders s').count z = (holders s).count z + L.count z) : InvA s' where
  bound a c h := by
    rw [hh, incAll_apply] at h; rw [hn]
    cases h0 : s.heap a with
    | none => simp [h0] at h
    | some c0 => exact hi.bound a c0 h0
  count a c h hm := by
    rw [hh, incAll_apply] at h
    cases h0 : s.heap a with
    | none => simp [h0] at h
    | some c0 =>
      simp [h0] at h; subst h
      have hm0 : c0.immortal = false := by rw [incCell_immortal] at hm; exact hm
      have := hi.count a c0 h0 hm0
      simp [incCell, hm0, hc]; omega
  live a ha := by
    rw [hh, incAll_apply]
    have : 0 < (holders s).count a + L.count a := by rw [← hc]; exact count_of_mem ha
    rcases Nat.eq_zero_or_pos ((holders s).count a) with h0 | h0
    · have := hL a (mem_of_count (by omega)); cases e : s.heap a <;> simp_all
    · have := hi.live a (mem_of_count h0); cases e : s.heap a <;> simp_all
  imm a c h hm := by
    rw [hh, incAll_apply] at h
    cases h0 : s.heap a with
    | none => simp [h0] at h
    | some c0 =>
      simp [h0] at h; subst h
      rw [incCell_immortal] at hm; rw [incCell_fields]
      intro b hb
      obtain ⟨c', h1, h2⟩ := hi.imm a c0 h0 hm b hb
      exact ⟨incCell (L.count b) c', by rw [hh, incAll_apply, h1]; rfl, by rw [incCell_immortal]; exact h2⟩
  acyc := by
    obtain ⟨rk, hr⟩ := hi.acyc
    refine ⟨rk, fun a c h b hb => ?_⟩
    rw [hh, incAll_apply] at h
    cases h0 : s.heap a with
    | none => simp [h0] at h
    | some c0 => simp [h0] at h; subst h; rw [incCell_fields] at hb; exact hr a c0 h0 b hb

def maxRank (rk : Nat → Nat) : List Nat → Nat
  | [] => 0
  | b :: l => max (rk b + 1) (maxRank rk l)

theorem lt_maxRank (rk : Nat → Nat) : ∀ {l : List Nat} {b : Nat}, b ∈ l → rk b < maxRank rk l
  | [], _, h => by simp at h
  | x :: l, b, h => by
    simp only [List.mem_cons] at h
    simp only [maxRank]
    rcases h with rfl | h
    · omega
    · have := lt_maxRank rk h; omega

/-- `acquire`: a fresh cell at `next`, of count 1, whose fields are held. -/
theorem InvA.of_alloc {s s' : St} (c : Cell) (hi : InvA s) (hci : c.immortal = false) (hcc : c.count = 1)
    (hf : ∀ b ∈ refsOf c.fields, b ∈ holders s)
    (hh : s'.heap = upd s.heap s.next (some c)) (hn : s'.next = s.next + 1)
    (hc : ∀ z, (holders s').count z = (holders s).count z + [s.next].count z) : InvA s' where
  bound a c' h := by
    rw [hh, upd_apply] at h; rw [hn]
    by_cases e : a = s.next
    · omega
    · simp [e] at h; have := hi.bound a c' h; omega
  count a c' h hm := by
    rw [hh, upd_apply] at h
    by_cases e : a = s.next
    · subst e; simp at h; subst h
      rw [hc, hi.count_next]; simp [hcc]
    · simp [e] at h; rw [hc, count_singleton_ne e]; simpa using hi.count a c' h hm
  live a ha := by
    rw [hh, upd_apply]
    by_cases e : a = s.next
    · simp [e]
    · simp only [e, ite_false]
      have : 0 < (holders s).count a := by
        have := count_of_mem ha; rw [hc, count_singleton_ne e] at this; simpa using this
      exact hi.live a (mem_of_count this)
  imm a c' h hm := by
    rw [hh, upd_apply] at h
    by_cases e : a = s.next
    · subst e; simp at h; subst h; simp [hci] at hm
    · simp [e] at h
      intro b hb
      obtain ⟨c'', h1, h2⟩ := hi.imm a c' h hm b hb
      have : b ≠ s.next := Nat.ne_of_lt (hi.bound b c'' h1)
      exact ⟨c'', by rw [hh, upd_apply]; simp [this, h1], h2⟩
  acyc := by
    obtain ⟨rk, hr⟩ := hi.acyc
    refine ⟨fun z => if z = s.next then maxRank rk (refsOf c.fields) else rk z, fun a c' h b hb => ?_⟩
    rw [hh, upd_apply] at h
    by_cases e : a = s.next
    · subst e; simp at h; subst h
      have hb' : b ≠ s.next := Nat.ne_of_lt (hi.lt_of_live (hi.live b (hf b hb)))
      simp only [hb', ite_false, ite_true]
      exact lt_maxRank rk hb
    · simp [e] at h
      have hb' : b ≠ s.next := Nat.ne_of_lt (hi.lt_of_live (hi.child_live h hb))
      simp only [hb', e, ite_false]
      exact hr a c' h b hb

/-- An in-place update of a cell nothing else points to. -/
theorem InvA.of_inplace {s s' : St} {a : Nat} {c : Cell} (fs : List Word) (hi : InvA s)
    (ha : s.heap a = some c) (hci : c.immortal = false) (hnc : (cellRefs s.heap s.next).count a = 0)
    (hf : ∀ b ∈ refsOf fs, b ∈ holders s ∧ b ≠ a)
    (hh : s'.heap = upd s.heap a (some { c with fields := fs })) (hn : s'.next = s.next)
    (hc : ∀ z, (holders s').count z = (holders s).count z) : InvA s' where
  bound z c' h := by
    rw [hh, upd_apply] at h; rw [hn]
    by_cases e : z = a
    · subst e; exact hi.bound z c ha
    · simp [e] at h; exact hi.bound z c' h
  count z c' h hm := by
    rw [hh, upd_apply] at h; rw [hc]
    by_cases e : z = a
    · subst e; simp at h; subst h; exact hi.count z c ha hci
    · simp [e] at h; exact hi.count z c' h hm
  live z hz := by
    rw [hh, upd_apply]
    by_cases e : z = a
    · simp [e]
    · simp only [e, ite_false]
      exact hi.live z (mem_of_count (by rw [← hc]; exact count_of_mem hz))
  imm z c' h hm := by
    rw [hh, upd_apply] at h
    by_cases e : z = a
    · subst e; simp at h; subst h; simp [hci] at hm
    · simp [e] at h
      intro b hb
      obtain ⟨c'', h1, h2⟩ := hi.imm z c' h hm b hb
      have : b ≠ a := by intro e'; subst e'; rw [ha] at h1; cases h1; simp [hci] at h2
      exact ⟨c'', by rw [hh, upd_apply]; simp [this, h1], h2⟩
  acyc := by
    obtain ⟨rk, hr⟩ := hi.acyc
    refine ⟨fun z => if z = a then max (rk a) (maxRank rk (refsOf fs)) else rk z, fun z c' h b hb => ?_⟩
    rw [hh, upd_apply] at h
    by_cases e : z = a
    · subst e; simp at h; subst h
      have hb' : b ≠ z := (hf b hb).2
      simp only [hb', ite_false, ite_true]
      have := lt_maxRank rk (show b ∈ refsOf fs from hb); omega
    · simp [e] at h
      have hb' : b ≠ a := by
        intro e'; subst e'
        have := mem_cellRefs_of (hi.bound z c' h) h hb
        have := count_of_mem this; omega
      simp only [hb', e, ite_false]
      exact hr z c' h b hb

/-- One drain step of the release queue. -/
theorem InvA.of_drain {s s' : St} {a : Nat} {q : List Nat} (hi : InvA s) (hq : s.queue = a :: q)
    (h : drain s a q = some s') : InvA s' := by
  unfold drain at h
  cases ha : s.heap a with
  | none => simp [ha] at h
  | some c =>
    simp only [ha] at h
    have hcq : ∀ z, (holders s).count z = (holders { s with queue := q }).count z + [a].count z := by
      intro z; simp [holders, hq, List.count_append, List.count_cons]; try omega
    by_cases hm : c.immortal
    · rw [if_pos hm] at h; cases h
      exact {
        bound := fun z c' h => hi.bound z c' h
        count := fun z c' h hm' => by
          have e : z ≠ a := by intro e; subst e; rw [ha] at h; cases h; simp [hm] at hm'
          have := hi.count z c' h hm'
          rw [hcq, count_singleton_ne e] at this; simpa using this
        live := fun z hz => hi.live z (by
          have := count_of_mem hz
          exact mem_of_count (by rw [hcq]; omega))
        imm := fun z c' h hm' => hi.imm z c' h hm'
        acyc := hi.acyc }
    · have hm' : c.immortal = false := by simpa using hm
      have hca := hi.count a c ha hm'
      by_cases hle : c.count ≤ 1
      · rw [if_neg hm, if_pos hle] at h; cases h
        have hca1 : (holders s).count a = 1 := by
          have : 0 < (holders s).count a := count_of_mem (by simp [holders, hq])
          omega
        have hcr := cellRefs_upd s.heap a none s.next (hi.bound a c ha)
        have hcnt : ∀ z, (holders { s with heap := upd s.heap a none, queue := refsOf c.fields ++ q }).count z
            + [a].count z = (holders s).count z := by
          intro z
          have := hcr z
          simp [cellRefsAt, ha, upd_apply] at this
          simp [holders, hq, List.count_append, List.count_cons] at this ⊢; omega
        exact {
          bound := fun z c' h => by
            simp only [upd_apply] at h; split at h
            · simp at h
            · exact hi.bound z c' h
          count := fun z c' h hm2 => by
            simp only [upd_apply] at h; split at h
            · simp at h
            · rename_i e
              have := hi.count z c' h hm2
              have h2 := hcnt z; rw [count_singleton_ne e] at h2; omega
          live := fun z hz => by
            have h2 := hcnt z
            have h3 := count_of_mem hz
            have e : z ≠ a := by
              intro e; subst e; rw [count_singleton_self] at h2; omega
            simp only [upd_apply, e, ite_false]
            exact hi.live z (mem_of_count (by rw [count_singleton_ne e] at h2; omega))
          imm := fun z c' h hm2 => by
            simp only [upd_apply] at h; split at h
            · simp at h
            · intro b hb
              obtain ⟨c'', h1, h2⟩ := hi.imm z c' h hm2 b hb
              have e : b ≠ a := by intro e; subst e; rw [ha] at h1; cases h1; simp [hm'] at h2
              exact ⟨c'', by simp [upd_apply, e, h1], h2⟩
          acyc := by
            obtain ⟨rk, hr⟩ := hi.acyc
            exact ⟨rk, fun z c' h => by
              simp only [upd_apply] at h; split at h
              · simp at h
              · exact hr z c' h⟩ }
      · rw [if_neg hm, if_neg hle] at h; cases h
        have hcnt : ∀ z, (holders { s with heap := upd s.heap a (some { c with count := c.count - 1 }), queue := q }).count z
            = (holders { s with queue := q }).count z := by
          intro z
          have := cellRefs_upd s.heap a (some { c with count := c.count - 1 }) s.next (hi.bound a c ha) z
          simp [cellRefsAt, ha, upd_apply] at this
          simp [holders]; omega
        exact {
          bound := fun z c' h => by
            simp only [upd_apply] at h; split at h
            · rename_i e; subst e; exact hi.bound _ c ha
            · exact hi.bound z c' h
          count := fun z c' h hm2 => by
            simp only [upd_apply] at h; split at h
            · rename_i e; subst e; simp at h; subst h
              rw [hcnt]; have := hcq z; rw [count_singleton_self] at this; simp only; omega
            · rename_i e
              rw [hcnt]; have := hcq z; rw [count_singleton_ne e] at this
              have := hi.count z c' h hm2; omega
          live := fun z hz => by
            simp only [upd_apply]; split
            · simp
            · rename_i e
              have := count_of_mem hz; rw [hcnt] at this
              exact hi.live z (mem_of_count (by have := hcq z; omega))
          imm := fun z c' h hm2 => by
            simp only [upd_apply] at h; split at h
            · rename_i e; subst e; simp at h; subst h; simp [hm'] at hm2
            · intro b hb
              obtain ⟨c'', h1, h2⟩ := hi.imm z c' h hm2 b hb
              have e : b ≠ a := by intro e; subst e; rw [ha] at h1; cases h1; simp [hm'] at h2
              exact ⟨c'', by simp [upd_apply, e, h1], h2⟩
          acyc := by
            obtain ⟨rk, hr⟩ := hi.acyc
            exact ⟨rk, fun z c' h b hb => by
              simp only [upd_apply] at h; split at h
              · rename_i e; subst e; simp at h; subst h; exact hr z c ha b hb
              · exact hr z c' h b hb⟩ }

/-! ## How the heap evolves: an immortal cell never changes, a cell keeps its descriptor -/

structure Evo (s s' : St) : Prop where
  imm : ∀ a c, s.heap a = some c → c.immortal = true → s'.heap a = some c
  keep : ∀ a c c', s.heap a = some c → s'.heap a = some c' → c'.desc = c.desc ∧ c'.immortal = c.immortal
  dead : ∀ a, a < s.next → s.heap a = none → s'.heap a = none
  next : s.next ≤ s'.next

theorem Evo.trans {s1 s2 s3 : St} (hb : ∀ a c, s1.heap a = some c → a < s1.next)
    (e1 : Evo s1 s2) (e2 : Evo s2 s3) : Evo s1 s3 where
  imm a c h hm := e2.imm a c (e1.imm a c h hm) hm
  keep a c c' h h' := by
    cases h2 : s2.heap a with
    | none =>
      have := e2.dead a (Nat.lt_of_lt_of_le (hb a c h) e1.next) h2
      rw [this] at h'; cases h'
    | some c2 =>
      obtain ⟨d1, i1⟩ := e1.keep a c c2 h h2
      obtain ⟨d2, i2⟩ := e2.keep a c2 c' h2 h'
      exact ⟨d2.trans d1, i2.trans i1⟩
  dead a ha h := e2.dead a (Nat.lt_of_lt_of_le ha e1.next) (e1.dead a ha h)
  next := Nat.le_trans e1.next e2.next

theorem Evo.of_heap_eq {s s' : St} (hh : s'.heap = s.heap) (hn : s.next ≤ s'.next) : Evo s s' where
  imm a c h _ := by rw [hh]; exact h
  keep a c c' h h' := by rw [hh, h] at h'; cases h'; simp
  dead a _ h := by rw [hh]; exact h
  next := hn

theorem Evo.of_incAll {s s' : St} (L : List Nat) (hh : s'.heap = incAll s.heap L) (hn : s.next ≤ s'.next) :
    Evo s s' where
  imm a c h hm := by rw [hh, incAll_apply, h]; simp [incCell, hm]
  keep a c c' h h' := by
    rw [hh, incAll_apply, h] at h'; simp at h'; subst h'
    exact ⟨incCell_desc _ _, incCell_immortal _ _⟩
  dead a _ h := by rw [hh, incAll_apply, h]; rfl
  next := hn

theorem Evo.of_alloc {s s' : St} (hi : InvA s) (c : Cell) (hh : s'.heap = upd s.heap s.next (some c))
    (hn : s.next ≤ s'.next) : Evo s s' where
  imm a c0 h _ := by
    rw [hh, upd_apply]; have := hi.bound a c0 h; simp [Nat.ne_of_lt this, h]
  keep a c0 c' h h' := by
    have := hi.bound a c0 h
    rw [hh, upd_apply] at h'; simp [Nat.ne_of_lt this, h] at h'; subst h'; simp
  dead a ha h := by rw [hh, upd_apply]; simp [Nat.ne_of_lt ha, h]
  next := hn

theorem Evo.of_inplace {s s' : St} {a : Nat} {c : Cell} (fs : List Word) (ha : s.heap a = some c)
    (hci : c.immortal = false) (hh : s'.heap = upd s.heap a (some { c with fields := fs }))
    (hn : s.next ≤ s'.next) : Evo s s' where
  imm z c0 h hm := by
    rw [hh, upd_apply]
    by_cases e : z = a
    · subst e; rw [ha] at h; cases h; simp [hci] at hm
    · simp [e, h]
  keep z c0 c' h h' := by
    rw [hh, upd_apply] at h'
    by_cases e : z = a
    · subst e; rw [ha] at h; cases h; simp at h'; subst h'; simp
    · simp [e, h] at h'; subst h'; simp
  dead z _ h := by
    rw [hh, upd_apply]
    by_cases e : z = a
    · subst e; rw [ha] at h; cases h
    · simp [e, h]
  next := hn

theorem Evo.of_drain {s s' : St} {a : Nat} {q : List Nat} (h : drain s a q = some s') : Evo s s' := by
  unfold drain at h
  cases ha : s.heap a with
  | none => simp [ha] at h
  | some c =>
    simp only [ha] at h
    by_cases hm : c.immortal
    · rw [if_pos hm] at h; cases h; exact Evo.of_heap_eq rfl (Nat.le_refl _)
    · by_cases hle : c.count ≤ 1
      · rw [if_neg hm, if_pos hle] at h; cases h
        exact {
          imm := fun z c0 h0 hm0 => by
            have e : z ≠ a := by intro e; subst e; rw [ha] at h0; cases h0; exact hm hm0
            simp [upd_apply, e, h0]
          keep := fun z c0 c' h0 h' => by
            simp only [upd_apply] at h'; split at h'
            · cases h'
            · rw [h0] at h'; cases h'; simp
          dead := fun z _ h0 => by
            simp only [upd_apply]; split
            · rfl
            · exact h0
          next := Nat.le_refl _ }
      · rw [if_neg hm, if_neg hle] at h; cases h
        exact {
          imm := fun z c0 h0 hm0 => by
            have e : z ≠ a := by intro e; subst e; rw [ha] at h0; cases h0; exact hm hm0
            simp [upd_apply, e, h0]
          keep := fun z c0 c' h0 h' => by
            simp only [upd_apply] at h'; split at h'
            · rename_i e'; subst e'; rw [ha] at h0; cases h0; cases h'; simp
            · rw [h0] at h'; cases h'; simp
          dead := fun z _ h0 => by
            simp only [upd_apply]; split
            · rename_i e'; subst e'; rw [ha] at h0; cases h0
            · exact h0
          next := Nat.le_refl _ }

end Counted