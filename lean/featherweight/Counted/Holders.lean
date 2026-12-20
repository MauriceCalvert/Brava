import Counted.ListLemmas

/-!
# Holders: who holds each reference

`holders s` lists one entry per counted reference in the state: one per variable that owns a
reference (every frame), one per entry of the release queue, one per reference field of a live
cell. The counting invariant (`InvA`) says a live cell's count is its number of entries.

This file gives the effect of each environment and heap operation on these lists, as equalities
between counts.
-/

namespace Counted

def holdsOf (env : List Bind) : List Nat := env.flatMap Bind.owned
def frameHolds (fr : Frame) : List Nat := holdsOf fr.env
def stackHolds (frs : List Frame) : List Nat := frs.flatMap frameHolds
def cellRefsAt (h : Heap) (a : Nat) : List Nat :=
  match h a with
  | some c => refsOf c.fields
  | none => []
def cellRefs (h : Heap) (n : Nat) : List Nat := (List.range n).flatMap (cellRefsAt h)
def holders (s : St) : List Nat := s.queue ++ stackHolds s.stack ++ cellRefs s.heap s.next

@[simp] theorem stackHolds_nil : stackHolds [] = [] := rfl
@[simp] theorem stackHolds_cons (fr : Frame) (frs : List Frame) :
    stackHolds (fr :: frs) = holdsOf fr.env ++ stackHolds frs := rfl

@[simp] theorem refsOf_nil : refsOf [] = [] := rfl
@[simp] theorem refsOf_cons (w : Word) (ws : List Word) : refsOf (w :: ws) = w.refs ++ refsOf ws := rfl
@[simp] theorem holdsOf_nil : holdsOf [] = [] := rfl
@[simp] theorem holdsOf_cons (b : Bind) (l : List Bind) : holdsOf (b :: l) = b.owned ++ holdsOf l := rfl

@[simp] theorem Word.toBind_owned (w : Word) : w.toBind.owned = w.refs := by
  cases w <;> rfl

theorem count_singleton_self (a : Nat) : [a].count a = 1 := by simp

theorem count_singleton_ne {a z : Nat} (h : z ≠ a) : [a].count z = 0 := by
  simp [List.count_cons]; omega

/-! ## Environments -/

theorem holdsOf_set (env : List Bind) (i : Nat) (b : Bind) (h : i < env.length) (z : Nat) :
    (holdsOf (env.set i b)).count z + (env[i].owned).count z =
      (holdsOf env).count z + b.owned.count z := by
  have := (flatMap_set_perm Bind.owned env i b h).count_eq z
  simpa [holdsOf, List.count_append] using this

theorem Bind.owned_of_not_own {b : Bind} (h : b.isOwn = false) : b.owned = [] := by
  cases b <;> simp_all [Bind.isOwn, Bind.owned]

theorem defv_some {env : List Bind} {t : Nat} {b : Bind} {e : List Bind}
    (h : defv env t b = some e) :
    ∃ ht : t < env.length, env[t].isOwn = false ∧ e = env.set t b := by
  unfold defv at h
  split at h
  next => simp at h
  next x hne hx =>
    obtain ⟨ht, hx2⟩ := List.getElem?_eq_some_iff.mp hx
    refine ⟨ht, ?_, ?_⟩
    · rw [hx2]; cases x <;> simp_all [Bind.isOwn]
    · simp at h; exact h.symm
  next => simp at h

theorem holdsOf_defv {env : List Bind} {t : Nat} {b : Bind} {e : List Bind}
    (h : defv env t b = some e) (z : Nat) :
    (holdsOf e).count z = (holdsOf env).count z + b.owned.count z := by
  obtain ⟨ht, hn, rfl⟩ := defv_some h
  have := holdsOf_set env t b ht z
  rw [Bind.owned_of_not_own hn] at this
  simpa using this

theorem defv_length {env : List Bind} {t : Nat} {b : Bind} {e : List Bind}
    (h : defv env t b = some e) : e.length = env.length := by
  obtain ⟨_, _, rfl⟩ := defv_some h; simp

theorem takeOwn_some {env : List Bind} {x a : Nat} {e : List Bind}
    (h : takeOwn env x = some (a, e)) :
    env[x]? = some (.own a) ∧ e = env.set x .none := by
  unfold takeOwn at h
  split at h
  · rename_i a' hx; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨hx, rfl⟩
  · simp at h

theorem holdsOf_takeOwn {env : List Bind} {x a : Nat} {e : List Bind}
    (h : takeOwn env x = some (a, e)) (z : Nat) :
    (holdsOf env).count z = (holdsOf e).count z + [a].count z := by
  obtain ⟨hx, rfl⟩ := takeOwn_some h
  have hl : x < env.length := by
    rcases Nat.lt_or_ge x env.length with h1 | h1
    · exact h1
    · simp [List.getElem?_eq_none h1] at hx
  have := holdsOf_set env x .none hl z
  rw [List.getElem?_eq_getElem hl] at hx
  simp only [Option.some.injEq] at hx
  rw [hx] at this
  simpa [Bind.owned] using this.symm

theorem takeOwn_length {env : List Bind} {x a : Nat} {e : List Bind}
    (h : takeOwn env x = some (a, e)) : e.length = env.length := by
  obtain ⟨_, rfl⟩ := takeOwn_some h; simp

theorem takeVal_some {env : List Bind} {x : Nat} {w : Word} {e : List Bind}
    (h : takeVal env x = some (w, e)) :
    (∃ n, env[x]? = some (.raw n) ∧ w = .raw n ∧ e = env) ∨
      (∃ a, env[x]? = some (.own a) ∧ w = .ref a ∧ takeOwn env x = some (a, e)) := by
  unfold takeVal at h
  split at h
  · rename_i n hx; simp at h; obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨n, hx, rfl, rfl⟩
  · rename_i a hx; simp at h; obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨a, hx, rfl, by simp [takeOwn, hx]⟩
  · simp at h

theorem holdsOf_takeVal {env : List Bind} {x : Nat} {w : Word} {e : List Bind}
    (h : takeVal env x = some (w, e)) (z : Nat) :
    (holdsOf env).count z = (holdsOf e).count z + w.refs.count z := by
  rcases takeVal_some h with ⟨n, _, rfl, rfl⟩ | ⟨a, _, rfl, ht⟩
  · simp [Word.refs]
  · simpa [Word.refs] using holdsOf_takeOwn ht z

theorem takeVal_length {env : List Bind} {x : Nat} {w : Word} {e : List Bind}
    (h : takeVal env x = some (w, e)) : e.length = env.length := by
  rcases takeVal_some h with ⟨n, _, rfl, rfl⟩ | ⟨a, _, rfl, ht⟩
  · rfl
  · exact takeOwn_length ht

theorem takeVals_cons {env : List Bind} {x : Nat} {xs : List Nat} {ws : List Word} {e : List Bind}
    (h : takeVals env (x :: xs) = some (ws, e)) :
    ∃ w ws' e1, takeVal env x = some (w, e1) ∧ takeVals e1 xs = some (ws', e) ∧ ws = w :: ws' := by
  unfold takeVals at h
  split at h
  · rename_i n hx
    cases h' : takeVals env xs with
    | none => simp [h'] at h
    | some r =>
      simp [h'] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨.raw n, r.1, env, by simp [takeVal, hx], h', rfl⟩
  · rename_i a hx
    cases h' : takeVals (env.set x .none) xs with
    | none => simp [h'] at h
    | some r =>
      simp [h'] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨.ref a, r.1, env.set x .none, by simp [takeVal, hx], h', rfl⟩
  · simp at h

theorem holdsOf_takeVals : ∀ {env : List Bind} {xs : List Nat} {ws : List Word} {e : List Bind},
    takeVals env xs = some (ws, e) → ∀ z,
      (holdsOf env).count z = (holdsOf e).count z + (refsOf ws).count z
  | env, [], ws, e, h, z => by
    simp [takeVals] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | env, x :: xs, ws, e, h, z => by
    obtain ⟨w, ws', e1, h1, h2, rfl⟩ := takeVals_cons h
    have a1 := holdsOf_takeVal h1 z
    have a2 := holdsOf_takeVals h2 z
    simp [List.count_append]; omega

theorem takeVals_length : ∀ {env : List Bind} {xs : List Nat} {ws : List Word} {e : List Bind},
    takeVals env xs = some (ws, e) → e.length = env.length
  | env, [], ws, e, h => by simp [takeVals] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | env, x :: xs, ws, e, h => by
    obtain ⟨w, ws', e1, h1, h2, rfl⟩ := takeVals_cons h
    rw [takeVals_length h2, takeVal_length h1]

theorem holdsOf_defvs : ∀ {env : List Bind} {ts : List Nat} {ws : List Word} {e : List Bind},
    defvs env ts ws = some e → ∀ z, (holdsOf e).count z = (holdsOf env).count z + (refsOf ws).count z
  | env, [], [], e, h, z => by simp [defvs] at h; subst h; simp
  | env, t :: ts, w :: ws, e, h, z => by
    simp only [defvs] at h
    cases h1 : defv env t w.toBind with
    | none => simp [h1] at h
    | some e1 =>
      simp [h1] at h
      have a1 := holdsOf_defv h1 z
      have a2 := holdsOf_defvs h z
      simp [List.count_append] at a1 ⊢; omega
  | _, [], _ :: _, _, h, _ => by simp [defvs] at h
  | _, _ :: _, [], _, h, _ => by simp [defvs] at h

theorem defvs_length : ∀ {env : List Bind} {ts : List Nat} {ws : List Word} {e : List Bind},
    defvs env ts ws = some e → e.length = env.length
  | env, [], [], e, h => by simp [defvs] at h; subst h; rfl
  | env, t :: ts, w :: ws, e, h => by
    simp only [defvs] at h
    cases h1 : defv env t w.toBind with
    | none => simp [h1] at h
    | some e1 => simp [h1] at h; rw [defvs_length h, defv_length h1]
  | _, [], _ :: _, _, h => by simp [defvs] at h
  | _, _ :: _, [], _, h => by simp [defvs] at h

theorem holdsOf_takeLoans : ∀ {env : List Bind} {ps : List Param} {ls : List Nat} {e : List Bind},
    takeLoans env ps = some (ls, e) → ∀ z, (holdsOf env).count z = (holdsOf e).count z + ls.count z
  | env, [], ls, e, h, z => by simp [takeLoans] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | env, q :: qs, ls, e, h, z => by
    simp only [takeLoans] at h
    split at h
    · cases h1 : takeOwn env q.v with
      | none => simp [h1] at h
      | some r =>
        obtain ⟨x, e1⟩ := r
        simp [h1] at h
        cases h2 : takeLoans e1 qs with
        | none => simp [h2] at h
        | some r2 =>
          simp [h2] at h; obtain ⟨w, rfl, rfl⟩ := h
          have a1 := holdsOf_takeOwn h1 z
          have a2 := holdsOf_takeLoans h2 z
          simp [List.count_cons] at a1 ⊢; omega
    · exact holdsOf_takeLoans h z

theorem takeLoans_length : ∀ {env : List Bind} {ps : List Param} {ls : List Nat} {e : List Bind},
    takeLoans env ps = some (ls, e) → e.length = env.length
  | env, [], ls, e, h => by simp [takeLoans] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | env, q :: qs, ls, e, h => by
    simp only [takeLoans] at h
    split at h
    · cases h1 : takeOwn env q.v with
      | none => simp [h1] at h
      | some r =>
        obtain ⟨x, e1⟩ := r
        simp [h1] at h
        cases h2 : takeLoans e1 qs with
        | none => simp [h2] at h
        | some r2 =>
          simp [h2] at h; obtain ⟨w, rfl, rfl⟩ := h
          rw [takeLoans_length h2, takeOwn_length h1]
    · exact takeLoans_length h

theorem holdsOf_restoreLoans : ∀ {env : List Bind} {vs ls : List Nat} {e : List Bind},
    restoreLoans env vs ls = some e → ∀ z, (holdsOf e).count z = (holdsOf env).count z + ls.count z
  | env, [], [], e, h, z => by simp [restoreLoans] at h; subst h; simp
  | env, v :: vs, x :: xs, e, h, z => by
    simp only [restoreLoans] at h
    cases h1 : defv env v (.own x) with
    | none => simp [h1] at h
    | some e1 =>
      simp [h1] at h
      have a1 := holdsOf_defv h1 z
      have a2 := holdsOf_restoreLoans h z
      simp [List.count_cons, Bind.owned] at a1 ⊢; omega
  | _, [], _ :: _, _, h, _ => by simp [restoreLoans] at h
  | _, _ :: _, [], _, h, _ => by simp [restoreLoans] at h

theorem restoreLoans_length : ∀ {env : List Bind} {vs ls : List Nat} {e : List Bind},
    restoreLoans env vs ls = some e → e.length = env.length
  | env, [], [], e, h => by simp [restoreLoans] at h; subst h; rfl
  | env, v :: vs, x :: xs, e, h => by
    simp only [restoreLoans] at h
    cases h1 : defv env v (.own x) with
    | none => simp [h1] at h
    | some e1 => simp [h1] at h; rw [restoreLoans_length h, defv_length h1]
  | _, [], _ :: _, _, h => by simp [restoreLoans] at h
  | _, _ :: _, [], _, h => by simp [restoreLoans] at h

theorem holdsOf_bindParams : ∀ {env : List Bind} {ps : List Param} {as : List Arg} {cenv e c : List Bind},
    bindParams env ps as cenv = some (e, c) → ∀ z,
      (holdsOf env).count z + (holdsOf cenv).count z = (holdsOf e).count z + (holdsOf c).count z
  | env, [], [], cenv, e, c, h, z => by simp [bindParams] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | env, q :: qs, a :: as, cenv, e, c, h, z => by
    cases a with
    | val v =>
      cases hq : q.loan
      · simp only [bindParams, hq] at h
        split at h
        next n hv =>
          cases h1 : defv cenv q.v (.raw n) with
          | none => simp [h1] at h
          | some c1 =>
            simp [h1] at h
            have a1 := holdsOf_defv h1 z
            have a2 := holdsOf_bindParams h z
            simp [Bind.owned] at a1; omega
        next x hv =>
          cases h1 : defv cenv q.v (.bor x) with
          | none => simp [h1] at h
          | some c1 =>
            simp [h1] at h
            have a1 := holdsOf_defv h1 z
            have a2 := holdsOf_bindParams h z
            simp [Bind.owned] at a1; omega
        next x hv =>
          cases h1 : defv cenv q.v (.bor x) with
          | none => simp [h1] at h
          | some c1 =>
            simp [h1] at h
            have a1 := holdsOf_defv h1 z
            have a2 := holdsOf_bindParams h z
            simp [Bind.owned] at a1; omega
        next => simp at h
      · simp [bindParams, hq] at h
    | loan v =>
      cases hq : q.loan
      · simp [bindParams, hq] at h
      · simp only [bindParams, hq] at h
        cases h1 : takeOwn env v with
        | none => simp [h1] at h
        | some r =>
          obtain ⟨x, e1⟩ := r
          simp only [h1] at h
          cases h2 : defv cenv q.v (.own x) with
          | none => simp [h2] at h
          | some c1 =>
            simp [h2] at h
            have a1 := holdsOf_takeOwn h1 z
            have a2 := holdsOf_defv h2 z
            have a3 := holdsOf_bindParams h z
            simp [Bind.owned] at a2; omega
  | _, [], _ :: _, _, _, _, h, _ => by simp [bindParams] at h
  | _, _ :: _, [], _, _, _, h, _ => by simp [bindParams] at h

theorem holdsOf_noOwn {env : List Bind} (h : noOwn env = true) : holdsOf env = [] := by
  induction env with
  | nil => rfl
  | cons b l ih =>
    simp [noOwn] at h
    simp only [holdsOf_cons]
    rw [Bind.owned_of_not_own (by cases b <;> simp_all [Bind.isOwn])]
    exact ih (by simpa [noOwn] using h.2)

theorem holdsOf_replicate (n : Nat) : holdsOf (List.replicate n .none) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, Bind.owned]

/-! ## The heap -/

theorem upd_apply (h : Heap) (a : Nat) (c : Option Cell) (z : Nat) :
    upd h a c z = if z = a then c else h z := rfl

theorem inc_apply (h : Heap) (a z : Nat) :
    inc h a z = (h z).map fun c => if z = a ∧ c.immortal = false then { c with count := c.count + 1 } else c := by
  unfold inc
  cases ha : h a with
  | none =>
    simp only
    cases hz : h z with
    | none => rfl
    | some c =>
      have : z ≠ a := by intro e; subst e; simp [ha] at hz
      simp [this]
  | some c =>
    simp only
    by_cases hi : c.immortal
    · simp only [hi, ite_true]
      cases hz : h z with
      | none => rfl
      | some c' =>
        by_cases e : z = a
        · subst e; rw [ha] at hz; cases hz; simp [hi]
        · simp [e]
    · simp only [hi]
      simp only [Bool.false_eq_true, ite_false, upd_apply]
      by_cases e : z = a
      · subst e; simp [ha, hi]
      · simp [e]

def incCell (k : Nat) (c : Cell) : Cell :=
  if c.immortal = false then { c with count := c.count + k } else c

theorem incAll_apply : ∀ (h : Heap) (l : List Nat) (z : Nat),
    incAll h l z = (h z).map (incCell (l.count z))
  | h, [], z => by
    cases hz : h z <;> simp [incAll, hz, incCell]
  | h, a :: l, z => by
    simp only [incAll]
    rw [incAll_apply (inc h a) l z, inc_apply]
    cases hz : h z with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.some.injEq]
      by_cases e : z = a
      · subst e
        by_cases hi : c.immortal
        · simp [incCell, hi]
        · simp [incCell, hi, List.count_cons]; omega
      · have : (a == z) = false := by simp; omega
        by_cases hi : c.immortal <;> simp [incCell, hi, e, List.count_cons, this]

theorem incCell_desc (k : Nat) (c : Cell) : (incCell k c).desc = c.desc := by
  unfold incCell; split <;> rfl
theorem incCell_fields (k : Nat) (c : Cell) : (incCell k c).fields = c.fields := by
  unfold incCell; split <;> rfl
theorem incCell_immortal (k : Nat) (c : Cell) : (incCell k c).immortal = c.immortal := by
  unfold incCell; split <;> rfl

theorem cellRefsAt_incAll (h : Heap) (l : List Nat) (z : Nat) :
    cellRefsAt (incAll h l) z = cellRefsAt h z := by
  unfold cellRefsAt; rw [incAll_apply]
  cases h z <;> simp [incCell_fields]

theorem flatMap_congr' {α β} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.flatMap_cons]
    rw [h x (by simp), flatMap_congr' (fun y hy => h y (by simp [hy]))]

theorem cellRefs_congr {h h' : Heap} {n : Nat} (e : ∀ z, z < n → cellRefsAt h' z = cellRefsAt h z) :
    cellRefs h' n = cellRefs h n :=
  flatMap_congr' fun z hz => e z (List.mem_range.mp hz)

theorem cellRefs_incAll (h : Heap) (l : List Nat) (n : Nat) : cellRefs (incAll h l) n = cellRefs h n :=
  cellRefs_congr fun z _ => cellRefsAt_incAll h l z

theorem cellRefs_succ (h : Heap) (n : Nat) : cellRefs h (n + 1) = cellRefs h n ++ cellRefsAt h n := by
  simp [cellRefs, List.range_succ, List.flatMap_append]

/-- Changing the cell at one address `a < n`. -/
theorem cellRefs_upd (h : Heap) (a : Nat) (c : Option Cell) : ∀ (n : Nat), a < n → ∀ z,
    (cellRefs (upd h a c) n).count z + (cellRefsAt h a).count z =
      (cellRefs h n).count z + (cellRefsAt (upd h a c) a).count z
  | 0, ha, _ => absurd ha (Nat.not_lt_zero _)
  | n + 1, ha, z => by
    rw [cellRefs_succ, cellRefs_succ]
    by_cases e : a = n
    · subst e
      have : cellRefs (upd h a c) a = cellRefs h a :=
        cellRefs_congr fun y hy => by simp [cellRefsAt, upd_apply, Nat.ne_of_lt hy]
      rw [this]; simp [List.count_append]; omega
    · have ih := cellRefs_upd h a c n (by omega) z
      have : cellRefsAt (upd h a c) n = cellRefsAt h n := by
        simp [cellRefsAt, upd_apply, Ne.symm e]
      rw [this]; simp [List.count_append]; omega

/-- A fresh cell at `n`, with nothing at `n` before. -/
theorem cellRefs_alloc (h : Heap) (n : Nat) (c : Cell) :
    cellRefs (upd h n (some c)) (n + 1) = cellRefs h n ++ refsOf c.fields := by
  rw [cellRefs_succ]
  have : cellRefs (upd h n (some c)) n = cellRefs h n :=
    cellRefs_congr fun y hy => by simp [cellRefsAt, upd_apply, Nat.ne_of_lt hy]
  rw [this]; simp [cellRefsAt, upd_apply]

theorem mem_cellRefs {h : Heap} {n b : Nat} (hb : b ∈ cellRefs h n) :
    ∃ a c, a < n ∧ h a = some c ∧ b ∈ refsOf c.fields := by
  simp only [cellRefs, List.mem_flatMap, List.mem_range] at hb
  obtain ⟨a, ha, hb⟩ := hb
  unfold cellRefsAt at hb
  cases hc : h a with
  | none => simp [hc] at hb
  | some c => simp [hc] at hb; exact ⟨a, c, ha, hc, hb⟩

theorem mem_cellRefs_of {h : Heap} {n a b : Nat} {c : Cell} (ha : a < n) (hc : h a = some c)
    (hb : b ∈ refsOf c.fields) : b ∈ cellRefs h n := by
  simp only [cellRefs, List.mem_flatMap, List.mem_range]
  exact ⟨a, ha, by simp [cellRefsAt, hc, hb]⟩

theorem refsOf_set (ws : List Word) (i : Nat) (w : Word) (h : i < ws.length) (z : Nat) :
    (refsOf (ws.set i w)).count z + ws[i].refs.count z = (refsOf ws).count z + w.refs.count z := by
  have := (flatMap_set_perm Word.refs ws i w h).count_eq z
  simpa [refsOf, List.count_append] using this

end Counted
