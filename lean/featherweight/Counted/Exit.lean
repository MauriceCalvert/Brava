import Counted.StepA

/-!
# What every run of every program guarantees

From the counting invariant alone (`invA_reach`):

- `Counted.drain_live`: the release queue only ever counts down a live cell, so a drain step is
  never stuck: no cell is released twice;
- `Counted.immortal_stays`: an immortal cell is never changed or freed;
- `Counted.exit_no_leak`: when the run is done (no frame left, the queue drained) every live
  cell is immortal: nothing leaks.

A program that breaks the ownership discipline gets stuck instead (a leak at a return, a use of a
consumed variable, a read through a dangling borrow): the validator's soundness
(`Counted.validate_sound`) says an accepted program never does.
-/

namespace Counted

/-- Steps from one state to another. -/
inductive Steps (p : Prog) : St → St → Prop where
  | refl (s : St) : Steps p s s
  | step {s s' s''} : step p s = .next s' → Steps p s' s'' → Steps p s s''

theorem Steps.reach {p : Prog} {s s' : St} (h : Steps p s s') (hr : Reach p s) : Reach p s' := by
  induction h with
  | refl => exact hr
  | step h1 _ ih => exact ih (.step hr h1)

/-- **No double free.** In every reachable state, the reference at the head of the release queue
is to a live cell, so the drain step that counts it down is never stuck. -/
theorem drain_live {p : Prog} {s : St} {a : Nat} {q : List Nat} (hr : Reach p s)
    (hq : s.queue = a :: q) : (s.heap a).isSome = true ∧ ∃ s', step p s = .next s' := by
  have hi := invA_reach hr
  have hl : (s.heap a).isSome = true := hi.live a (by simp [holders, hq])
  refine ⟨hl, ?_⟩
  obtain ⟨c, hc⟩ := isSome_iff'.mp hl
  have : ∃ s', drain s a q = some s' := by
    unfold drain; rw [hc]; simp only
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ := this
  exact ⟨s', by unfold step; rw [hq]; simp only [hs']⟩

/-- **An immortal cell is never changed or freed**, on any run of any program. -/
theorem immortal_stays {p : Prog} {s s' : St} (hr : Reach p s) (h : Steps p s s') {a : Nat} {c : Cell}
    (ha : s.heap a = some c) (hm : c.immortal = true) : s'.heap a = some c := by
  induction h with
  | refl => exact ha
  | step h1 _ ih =>
    have := (invA_step (invA_reach hr) h1).2.imm a c ha hm
    exact ih (.step hr h1) this

theorem step_done {p : Prog} {s : St} {o : Option Outcome} (h : step p s = .done o) :
    s.queue = [] ∧ s.stack = [] := by
  unfold step at h
  split at h
  · split at h <;> simp at h
  · rename_i hq
    split at h
    · exact ⟨hq, by assumption⟩
    · split at h
      · split at h <;> simp at h
      · split at h <;> simp at h

theorem lt_maxRank_range (rk : Nat → Nat) {n a : Nat} (h : a < n) : rk a < maxRank rk (List.range n) :=
  lt_maxRank rk (List.mem_range.mpr h)

/-- With no frame and an empty queue, the only holders are cells; by acyclicity a cell that is not
immortal would need a holder of higher rank, without end. -/
theorem InvA.exit_immortal {s : St} (hi : InvA s) (hq : s.queue = []) (hs : s.stack = []) :
    ∀ a c, s.heap a = some c → c.immortal = true := by
  obtain ⟨rk, hr⟩ := hi.acyc
  let B := maxRank rk (List.range s.next)
  have key : ∀ k a c, s.heap a = some c → c.immortal = false → B ≤ rk a + k → False := by
    intro k
    induction k with
    | zero =>
      intro a c ha _ hB
      have := lt_maxRank_range rk (hi.bound a c ha); simp only [B] at hB; omega
    | succ k ih =>
      intro a c ha hm hB
      have hcnt := hi.count a c ha hm
      have hmem : a ∈ cellRefs s.heap s.next := by
        have : a ∈ holders s := mem_of_count (by omega)
        simpa [holders, hq, hs] using this
      obtain ⟨a', c', _, h2, h3⟩ := mem_cellRefs hmem
      cases hm' : c'.immortal
      · have := hr a' c' h2 a h3
        exact ih a' c' h2 hm' (by omega)
      · obtain ⟨c'', h4, h5⟩ := hi.imm a' c' h2 hm' a h3
        rw [ha] at h4; cases h4; simp [hm] at h5
  intro a c ha
  cases hm : c.immortal
  · exact absurd (key B a c ha hm (by omega)) id
  · rfl

/-- **No leak at exit**, on any run of any program: when the run is done (no frame left, the
release queue drained), every live cell is immortal. With propagation by return this covers a
`main` that returned and one that panicked alike (its payload goes to the queue). -/
theorem exit_no_leak {p : Prog} {s : St} {o : Option Outcome} (hr : Reach p s) (h : step p s = .done o) :
    ∀ a c, s.heap a = some c → c.immortal = true :=
  (invA_reach hr).exit_immortal (step_done h).1 (step_done h).2


/-- **Counts equal the number of live references**, in every reachable state of every program: a
live cell that is not immortal has a count equal to the number of references held to it (owning
variables of every frame, entries of the release queue, reference fields of live cells), and at
least one. -/
theorem count_eq_holders {p : Prog} {s : St} (hr : Reach p s) {a : Nat} {c : Cell}
    (ha : s.heap a = some c) (hm : c.immortal = false) :
    c.count = (holders s).count a ∧ 0 < c.count :=
  (invA_reach hr).count a c ha hm

/-- **The in-place update is unobservable (T8d, its counting half).** When `update` finds the cell
of the consumed variable `x` unique (not immortal, count 1), no other holder refers to it: no other
variable of any frame, no queue entry and no cell. (A borrow refers only to a cell a caller's frame
owns, `EnvOK`, so it is excluded too for the variables an accepted program can read.) -/
theorem inplace_unobserved {p : Prog} {s : St} (hr : Reach p s) {fr : Frame} {frs : List Frame}
    (hs : s.stack = fr :: frs) {x a : Nat} (hx : fr.env[x]? = some (.own a)) {c : Cell}
    (ha : s.heap a = some c) (hm : c.immortal = false) (hc : c.count = 1) :
    s.queue.count a = 0 ∧ (stackHolds frs).count a = 0 ∧ (cellRefs s.heap s.next).count a = 0 ∧
      (holdsOf (fr.env.set x .none)).count a = 0 := by
  have h1 := (count_eq_holders hr ha hm).1
  have h2 := holdsOf_takeOwn (env := fr.env) (x := x) (a := a) (e := fr.env.set x .none)
    (by simp [takeOwn, hx]) a
  have h3 : (holders s).count a = s.queue.count a + (holdsOf fr.env).count a +
      (stackHolds frs).count a + (cellRefs s.heap s.next).count a := by
    simp [holders, hs, List.count_append]; omega
  simp at h2
  omega

end Counted
