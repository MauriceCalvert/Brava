import Counted.InvA

/-!
# Every step keeps the counting invariant (every program)

`Counted.invA_step`: for every program, a step from a state satisfying `InvA` reaches a state
satisfying `InvA`. With `invA_init`, `InvA` holds in every reachable state (`invA_reach`): the
counts equal the number of live references at every step of every run.
-/

namespace Counted

set_option linter.deprecated false

theorem holders_top (s : St) (fr : Frame) (frs : List Frame) (hs : s.stack = fr :: frs) (z : Nat) :
    (holders s).count z = s.queue.count z + (holdsOf fr.env).count z + (stackHolds frs).count z +
      (cellRefs s.heap s.next).count z := by
  simp [holders, hs, List.count_append]; omega

theorem holders_setTop (s : St) (fr : Frame) (frs : List Frame) (z : Nat) :
    (holders (setTop s fr frs)).count z = s.queue.count z + (holdsOf fr.env).count z +
      (stackHolds frs).count z + (cellRefs s.heap s.next).count z := by
  simp [holders, setTop, List.count_append]; omega

theorem inc_of_immortal {h : Heap} {a : Nat} {c : Cell} (ha : h a = some c) (hi : c.immortal = true) :
    inc h a = h := by
  unfold inc; simp [ha, hi]

theorem incAll_single (h : Heap) (a : Nat) : incAll h [a] = inc h a := rfl

theorem cellRefs_inc (h : Heap) (a n : Nat) : cellRefs (inc h a) n = cellRefs h n :=
  cellRefs_incAll h [a] n

theorem jump_env {p : Prog} {fr g : Frame} {b : Nat} (h : jump p fr b = some g) : g.env = fr.env := by
  unfold jump at h
  split at h
  · split at h
    · simp at h; rw [← h]
    · simp at h
  · simp at h

section
variable {p : Prog} {s s' : St} {fr : Frame} {frs : List Frame} {rest : List Instr}

/-- The top frame's variables change, nothing else: the same holders when they hold the same. -/
theorem InvA.of_env (hi : InvA s) (hs : s.stack = fr :: frs) {e : List Bind}
    (he : ∀ z, (holdsOf e).count z = (holdsOf fr.env).count z) (fr' : Frame) (hfr : fr'.env = e) :
    InvA (setTop s fr' frs) ∧ Evo s (setTop s fr' frs) :=
  ⟨hi.of_count rfl rfl fun z => by rw [holders_setTop, holders_top s fr frs hs, hfr, he],
   Evo.of_heap_eq rfl (Nat.le_refl _)⟩

theorem InvA.of_count2 {s s' : St} (hi : InvA s) (hh : s'.heap = s.heap) (hn : s'.next = s.next)
    (hc : ∀ z, (holders s').count z = (holders s).count z) : InvA s' ∧ Evo s s' :=
  ⟨hi.of_count hh hn hc, Evo.of_heap_eq hh (by omega)⟩

theorem InvA.of_incAll2 {s s' : St} (L : List Nat) (hi : InvA s) (hL : ∀ b ∈ L, (s.heap b).isSome = true)
    (hh : s'.heap = incAll s.heap L) (hn : s'.next = s.next)
    (hc : ∀ z, (holders s').count z = (holders s).count z + L.count z) : InvA s' ∧ Evo s s' :=
  ⟨hi.of_incAll L hL hh hn hc, Evo.of_incAll L hh (by omega)⟩

theorem InvA.of_alloc2 {s s' : St} (c : Cell) (hi : InvA s) (hci : c.immortal = false) (hcc : c.count = 1)
    (hf : ∀ b ∈ refsOf c.fields, b ∈ holders s)
    (hh : s'.heap = upd s.heap s.next (some c)) (hn : s'.next = s.next + 1)
    (hc : ∀ z, (holders s').count z = (holders s).count z + [s.next].count z) : InvA s' ∧ Evo s s' :=
  ⟨hi.of_alloc c hci hcc hf hh hn hc, Evo.of_alloc hi c hh (by omega)⟩

theorem InvA.of_inplace2 {s s' : St} {a : Nat} {c : Cell} (fs : List Word) (hi : InvA s)
    (ha : s.heap a = some c) (hci : c.immortal = false) (hnc : (cellRefs s.heap s.next).count a = 0)
    (hf : ∀ b ∈ refsOf fs, b ∈ holders s ∧ b ≠ a)
    (hh : s'.heap = upd s.heap a (some { c with fields := fs })) (hn : s'.next = s.next)
    (hc : ∀ z, (holders s').count z = (holders s).count z) : InvA s' ∧ Evo s s' :=
  ⟨hi.of_inplace fs ha hci hnc hf hh hn hc, Evo.of_inplace fs ha hci hh (by omega)⟩

theorem invA_execInstr (hi : InvA s) (hs : s.stack = fr :: frs) {i : Instr}
    (h : execInstr p s fr frs i rest = some s') : InvA s' ∧ Evo s s' := by
  cases i with
  | raw t n =>
    simp only [execInstr] at h
    cases h1 : defv fr.env t (.raw n) with
    | none => simp [h1] at h
    | some e =>
      simp [h1] at h; subst h
      exact hi.of_env hs (fun z => by rw [holdsOf_defv h1]; simp [Bind.owned]) _ rfl
  | prim t op x y =>
    simp only [execInstr] at h
    split at h
    next m n _ _ =>
      cases h1 : defv fr.env t (.raw (op.eval m n)) with
      | none => simp [h1] at h
      | some e =>
        simp [h1] at h; subst h
        exact hi.of_env hs (fun z => by rw [holdsOf_defv h1]; simp [Bind.owned]) _ rfl
    next => simp at h
  | const t k =>
    simp only [execInstr] at h
    split at h
    next c hk =>
      split at h
      next him =>
        cases h1 : defv fr.env t (.own k) with
        | none => simp [h1] at h
        | some e =>
          simp [h1] at h; subst h
          refine hi.of_incAll2 [k] (by simp [hk]) ?_ rfl ?_
          · simp [setTop, incAll_single, inc_of_immortal hk him]
          · intro z; rw [holders_setTop, holders_top s fr frs hs, holdsOf_defv h1]
            simp [Bind.owned]; omega
      next => simp at h
    next => simp at h
  | copy t x =>
    simp only [execInstr] at h
    split at h
    next n _ =>
      cases h1 : defv fr.env t (.raw n) with
      | none => simp [h1] at h
      | some e =>
        simp [h1] at h; subst h
        exact hi.of_env hs (fun z => by rw [holdsOf_defv h1]; simp [Bind.owned]) _ rfl
    all_goals first
      | (simp at h; done)
      | skip
    all_goals
      rename_i a _
      split at h
      next c ha =>
        cases h1 : defv fr.env t (.own a) with
        | none => simp [h1] at h
        | some e =>
          simp [h1] at h; subst h
          refine hi.of_incAll2 [a] (by simp [ha]) rfl rfl ?_
          intro z
          have := holders_top s fr frs hs z
          have := holdsOf_defv h1 z
          simp only [holders, setTop, stackHolds_cons, List.count_append, cellRefs_inc] at *
          simp [Bind.owned] at *; omega
      next => simp at h
  | move t x =>
    simp only [execInstr] at h
    split at h
    next a e1 h0 =>
      cases h1 : defv e1 t (.own a) with
      | none => simp [h1] at h
      | some e =>
        simp [h1] at h; subst h
        exact hi.of_env hs (fun z => by
          rw [holdsOf_defv h1, holdsOf_takeOwn h0 z]; simp [Bind.owned]) _ rfl
    next => simp at h
  | drop x =>
    simp only [execInstr] at h
    split at h
    next a e1 h0 =>
      simp at h; subst h
      refine hi.of_count2 rfl rfl fun z => ?_
      simp only [holders, setTop, stackHolds_cons, List.count_append, List.count_cons]
      have := holdsOf_takeOwn h0 z
      have := holders_top s fr frs hs z
      simp [holders, hs, List.count_append] at this ⊢
      rw [holdsOf_takeOwn h0 z]; simp [List.count_cons]; omega
    next => simp at h
  | new t d xs =>
    simp only [execInstr] at h
    split at h
    next ws e1 h0 =>
      cases h1 : defv e1 t (.own s.next) with
      | none => simp [h1] at h
      | some e =>
        simp [h1] at h; subst h
        refine hi.of_alloc2 ⟨d, 1, false, ws⟩ rfl rfl ?_ rfl rfl ?_
        · intro b hb
          have := holdsOf_takeVals h0 b
          have : b ∈ holdsOf fr.env := mem_of_count (by have := count_of_mem hb; simp only at this; omega)
          simp [holders, hs, this]
        · intro z
          have := holdsOf_takeVals h0 z
          have := holdsOf_defv h1 z
          have := holders_top s fr frs hs z
          simp only [holders, setTop, stackHolds_cons, List.count_append, hs] at *
          rw [cellRefs_alloc]
          simp [List.count_append, Bind.owned] at *; omega
    next => simp at h
  | get t x i =>
    simp only [execInstr] at h
    split at h
    next a _ =>
      split at h
      next c hc =>
        split at h
        next n _ =>
          cases h1 : defv fr.env t (.raw n) with
          | none => simp [h1] at h
          | some e =>
            simp [h1] at h; subst h
            exact hi.of_env hs (fun z => by rw [holdsOf_defv h1]; simp [Bind.owned]) _ rfl
        next b _ =>
          split at h
          next cb hb =>
            cases h1 : defv fr.env t (.own b) with
            | none => simp [h1] at h
            | some e =>
              simp [h1] at h; subst h
              refine hi.of_incAll2 [b] (by simp [hb]) rfl rfl ?_
              intro z
              have := holders_top s fr frs hs z
              have := holdsOf_defv h1 z
              simp only [holders, setTop, stackHolds_cons, List.count_append, cellRefs_inc] at *
              simp [Bind.owned] at *; omega
          next => simp at h
        next => simp at h
      next => simp at h
    next => simp at h
  | update t x i y =>
    simp only [execInstr] at h
    split at h
    next a e1 h0 =>
      split at h
      next c hc =>
        split at h
        next w e2 old hv hold =>
          have hl : i < c.fields.length := (List.getElem?_eq_some_iff.mp hold).1
          have hold' : c.fields[i] = old := (List.getElem?_eq_some_iff.mp hold).2
          have hx := holdsOf_takeOwn h0
          have hy := holdsOf_takeVal hv
          have htop := holders_top s fr frs hs
          have hsw := refsOf_set c.fields i w hl
          rw [hold'] at hsw
          split at h
          next hu =>
            -- in place
            obtain ⟨hci, hc1⟩ := hu
            cases h1 : defv e2 t (.own a) with
            | none => simp [h1] at h
            | some e =>
              simp [h1] at h; subst h
              have hca := (hi.count a c hc hci).1
              have hd := holdsOf_defv h1
              have hnc : (cellRefs s.heap s.next).count a = 0 := by
                have e1 := hx a; have e2 := htop a
                rw [count_singleton_self] at e1; omega
              refine hi.of_inplace2 (c.fields.set i w) hc hci hnc ?_ rfl rfl ?_
              · intro b hb
                have hb1 := count_of_mem hb
                have hs1 := hsw b
                rcases Nat.eq_zero_or_pos ((refsOf c.fields).count b) with h2 | h2
                · -- b comes from y
                  have hwb : 0 < w.refs.count b := by omega
                  have f1 := hx b; have f2 := hy b; have f3 := htop b
                  refine ⟨mem_of_count (by omega), ?_⟩
                  intro e'; rw [e'] at hwb
                  have g1 := hx a; have g2 := hy a; have g3 := htop a
                  rw [count_singleton_self] at g1; omega
                · have hmem : b ∈ cellRefs s.heap s.next :=
                    mem_cellRefs_of (hi.bound a c hc) hc (mem_of_count h2)
                  refine ⟨by simp [holders, hmem], ?_⟩
                  intro e'; rw [e'] at hmem; have := count_of_mem hmem; omega
              · intro z
                have hcr := cellRefs_upd s.heap a (some { c with fields := c.fields.set i w }) s.next
                  (hi.bound a c hc) z
                have ec1 : cellRefsAt s.heap a = refsOf c.fields := by simp [cellRefsAt, hc]
                have ec2 : cellRefsAt (upd s.heap a (some { c with fields := c.fields.set i w })) a =
                    refsOf (c.fields.set i w) := by simp [cellRefsAt, upd_apply]
                rw [ec1, ec2] at hcr
                have f1 := hx z; have f2 := hy z; have f3 := htop z; have f4 := hd z; have f5 := hsw z
                have : (holders { setTop s { fr with env := e, rest := rest } frs with
                    heap := upd s.heap a (some { c with fields := c.fields.set i w }),
                    queue := old.refs ++ s.queue }).count z =
                    old.refs.count z + s.queue.count z + (holdsOf e).count z + (stackHolds frs).count z +
                      (cellRefs (upd s.heap a (some { c with fields := c.fields.set i w })) s.next).count z := by
                  simp only [holders, setTop, stackHolds_cons, List.count_append]; omega
                rw [this]
                simp only [Bind.owned] at f4
                omega
          next hu =>
            -- shared: copy, then drop the original
            cases h1 : defv e2 t (.own s.next) with
            | none => simp [h1] at h
            | some e =>
              simp [h1] at h; subst h
              have hd := holdsOf_defv h1
              have hs0 := refsOf_set c.fields i (.raw 0) hl
              rw [hold'] at hs0
              have hr0 : (Word.raw 0).refs = [] := rfl
              rw [hr0] at hs0
              generalize hLdef : refsOf (c.fields.set i (.raw 0)) = L at hs0 ⊢
              have hLin : ∀ b ∈ L, b ∈ refsOf c.fields := fun b hb =>
                mem_of_count (by have e1 := hs0 b; have e2 := count_of_mem hb; simp at e1; omega)
              have hh1 : ∀ z, (holders { s with heap := incAll s.heap L, queue := L ++ s.queue }).count z =
                  L.count z + (holders s).count z := by
                intro z; simp only [holders, List.count_append, cellRefs_incAll]; omega
              have hi1 : InvA { s with heap := incAll s.heap L, queue := L ++ s.queue } := by
                refine hi.of_incAll L (fun b hb => hi.child_live hc (hLin b hb)) rfl rfl ?_
                intro z; rw [hh1]; omega
              refine (fun r => ⟨r.1, Evo.trans hi.bound
                  (Evo.of_incAll (s' := { s with heap := incAll s.heap L, queue := L ++ s.queue }) L rfl
                    (Nat.le_refl _)) r.2⟩)
                (hi1.of_alloc2 ⟨c.desc, 1, false, c.fields.set i w⟩ rfl rfl ?_ rfl rfl ?_)
              · intro b hb
                have e1 := hsw b; have e2 := hs0 b; have e3 := count_of_mem hb
                simp only at e3
                have e4 := hh1 b
                simp at e2
                rcases Nat.eq_zero_or_pos (L.count b) with h2 | h2
                · have : 0 < w.refs.count b := by omega
                  have f1 := hx b; have f2 := hy b; have f3 := htop b
                  exact mem_of_count (by omega)
                · exact mem_of_count (by omega)
              · intro z
                have e1 := hsw z; have e2 := hs0 z; simp at e2
                have f1 := hx z; have f2 := hy z; have f3 := htop z; have f4 := hd z
                have f5 := hh1 z
                have : (holders { setTop s { fr with env := e, rest := rest } frs with
                    heap := upd (incAll s.heap L) s.next (some ⟨c.desc, 1, false, c.fields.set i w⟩),
                    next := s.next + 1, queue := a :: s.queue }).count z =
                    [a].count z + s.queue.count z + (holdsOf e).count z + (stackHolds frs).count z +
                      (cellRefs s.heap s.next).count z + (refsOf (c.fields.set i w)).count z := by
                  simp only [holders, setTop, stackHolds_cons, List.count_append]
                  rw [cellRefs_alloc, cellRefs_incAll]
                  simp only [List.count_append, List.count_cons, List.count_nil]
                  omega
                rw [this]
                simp only [Bind.owned] at f4
                dsimp only
                omega
        next => simp at h
      next => simp at h
    next => simp at h
  | call ts f args pv pb =>
    simp only [execInstr] at h
    split at h
    next G _ =>
      split at h
      next blk _ =>
        split at h
        next e1 cenv hb =>
          simp at h; subst h
          refine hi.of_count2 rfl rfl fun z => ?_
          have := holdsOf_bindParams hb z
          rw [holdsOf_replicate] at this
          rw [holders_top s fr frs hs]
          simp [holders, List.count_append] at this ⊢; omega
        next => simp at h
      next => simp at h
    next => simp at h

theorem invA_execTerm (hi : InvA s) (hs : s.stack = fr :: frs) {t : Term}
    (h : execTerm p s fr frs t = some s') : InvA s' ∧ Evo s s' := by
  cases t with
  | goto b =>
    simp only [execTerm] at h
    cases hj : jump p fr b with
    | none => simp [hj] at h
    | some g =>
      simp [hj] at h; subst h
      exact hi.of_env hs (fun z => rfl) g (jump_env hj)
  | cbr x b1 b2 =>
    simp only [execTerm] at h
    split at h
    next n _ =>
      cases hj : jump p fr (if n ≠ 0 then b1 else b2) with
      | none => simp only [hj, Option.map_none, reduceCtorEq] at h
      | some g =>
        simp only [hj, Option.map_some, Option.some.injEq] at h; subst h
        exact hi.of_env hs (fun z => rfl) g (jump_env hj)
    next => simp at h
  | ret xs =>
    simp only [execTerm] at h
    split at h
    next F ws e1 _ hv =>
      split at h
      next ls e2 hl =>
        split at h
        next hno =>
          have h1 := holdsOf_takeVals hv
          have h2 := holdsOf_takeLoans hl
          have h3 := holdsOf_noOwn hno
          have htop := holders_top s fr frs hs
          split at h
          next =>
            simp at h; subst h
            refine hi.of_count2 rfl rfl fun z => ?_
            have := h1 z; have := h2 z; have := htop z
            simp only [holders, stackHolds_nil, List.count_append, h3, hs] at *
            simp at *; omega
          next g gs =>
            split at h
            next ts f args pv pb rest' hr =>
              split at h
              next e3 hd =>
                cases hre : restoreLoans e3 (loanVars args) ls with
                | none => simp [hre] at h
                | some e4 =>
                  simp [hre] at h; subst h
                  refine hi.of_count2 rfl rfl fun z => ?_
                  have := h1 z; have := h2 z; have := htop z
                  have := holdsOf_defvs hd z; have := holdsOf_restoreLoans hre z
                  simp only [holders, stackHolds_cons, List.count_append, h3] at *
                  simp at *; omega
              next => simp at h
            next => simp at h
        next => simp at h
      next => simp at h
    next => simp at h
  | panic x =>
    simp only [execTerm] at h
    split at h
    next F w e1 _ hv =>
      split at h
      next ls e2 hl =>
        split at h
        next hno =>
          have h1 := holdsOf_takeVal hv
          have h2 := holdsOf_takeLoans hl
          have h3 := holdsOf_noOwn hno
          have htop := holders_top s fr frs hs
          split at h
          next =>
            simp at h; subst h
            refine hi.of_count2 rfl rfl fun z => ?_
            have := h1 z; have := h2 z; have := htop z
            simp only [holders, stackHolds_nil, List.count_append, h3, hs] at *
            simp at *; omega
          next g gs =>
            split at h
            next ts f args pv pb rest' hr =>
              split at h
              next e3 hd =>
                split at h
                next e4 hre =>
                  cases hj : jump p { g with env := e4 } pb with
                  | none => simp [hj] at h
                  | some g' =>
                    simp [hj] at h; subst h
                    have hge := jump_env hj
                    refine hi.of_count2 rfl rfl fun z => ?_
                    have := h1 z; have := h2 z; have := htop z
                    have := holdsOf_defv hd z; have := holdsOf_restoreLoans hre z
                    simp only [holders, stackHolds_cons, List.count_append, h3, hge] at *
                    simp at *; omega
                next => simp at h
              next => simp at h
            next => simp at h
        next => simp at h
      next => simp at h
    next => simp at h

end

/-- **Every step keeps the counting invariant**, for every program, and changes the heap only as
the Store does: an immortal cell never changes, a live cell keeps its descriptor. -/
theorem invA_step {p : Prog} {s s' : St} (hi : InvA s) (h : step p s = .next s') : InvA s' ∧ Evo s s' := by
  unfold step at h
  split at h
  next a q hq =>
    split at h
    next s'' hd => cases h; exact ⟨hi.of_drain hq hd, Evo.of_drain hd⟩
    next => simp at h
  next hq =>
    split at h
    next => simp at h
    next fr frs hs =>
      split at h
      next i rest hr =>
        split at h
        next s'' he => cases h; exact invA_execInstr hi hs he
        next => simp at h
      next hr =>
        split at h
        next s'' he => cases h; exact invA_execTerm hi hs he
        next => simp at h

theorem litsAcyclic_spec : ∀ {k : Nat} {lits : List Lit}, litsAcyclic k lits = true →
    ∀ j (l : Lit), lits[j]? = some l → ∀ b ∈ refsOf l.fields, b < k + j
  | k, [], _, j, l, hl, _, _ => by simp at hl
  | k, l0 :: ls, h, j, l, hl, b, hb => by
    simp only [litsAcyclic, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simp at hl; subst hl; have := h.1 b hb; omega
    | succ j =>
      simp at hl
      have := litsAcyclic_spec h.2 j l hl b hb; omega

theorem invA_init {p : Prog} {s : St} (h : init p = some s) : InvA s := by
  unfold init at h
  split at h
  next F _ =>
    split at h
    next blk _ =>
      split at h
      next hc =>
        simp at h; subst h
        simp only [Bool.and_eq_true] at hc
        have hac := litsAcyclic_spec hc.2
        have hst : stackHolds [⟨p.main, List.replicate F.nvars .none, blk.instrs, blk.term⟩] = [] := by
          simp [stackHolds, frameHolds, holdsOf_replicate]
        have hh : ∀ a c, initHeap p.lits a = some c → ∃ l, p.lits[a]? = some l ∧ c = ⟨l.desc, 0, true, l.fields⟩ := by
          intro a c ha; unfold initHeap at ha
          cases hl : p.lits[a]? with
          | none => simp [hl] at ha
          | some l => simp [hl] at ha; exact ⟨l, rfl, ha.symm⟩
        exact {
          bound := fun a c ha => by
            obtain ⟨l, hl, _⟩ := hh a c ha
            exact (List.getElem?_eq_some_iff.mp hl).1
          count := fun a c ha hm => by obtain ⟨l, _, rfl⟩ := hh a c ha; simp at hm
          live := fun a ha => by
            simp only [holders, hst, List.nil_append, List.append_nil] at ha
            obtain ⟨a', c', h1, h2, h3⟩ := mem_cellRefs ha
            obtain ⟨l, hl, rfl⟩ := hh a' c' h2
            have := hac a' l hl a h3
            have : a < p.lits.length := by have := (List.getElem?_eq_some_iff.mp hl).1; omega
            simp [initHeap, List.getElem?_eq_getElem this]
          imm := fun a c ha hm b hb => by
            obtain ⟨l, hl, rfl⟩ := hh a c ha
            have := hac a l hl b hb
            have hlt : b < p.lits.length := by have := (List.getElem?_eq_some_iff.mp hl).1; omega
            exact ⟨⟨p.lits[b].desc, 0, true, p.lits[b].fields⟩,
              by simp [initHeap, List.getElem?_eq_getElem hlt], rfl⟩
          acyc := ⟨id, fun a c ha b hb => by
            obtain ⟨l, hl, rfl⟩ := hh a c ha
            have := hac a l hl b hb; simp at this ⊢; omega⟩ }
      next => simp at h
    next => simp at h
  next => simp at h

/-- **The counting invariant holds in every reachable state of every program**: a live cell that is
not immortal has a count equal to the number of references held to it (by variables, the release
queue and live cells) and at least one; every held reference is to a live cell; the cells are
acyclic. -/
theorem invA_reach {p : Prog} {s : St} (h : Reach p s) : InvA s := by
  induction h with
  | init h => exact invA_init h
  | step _ hs ih => exact (invA_step ih hs).1

end Counted
