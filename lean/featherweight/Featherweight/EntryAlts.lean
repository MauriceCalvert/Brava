/-
Featherweight Brava — the alternatives of a function's `require` (finding #1341, R-11-REQUIRE-6).

A `require` that is a disjunction is analysed alternative by alternative (`entryAlts`,
Proof.lean): the entry state is split by each `require` in turn (`refineAltsP`: a call of a
predicate read as its condition, `or`/`and`/`not` taken apart, each leaf adding its own relational
facts), and the body is proven from each alternative (`proveAlts`). This file shows the
alternatives are exhaustive: in every frame the entry state covers, the facts hold of, and in
which each `require` evaluates to `true`, some alternative's state covers the frame and its
facts hold (`entryAlts_sound`). Every alternative has the shape of the entry state
(`entryAlts_shape`), and a successful `proveAlts` proves the body from each of them
(`proveAlts_spec`).
-/
import Featherweight.RecAlts

namespace Core.Proof

open Core

variable {cx : Ctx}

theorem refineAltsF_shape {fc : PCx} : ∀ (n : Nat) (c : Expr) (b : Bool) (s : AFState), sizeOf c < n →
    ∀ s' ∈ refineAltsF fc s c b, AState.shape s'.b = AState.shape s.b
  | 0, _, _, _, hs => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, b, s, hs => by
      have ih := refineAltsF_shape (fc := fc) n
      unfold refineAltsF
      split
      · rename_i a
        exact ih a _ s (by simp at hs ⊢; omega)
      · rename_i a c'
        intro s' hm
        simp only [List.mem_flatMap] at hm
        obtain ⟨s0, h0, h1⟩ := hm
        rw [ih c' _ s0 (by simp at hs ⊢; omega) s' h1, ih a _ s (by simp at hs ⊢; omega) s0 h0]
      · rename_i a c'
        intro s' hm
        simp only [List.mem_append, List.mem_flatMap] at hm
        rcases hm with h0 | ⟨s0, h0, h1⟩
        · exact ih a _ s (by simp at hs ⊢; omega) s' h0
        · rw [ih c' _ s0 (by simp at hs ⊢; omega) s' h1, ih a _ s (by simp at hs ⊢; omega) s0 h0]
      · rename_i a c'
        intro s' hm
        simp only [List.mem_append, List.mem_flatMap] at hm
        rcases hm with h0 | ⟨s0, h0, h1⟩
        · exact ih a _ s (by simp at hs ⊢; omega) s' h0
        · rw [ih c' _ s0 (by simp at hs ⊢; omega) s' h1, ih a _ s (by simp at hs ⊢; omega) s0 h0]
      · rename_i a c'
        intro s' hm
        simp only [List.mem_flatMap] at hm
        obtain ⟨s0, h0, h1⟩ := hm
        rw [ih c' _ s0 (by simp at hs ⊢; omega) s' h1, ih a _ s (by simp at hs ⊢; omega) s0 h0]
      · intro s' hm
        simp only [List.mem_map, Option.mem_toList] at hm
        obtain ⟨st', h, rfl⟩ := hm
        exact refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h

theorem refineAltsF_sound (ho : OracleFits cx) {fc : PCx} (hP : fc.prog = cx.prog) :
    ∀ (n : Nat) (c : Expr) (b : Bool) (s : AFState) (env : List (String × Binding)),
    sizeOf c < n → Covers s.b env → RelDom.FHolds cx.prog s.f env → EnvFits env →
    Evals cx env c (.bool b) →
    ∃ s' ∈ refineAltsF fc s c b, Covers s'.b env ∧ RelDom.FHolds cx.prog s'.f env
  | 0, _, _, _, _, hs, _, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, b, s, env, hs, hc, hF, hf, he => by
      have ih := refineAltsF_sound ho hP n
      unfold refineAltsF
      split
      · rename_i a
        exact ih a _ s env (by simp at hs ⊢; omega) hc hF hf he.not
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.and with ⟨_, h⟩ | ⟨ha, hc'⟩
        · cases h
        obtain ⟨s1, m1, hc1, hF1⟩ := ih a true s env hsa hc hF hf ha
        obtain ⟨s2, m2, hc2, hF2⟩ := ih c' true s1 env hsc hc1 hF1 hf hc'
        exact ⟨s2, by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩, hc2, hF2⟩
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.and with ⟨ha, -⟩ | ⟨ha, hc'⟩
        · obtain ⟨s1, m1, hc1, hF1⟩ := ih a false s env hsa hc hF hf ha
          exact ⟨s1, List.mem_append_left _ m1, hc1, hF1⟩
        · obtain ⟨s1, m1, hc1, hF1⟩ := ih a true s env hsa hc hF hf ha
          obtain ⟨s2, m2, hc2, hF2⟩ := ih c' false s1 env hsc hc1 hF1 hf hc'
          exact ⟨s2, List.mem_append_right _ (by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩), hc2, hF2⟩
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.or with ⟨ha, -⟩ | ⟨ha, hc'⟩
        · obtain ⟨s1, m1, hc1, hF1⟩ := ih a true s env hsa hc hF hf ha
          exact ⟨s1, List.mem_append_left _ m1, hc1, hF1⟩
        · obtain ⟨s1, m1, hc1, hF1⟩ := ih a false s env hsa hc hF hf ha
          obtain ⟨s2, m2, hc2, hF2⟩ := ih c' true s1 env hsc hc1 hF1 hf hc'
          exact ⟨s2, List.mem_append_right _ (by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩), hc2, hF2⟩
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.or with ⟨_, h⟩ | ⟨ha, hc'⟩
        · cases h
        obtain ⟨s1, m1, hc1, hF1⟩ := ih a false s env hsa hc hF hf ha
        obtain ⟨s2, m2, hc2, hF2⟩ := ih c' false s1 env hsc hc1 hF1 hf hc'
        exact ⟨s2, by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩, hc2, hF2⟩
      · obtain ⟨s', h, hc'⟩ := refine_sound ho _ _ b s.b env (Nat.lt_succ_self _) hc hf (expandC1_evals hP he)
        refine ⟨{ b := s', f := s.f ++ condFactsC fc s.b c b }, by rw [h]; simp, hc', ?_⟩
        obtain ⟨m, s1, s2, he1, hr⟩ := he
        have h1 : RelDom.FHolds cx.prog (condFactsC fc s.b c b) env :=
          he1 ▸ RelDom.condFactsC_sound (he1 ▸ hc) hr hP
        exact RelDom.fholds_append hF h1

theorem refineAltsP_shape {fc : PCx} : ∀ (n : Nat) (c : Expr) (b : Bool) (s : AFState), sizeOf c < n →
    ∀ s' ∈ refineAltsP fc s c b, AState.shape s'.b = AState.shape s.b
  | 0, _, _, _, hs => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, b, s, hs => by
      have ih := refineAltsP_shape (fc := fc) n
      unfold refineAltsP
      split
      · rename_i a
        exact ih a _ s (by simp at hs ⊢; omega)
      · rename_i a c'
        intro s' hm
        simp only [List.mem_flatMap] at hm
        obtain ⟨s0, h0, h1⟩ := hm
        rw [ih c' _ s0 (by simp at hs ⊢; omega) s' h1, ih a _ s (by simp at hs ⊢; omega) s0 h0]
      · rename_i a c'
        intro s' hm
        simp only [List.mem_append, List.mem_flatMap] at hm
        rcases hm with h0 | ⟨s0, h0, h1⟩
        · exact ih a _ s (by simp at hs ⊢; omega) s' h0
        · rw [ih c' _ s0 (by simp at hs ⊢; omega) s' h1, ih a _ s (by simp at hs ⊢; omega) s0 h0]
      · rename_i a c'
        intro s' hm
        simp only [List.mem_append, List.mem_flatMap] at hm
        rcases hm with h0 | ⟨s0, h0, h1⟩
        · exact ih a _ s (by simp at hs ⊢; omega) s' h0
        · rw [ih c' _ s0 (by simp at hs ⊢; omega) s' h1, ih a _ s (by simp at hs ⊢; omega) s0 h0]
      · rename_i a c'
        intro s' hm
        simp only [List.mem_flatMap] at hm
        obtain ⟨s0, h0, h1⟩ := hm
        rw [ih c' _ s0 (by simp at hs ⊢; omega) s' h1, ih a _ s (by simp at hs ⊢; omega) s0 h0]
      · exact refineAltsF_shape _ _ _ _ (Nat.lt_succ_self _)

theorem refineAltsP_sound (ho : OracleFits cx) {fc : PCx} (hP : fc.prog = cx.prog) :
    ∀ (n : Nat) (c : Expr) (b : Bool) (s : AFState) (env : List (String × Binding)),
    sizeOf c < n → Covers s.b env → RelDom.FHolds cx.prog s.f env → EnvFits env →
    Evals cx env c (.bool b) →
    ∃ s' ∈ refineAltsP fc s c b, Covers s'.b env ∧ RelDom.FHolds cx.prog s'.f env
  | 0, _, _, _, _, hs, _, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, b, s, env, hs, hc, hF, hf, he => by
      have ih := refineAltsP_sound ho hP n
      unfold refineAltsP
      split
      · rename_i a
        exact ih a _ s env (by simp at hs ⊢; omega) hc hF hf he.not
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.and with ⟨_, h⟩ | ⟨ha, hc'⟩
        · cases h
        obtain ⟨s1, m1, hc1, hF1⟩ := ih a true s env hsa hc hF hf ha
        obtain ⟨s2, m2, hc2, hF2⟩ := ih c' true s1 env hsc hc1 hF1 hf hc'
        exact ⟨s2, by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩, hc2, hF2⟩
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.and with ⟨ha, -⟩ | ⟨ha, hc'⟩
        · obtain ⟨s1, m1, hc1, hF1⟩ := ih a false s env hsa hc hF hf ha
          exact ⟨s1, List.mem_append_left _ m1, hc1, hF1⟩
        · obtain ⟨s1, m1, hc1, hF1⟩ := ih a true s env hsa hc hF hf ha
          obtain ⟨s2, m2, hc2, hF2⟩ := ih c' false s1 env hsc hc1 hF1 hf hc'
          exact ⟨s2, List.mem_append_right _ (by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩), hc2, hF2⟩
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.or with ⟨ha, -⟩ | ⟨ha, hc'⟩
        · obtain ⟨s1, m1, hc1, hF1⟩ := ih a true s env hsa hc hF hf ha
          exact ⟨s1, List.mem_append_left _ m1, hc1, hF1⟩
        · obtain ⟨s1, m1, hc1, hF1⟩ := ih a false s env hsa hc hF hf ha
          obtain ⟨s2, m2, hc2, hF2⟩ := ih c' true s1 env hsc hc1 hF1 hf hc'
          exact ⟨s2, List.mem_append_right _ (by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩), hc2, hF2⟩
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.or with ⟨_, h⟩ | ⟨ha, hc'⟩
        · cases h
        obtain ⟨s1, m1, hc1, hF1⟩ := ih a false s env hsa hc hF hf ha
        obtain ⟨s2, m2, hc2, hF2⟩ := ih c' false s1 env hsc hc1 hF1 hf hc'
        exact ⟨s2, by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩, hc2, hF2⟩
      · exact refineAltsF_sound ho hP _ _ b s env (Nat.lt_succ_self _) hc hF hf (expandC1_evals hP he)

theorem entryStep_shape {fc : PCx} {cap : Nat} {sh : List (String × Ty)} {as : List AFState} {r : Expr}
    (h : ∀ a ∈ as, AState.shape a.b = sh) : ∀ a ∈ entryStep fc cap as r, AState.shape a.b = sh := by
  unfold entryStep
  split
  · intro a ha
    simp only [List.mem_flatMap] at ha
    obtain ⟨a0, h0, h1⟩ := ha
    rw [refineAltsP_shape _ _ _ _ (Nat.lt_succ_self _) a h1]
    exact h a0 h0
  · exact h

theorem entryStep_sound (ho : OracleFits cx) {fc : PCx} {cap : Nat} (hP : fc.prog = cx.prog) {as : List AFState} {r : Expr}
    {env : List (String × Binding)} (hf : EnvFits env) (he : Evals cx env r (.bool true))
    (h : ∃ a ∈ as, Covers a.b env ∧ RelDom.FHolds cx.prog a.f env) :
    ∃ a ∈ entryStep fc cap as r, Covers a.b env ∧ RelDom.FHolds cx.prog a.f env := by
  unfold entryStep
  split
  · obtain ⟨a, ha, hc, hF⟩ := h
    obtain ⟨a', m', hc', hF'⟩ := refineAltsP_sound ho hP _ r true a env (Nat.lt_succ_self _) hc hF hf he
    exact ⟨a', by simp only [List.mem_flatMap]; exact ⟨a, ha, m'⟩, hc', hF'⟩
  · exact h

theorem entryFold_shape {fc : PCx} {cap : Nat} {sh : List (String × Ty)} :
    ∀ (cs : List Expr) (as : List AFState), (∀ a ∈ as, AState.shape a.b = sh) →
      ∀ a ∈ cs.foldl (entryStep fc cap) as, AState.shape a.b = sh
  | [], _, h => h
  | _ :: cs, as, h => entryFold_shape cs _ (entryStep_shape h)

theorem entryFold_sound (ho : OracleFits cx) {fc : PCx} {cap : Nat} (hP : fc.prog = cx.prog)
    {env : List (String × Binding)} (hf : EnvFits env) :
    ∀ (cs : List Expr) (as : List AFState), (∀ c ∈ cs, Evals cx env c (.bool true)) →
      (∃ a ∈ as, Covers a.b env ∧ RelDom.FHolds cx.prog a.f env) →
      ∃ a ∈ cs.foldl (entryStep fc cap) as, Covers a.b env ∧ RelDom.FHolds cx.prog a.f env
  | [], _, _, h => h
  | c :: cs, as, hcs, h =>
      entryFold_sound ho hP hf cs _ (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
        (entryStep_sound ho hP hf (hcs c (List.mem_cons_self ..)) h)

theorem entryAlts_shape {fc : PCx} {cap : Nat} {s : AFState} {cs : List Expr} :
    ∀ a ∈ entryAlts fc cap s cs, AState.shape a.b = AState.shape s.b :=
  entryFold_shape cs [s] (by simp)

theorem entryAlts_sound (ho : OracleFits cx) {fc : PCx} {cap : Nat} (hP : fc.prog = cx.prog) {s : AFState} {cs : List Expr}
    {env : List (String × Binding)} (hf : EnvFits env) (hc : Covers s.b env)
    (hF : RelDom.FHolds cx.prog s.f env) (he : ∀ c ∈ cs, Evals cx env c (.bool true)) :
    ∃ a ∈ entryAlts fc cap s cs, Covers a.b env ∧ RelDom.FHolds cx.prog a.f env :=
  entryFold_sound ho hP hf cs [s] he ⟨s, by simp, hc, hF⟩

/-- A successful `proveAlts` proves the body from each alternative. -/
theorem proveAlts_spec {fc : PCx} {fn : Fn} : ∀ (l : List AFState), proveAlts fc fn l = .ok () →
    ∀ a ∈ l, ∃ f, ablock fc
        { b := fn.params.foldl (fun s q => s.set (q.name ++ "'old") (a.b.get q.name)) a.b, f := a.f } fn.body = .ok f ∧
      ∀ s, f.fall = some s → fn.result = none → proveEnsures fc s.f none s.b none = .ok ()
  | [], _, a, ha => by cases ha
  | a0 :: rest, h, a, ha => by
      unfold proveAlts at h
      simp only [except_bind_eq_ok] at h
      obtain ⟨f, hf, h⟩ := h
      rcases List.mem_cons.mp ha with rfl | hmem
      · refine ⟨f, hf, fun s hs hr => ?_⟩
        rw [hs] at h
        simp only [hr, Option.isNone_none, if_true, except_bind_eq_ok] at h
        obtain ⟨u, hu, _⟩ := h
        cases u
        exact hu
      · have hrest : proveAlts fc fn rest = .ok () := by
          cases hfall : f.fall with
          | none => rw [hfall] at h; exact h
          | some s =>
              rw [hfall] at h
              by_cases hr : fn.result.isNone = true
              · simp only [hr, if_true, except_bind_eq_ok] at h
                obtain ⟨_, _, h⟩ := h
                exact h
              · simp only [if_neg hr] at h
                exact h
        exact proveAlts_spec rest hrest a hmem

end Core.Proof
