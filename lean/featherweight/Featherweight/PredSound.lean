/-
Featherweight Brava — predicate calls in conditions are sound (findings #803, #1328, #1338).

A call of a Boolean predicate in a condition is read as the predicate's condition over the
arguments (`expandC1` at the top of a condition, `expandC` at every operand of `not`, `and`,
`or`; Proof.lean). `PredFrag.lean` holds the theory of the reading (finding #1340): the
predicate fragment `flatX` with calls of other predicates on field paths (`callK`, to the depth
`predDepth`), the substitution `substE` of the arguments for the parameters, and `expandC1_run`:
whenever the call yields a value, the substituted condition yields the same value from the same
state. The argument chain: the call binds each parameter to its argument's value unchanged
(`conform_id`, R-02-CONV-2; `idConf`), runs the body `return c` (`call_body`), and `c`, in the
predicate fragment, never signals a `return` and reads only its parameters (`FV`). This file
builds on it the operand-by-operand soundness of the reading (`refineX_sound`, `provenX_sound`,
`assumeAllX_sound`), the alternatives of a condition (`refineAlts_sound`, finding #1328) and the
facts of an unfolded predicate (`predCondF_ok`, #1338). `EntryAlts.lean` splits a function's
entry by the alternatives of its `require` (#1341).
-/
import Featherweight.PredFrag

namespace Core.Proof

open Core


/-! ## The alternatives of a condition (finding #1328) -/

/-- Every alternative `refineAlts` gives has the shape of the state it refines. -/
theorem refineAlts_shape {p : Program} : ∀ (n : Nat) (c : Expr) (b : Bool) (st : AState), sizeOf c < n →
    ∀ s ∈ refineAlts p st c b, AState.shape s = AState.shape st
  | 0, _, _, _, hs => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, b, st, hs => by
      have ih := refineAlts_shape (p := p) n
      unfold refineAlts
      split
      · rename_i a
        exact ih a _ st (by simp at hs ⊢; omega)
      · rename_i a c'
        intro s hm
        simp only [List.mem_flatMap] at hm
        obtain ⟨s0, h0, h1⟩ := hm
        rw [ih c' _ s0 (by simp at hs ⊢; omega) s h1, ih a _ st (by simp at hs ⊢; omega) s0 h0]
      · rename_i a c'
        intro s hm
        simp only [List.mem_append, List.mem_flatMap] at hm
        rcases hm with h0 | ⟨s0, h0, h1⟩
        · exact ih a _ st (by simp at hs ⊢; omega) s h0
        · rw [ih c' _ s0 (by simp at hs ⊢; omega) s h1, ih a _ st (by simp at hs ⊢; omega) s0 h0]
      · rename_i a c'
        intro s hm
        simp only [List.mem_append, List.mem_flatMap] at hm
        rcases hm with h0 | ⟨s0, h0, h1⟩
        · exact ih a _ st (by simp at hs ⊢; omega) s h0
        · rw [ih c' _ s0 (by simp at hs ⊢; omega) s h1, ih a _ st (by simp at hs ⊢; omega) s0 h0]
      · rename_i a c'
        intro s hm
        simp only [List.mem_flatMap] at hm
        obtain ⟨s0, h0, h1⟩ := hm
        rw [ih c' _ s0 (by simp at hs ⊢; omega) s h1, ih a _ st (by simp at hs ⊢; omega) s0 h0]
      · intro s hm
        simp only [Option.mem_toList] at hm
        exact refine_shape _ _ _ _ _ (Nat.lt_succ_self _) hm

/-! ## Nested predicate calls (finding #802)

`expandC` reads `expandC1` at every operand of `not`, `and`, `or`. `refine` reads those
operand by operand, and `Evals.not`/`Evals.and`/`Evals.or` split a combination's evaluation
into its operands', so the reading is sound operand by operand. -/

section nested
variable {cx : Ctx} (ho : OracleFits cx)
include ho

theorem refineX_sound {p : Program} (hp : p = cx.prog) :
    ∀ (n : Nat) (c : Expr) (b : Bool) (st : AState) (env : List (String × Binding)),
    sizeOf c < n → Covers st env → EnvFits env → Evals cx env c (.bool b) →
    ∃ st', refine st (expandC p c) b = some st' ∧ Covers st' env
  | 0, _, _, _, _, hs, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, b, st, env, hs, hc, hf, he => by
      have ih := refineX_sound hp n
      unfold expandC
      split
      · rename_i a
        simp only [refine]
        exact ih a (!b) st env (by simp at hs ⊢; omega) hc hf he.not
      · rename_i a c
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c < n := by simp at hs ⊢; omega
        cases b with
        | true =>
            rcases he.and with ⟨_, h⟩ | ⟨ha, hc'⟩
            · cases h
            obtain ⟨st1, h1, hc1⟩ := ih a true st env hsa hc hf ha
            obtain ⟨st2, h2, hc2⟩ := ih c true st1 env hsc hc1 hf hc'
            exact ⟨st2, by simp only [refine, h1, Option.bind_eq_bind, Option.bind_some, h2], hc2⟩
        | false =>
            simp only [refine]
            rcases he.and with ⟨ha, -⟩ | ⟨ha, hc'⟩
            · obtain ⟨st1, h1, hc1⟩ := ih a false st env hsa hc hf ha
              rw [h1]
              cases hX : (refine st (expandC p a) true).bind (refine · (expandC p c) false) with
              | none => exact ⟨st1, rfl, hc1⟩
              | some st2 =>
                  refine ⟨_, rfl, Covers.join_left hc1 ?_⟩
                  simp only [Option.bind_eq_some_iff] at hX
                  obtain ⟨s0, h0, h2⟩ := hX
                  rw [refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h1, refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h2,
                    refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h0]
            · obtain ⟨st1, h1, hc1⟩ := ih a true st env hsa hc hf ha
              obtain ⟨st2, h2, hc2⟩ := ih c false st1 env hsc hc1 hf hc'
              have hX : (refine st (expandC p a) true).bind (refine · (expandC p c) false) = some st2 := by
                simp [h1, h2]
              rw [hX]
              cases hA : refine st (expandC p a) false with
              | none => exact ⟨st2, rfl, hc2⟩
              | some st0 =>
                  refine ⟨_, rfl, Covers.join_right hc2 ?_⟩
                  rw [refine_shape _ _ _ _ _ (Nat.lt_succ_self _) hA, refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h2,
                    refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h1]
      · rename_i a c
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c < n := by simp at hs ⊢; omega
        cases b with
        | false =>
            rcases he.or with ⟨_, h⟩ | ⟨ha, hc'⟩
            · cases h
            obtain ⟨st1, h1, hc1⟩ := ih a false st env hsa hc hf ha
            obtain ⟨st2, h2, hc2⟩ := ih c false st1 env hsc hc1 hf hc'
            exact ⟨st2, by simp only [refine, h1, Option.bind_eq_bind, Option.bind_some, h2], hc2⟩
        | true =>
            simp only [refine]
            rcases he.or with ⟨ha, -⟩ | ⟨ha, hc'⟩
            · obtain ⟨st1, h1, hc1⟩ := ih a true st env hsa hc hf ha
              rw [h1]
              cases hX : (refine st (expandC p a) false).bind (refine · (expandC p c) true) with
              | none => exact ⟨st1, rfl, hc1⟩
              | some st2 =>
                  refine ⟨_, rfl, Covers.join_left hc1 ?_⟩
                  simp only [Option.bind_eq_some_iff] at hX
                  obtain ⟨s0, h0, h2⟩ := hX
                  rw [refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h1, refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h2,
                    refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h0]
            · obtain ⟨st1, h1, hc1⟩ := ih a false st env hsa hc hf ha
              obtain ⟨st2, h2, hc2⟩ := ih c true st1 env hsc hc1 hf hc'
              have hX : (refine st (expandC p a) false).bind (refine · (expandC p c) true) = some st2 := by
                simp [h1, h2]
              rw [hX]
              cases hA : refine st (expandC p a) true with
              | none => exact ⟨st2, rfl, hc2⟩
              | some st0 =>
                  refine ⟨_, rfl, Covers.join_right hc2 ?_⟩
                  rw [refine_shape _ _ _ _ _ (Nat.lt_succ_self _) hA, refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h2,
                    refine_shape _ _ _ _ _ (Nat.lt_succ_self _) h1]
      · exact refine_sound ho _ _ b st env (Nat.lt_succ_self _) hc hf (expandC1_evals hp he)

theorem refineAlts_sound {p : Program} (hp : p = cx.prog) :
    ∀ (n : Nat) (c : Expr) (b : Bool) (st : AState) (env : List (String × Binding)),
    sizeOf c < n → Covers st env → EnvFits env → Evals cx env c (.bool b) →
    ∃ s ∈ refineAlts p st c b, Covers s env
  | 0, _, _, _, _, hs, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, c, b, st, env, hs, hc, hf, he => by
      have ih := refineAlts_sound hp n
      unfold refineAlts
      split
      · rename_i a
        exact ih a _ st env (by simp at hs ⊢; omega) hc hf he.not
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.and with ⟨_, h⟩ | ⟨ha, hc'⟩
        · cases h
        obtain ⟨s1, m1, hc1⟩ := ih a true st env hsa hc hf ha
        obtain ⟨s2, m2, hc2⟩ := ih c' true s1 env hsc hc1 hf hc'
        exact ⟨s2, by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩, hc2⟩
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.and with ⟨ha, -⟩ | ⟨ha, hc'⟩
        · obtain ⟨s1, m1, hc1⟩ := ih a false st env hsa hc hf ha
          exact ⟨s1, List.mem_append_left _ m1, hc1⟩
        · obtain ⟨s1, m1, hc1⟩ := ih a true st env hsa hc hf ha
          obtain ⟨s2, m2, hc2⟩ := ih c' false s1 env hsc hc1 hf hc'
          exact ⟨s2, List.mem_append_right _ (by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩), hc2⟩
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.or with ⟨ha, -⟩ | ⟨ha, hc'⟩
        · obtain ⟨s1, m1, hc1⟩ := ih a true st env hsa hc hf ha
          exact ⟨s1, List.mem_append_left _ m1, hc1⟩
        · obtain ⟨s1, m1, hc1⟩ := ih a false st env hsa hc hf ha
          obtain ⟨s2, m2, hc2⟩ := ih c' true s1 env hsc hc1 hf hc'
          exact ⟨s2, List.mem_append_right _ (by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩), hc2⟩
      · rename_i a c'
        have hsa : sizeOf a < n := by simp at hs ⊢; omega
        have hsc : sizeOf c' < n := by simp at hs ⊢; omega
        rcases he.or with ⟨_, h⟩ | ⟨ha, hc'⟩
        · cases h
        obtain ⟨s1, m1, hc1⟩ := ih a false st env hsa hc hf ha
        obtain ⟨s2, m2, hc2⟩ := ih c' false s1 env hsc hc1 hf hc'
        exact ⟨s2, by simp only [List.mem_flatMap]; exact ⟨s1, m1, m2⟩, hc2⟩
      · obtain ⟨s', h, hc'⟩ := refine_sound ho _ _ b st env (Nat.lt_succ_self _) hc hf (expandC1_evals hp he)
        exact ⟨s', by rw [h]; simp, hc'⟩

theorem provenX_sound {p : Program} (hp : p = cx.prog) {st : AState} {env : List (String × Binding)}
    {c : Expr} (hc : Covers st env) (hf : EnvFits env) (hpr : proven st (expandC p c) = true) :
    ¬ Evals cx env c (.bool false) := by
  intro he
  obtain ⟨st', h, -⟩ := refineX_sound ho hp (sizeOf c + 1) c false st env (Nat.lt_succ_self _) hc hf he
  unfold proven at hpr
  rw [h] at hpr
  cases hpr

theorem assumeAllX_sound {p : Program} (hp : p = cx.prog) {env : List (String × Binding)} (hf : EnvFits env) :
    ∀ (cs : List Expr) (st : AState), Covers st env → (∀ c ∈ cs, Evals cx env c (.bool true)) →
      ∃ st', assumeAll st (cs.map (expandC p)) = some st' ∧ Covers st' env
  | [], st, hc, _ => ⟨st, rfl, hc⟩
  | c :: cs, st, hc, hcs => by
      obtain ⟨st1, h1, hc1⟩ := refineX_sound ho hp (sizeOf c + 1) c true st env (Nat.lt_succ_self _) hc hf
        (hcs c (List.mem_cons_self ..))
      obtain ⟨st2, h2, hc2⟩ := assumeAllX_sound hp hf cs st1 hc1 fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      refine ⟨st2, ?_, hc2⟩
      unfold assumeAll at h2 ⊢
      simp only [List.map_cons, List.foldlM_cons, h1]
      exact h2

end nested

open RelDom in
theorem predCondF_ok {cx : Ctx} {st : AState} (c : Expr) (b : Bool) :
    ∀ (n : Nat) (s s' : St), Covers st s.env →
      (ExceptT.run (evalExpr cx n c)).run s = (.ok (.bool b), s') →
        ∀ f ∈ predCondF cx.prog c b, RelDom.FactOK cx.prog st s.env f := by
  fun_induction predCondF cx.prog c b with
  | case1 p q ihp ihq =>
      intro n s s' hcov h f hf
      obtain ⟨k, s1, h1, s2, h2⟩ := eval_andor (.inl ⟨rfl, rfl⟩) h
      rcases List.mem_append.mp hf with hf | hf
      · exact ihp k s s1 hcov h1 f hf
      · have e := env_of_eval h1
        have := ihq k s1 s2 (e ▸ hcov) h2 f hf
        rwa [e] at this
  | case2 p q ihp ihq =>
      intro n s s' hcov h f hf
      obtain ⟨k, s1, h1, s2, h2⟩ := eval_andor (.inr ⟨rfl, rfl⟩) h
      rcases List.mem_append.mp hf with hf | hf
      · exact ihp k s s1 hcov h1 f hf
      · have e := env_of_eval h1
        have := ihq k s1 s2 (e ▸ hcov) h2 f hf
        rwa [e] at this
  | case3 p b ih =>
      intro n s s' hcov h f hf
      obtain ⟨k, s1, h1⟩ := eval_not h
      exact ih k s s1 hcov h1 f hf
  | case4 f args b hx => intro _ _ _ _ _ f hf; simp at hf
  | case5 f args b hx =>
      intro n s s' hcov h g hg
      obtain ⟨n', s'', h'⟩ := expandC1_run (cx := cx) rfl h
      exact condF_ok _ b n' s s'' hcov h' g hg
  | case6 => intro _ _ _ _ _ f hf; simp_all [predCondF]


end Core.Proof
