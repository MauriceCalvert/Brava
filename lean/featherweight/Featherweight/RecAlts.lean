/-
Featherweight Brava — the states a record return is split into (finding #1329).

`return T(f = x, …)` whose `Boolean` or enumeration field `f` copies a variable (or a field of a
variable) is analysed once per value the copy can take (`recAlts`, Proof.lean): the state is
narrowed by `x == value` for each value (`atomAlts`), so the returned field is known exactly on
each alternative. This file shows the split is exhaustive: whenever the returned record conforms
to its type, each copied atom evaluates to a value of its field's type (`copyAtoms_good`), that
value is one the atom's alternatives take (`atomAlts_sound`), and the folded alternatives
(`recAlts_sound`) hold one state that covers the frame. `retRecAlts_inv` unpacks what a
successful `retRecAlts` proves on each alternative.
-/
import Featherweight.PredSound
import Featherweight.CallFacts

namespace Core.Proof

open Core

variable {cx : Ctx}

theorem Evals.lit_val {env : List (String × Binding)} {nm : String} {k : Nat} :
    Evals cx env (.val (.lit nm k)) (.lit nm k) := by
  refine ⟨1, { (default : St) with env := env }, { (default : St) with env := env }, rfl, ?_⟩
  have e : evalExpr cx 1 (.val (.lit nm k)) = (if (Val.lit nm k).fitsB = true then (pure (Val.lit nm k) : M Val)
      else raise .allocationFailure) := by rw [evalExpr]
  rw [e]
  have : (Val.lit nm k).fitsB = true := by simp [Val.fitsB]
  simp [this, pure, ExceptT.run, ExceptT.pure, StateT.run, StateT.pure]
  rfl

theorem atomAlts_shape {t : Ty} {a : Expr} {st : AState} :
    ∀ s ∈ atomAlts t a st, AState.shape s = AState.shape st := by
  intro s hs
  unfold atomAlts at hs
  split at hs
  · simp only [List.mem_append, Option.mem_toList] at hs
    rcases hs with h | h
    · exact refine_shape (sizeOf a + 1) a true st s (Nat.lt_succ_self _) h
    · exact refine_shape (sizeOf a + 1) a false st s (Nat.lt_succ_self _) h
  · simp only [List.mem_flatMap, Option.mem_toList] at hs
    obtain ⟨k, _, h⟩ := hs
    exact refineBoolEq_shape h
  · simp only [List.mem_flatMap, Option.mem_toList] at hs
    obtain ⟨k, _, h⟩ := hs
    exact refineBoolEq_shape h
  · simp at hs; subst hs; rfl

theorem atomAlts_sound (ho : OracleFits cx) {t : Ty} {a : Expr} {w : Val} {st : AState}
    {env : List (String × Binding)} (hc : Covers st env) (hf : EnvFits env) (ha : Evals cx env a w)
    (ht : HasTy t w) : ∃ s ∈ atomAlts t a st, Covers s env := by
  unfold atomAlts
  split
  · cases ht with
    | boolean b =>
      obtain ⟨st', h, hc'⟩ := refine_sound ho (sizeOf a + 1) a b st env (Nat.lt_succ_self _) hc hf ha
      refine ⟨st', ?_, hc'⟩
      cases b
      · exact List.mem_append_right _ (Option.mem_toList.mpr h)
      · exact List.mem_append_left _ (Option.mem_toList.mpr h)
  · rename_i nm lits
    cases ht with
    | enum ho' =>
      rename_i o
      obtain ⟨st', h, hc'⟩ := refineBoolEq_sound ho hc hf (l := a) (r := .val (.lit nm o))
        (vl := .lit nm o) (vr := .lit nm o) (same := true) ha Evals.lit_val (by simp)
      refine ⟨st', ?_, hc'⟩
      simp only [List.mem_flatMap, Option.mem_toList, List.mem_range]
      exact ⟨o, ho', h⟩
  · -- a subset of an enumeration (finding #2780): no value has the type
    cases ht
  · exact ⟨st, by simp, hc⟩

theorem recFold_shape {sh : List (String × Ty)} :
    ∀ (atoms : List (Ty × Expr)) (sts : List AState), (∀ s ∈ sts, AState.shape s = sh) →
      ∀ s ∈ atoms.foldl recStep sts, AState.shape s = sh
  | [], sts, h => by simpa using h
  | ca :: rest, sts, h => by
      simp only [List.foldl_cons]
      refine recFold_shape rest _ ?_
      unfold recStep
      split
      · intro s hs
        simp only [List.mem_flatMap] at hs
        obtain ⟨s0, h0, h1⟩ := hs
        rw [atomAlts_shape s h1]; exact h s0 h0
      · exact h

theorem recFold_sound (ho : OracleFits cx) {env : List (String × Binding)} (hf : EnvFits env) :
    ∀ (atoms : List (Ty × Expr)) (sts : List AState),
      (∃ s ∈ sts, Covers s env) → (∀ ca ∈ atoms, ∃ w, Evals cx env ca.2 w ∧ HasTy ca.1 w) →
      ∃ s ∈ atoms.foldl recStep sts, Covers s env
  | [], sts, h, _ => by simpa using h
  | ca :: rest, sts, ⟨s0, hm, hc⟩, hg => by
      simp only [List.foldl_cons]
      refine recFold_sound ho hf rest _ ?_ (fun c hc' => hg c (List.mem_cons_of_mem _ hc'))
      unfold recStep
      split
      · obtain ⟨w, hw, hty⟩ := hg ca (List.mem_cons_self ..)
        obtain ⟨s1, h1, hc1⟩ := atomAlts_sound ho hc hf hw hty
        exact ⟨s1, by simp only [List.mem_flatMap]; exact ⟨s0, hm, h1⟩, hc1⟩
      · exact ⟨s0, hm, hc⟩

theorem recAlts_shape {t : Ty} {e : Expr} {st : AState} :
    ∀ s ∈ recAlts st t e, AState.shape s = AState.shape st := by
  unfold recAlts
  exact recFold_shape _ _ (by simp)

theorem recAlts_sound (ho : OracleFits cx) {t : Ty} {e : Expr} {st : AState} {env : List (String × Binding)}
    (hc : Covers st env) (hf : EnvFits env)
    (hg : ∀ ca ∈ copyAtoms t e, ∃ w, Evals cx env ca.2 w ∧ HasTy ca.1 w) :
    ∃ s ∈ recAlts st t e, Covers s env := by
  unfold recAlts
  exact recFold_sound ho hf _ _ ⟨st, by simp, hc⟩ hg

theorem conform_boolean_ok {v v' : Val} {s0 s1 : St}
    (h : (ExceptT.run (conform .boolean v)).run s0 = (.ok v', s1)) : HasTy .boolean v := by
  cases v with
  | bool b => exact .boolean b
  | _ =>
    simp only [conform, stuck, throw, throwThe, MonadExceptOf.throw] at h
    all_goals (exfalso; have h2 := congrArg Prod.fst h; exact absurd h2 (by intro hh; cases hh))

/-- No value is bound to the proof-mode type of an enumeration subset (`Ty.enumSub`). -/
theorem conform_enumSub_absurd {nm : String} {lits : List String} {w : Nat × Nat} {v v' : Val} {s0 s1 : St}
    (h : (ExceptT.run (conform (.enumSub nm lits w) v)).run s0 = (.ok v', s1)) : False := by
  cases v <;> simp only [conform, stuck, throw, throwThe, MonadExceptOf.throw] at h <;>
    (have h2 := congrArg Prod.fst h; exact absurd h2 (by intro hh; cases hh))

theorem conform_enum_ok {nm : String} {lits : List String} {v v' : Val} {s0 s1 : St}
    (h : (ExceptT.run (conform (.enum nm lits) v)).run s0 = (.ok v', s1)) : HasTy (.enum nm lits) v := by
  cases v with
  | lit e o =>
    unfold conform at h
    split at h
    · rename_i hc
      obtain ⟨hn, ho⟩ := hc
      simp only [beq_iff_eq] at hn
      subst hn
      exact .enum ho
    · exfalso
      simp only [stuck, throw, throwThe, MonadExceptOf.throw] at h
      have h2 := congrArg Prod.fst h
      exact absurd h2 (by intro hh; cases hh)
  | _ =>
    simp only [conform, stuck, throw, throwThe, MonadExceptOf.throw] at h
    all_goals (exfalso; have h2 := congrArg Prod.fst h; exact absurd h2 (by intro hh; cases hh))

/-- Where the returned record conforms to its type, each atom `copyAtoms` names evaluates to a value
of its field's type: the field of the record built by `e` holds the atom's value, and binding it to
a `Boolean` or enumeration field keeps exactly a value of that type. -/
theorem copyAtoms_good {n : Nat} {t : Ty} {e : Expr} {s s1 : St} {v v' : Val} {s0 s0' : St}
    (h : (ExceptT.run (evalExpr cx n e)).run s = (.ok v, s1))
    (hc : (ExceptT.run (conform t v)).run s0 = (.ok v', s0')) :
    ∀ ca ∈ copyAtoms t e, ∃ w, Evals cx s.env ca.2 w ∧ HasTy ca.1 w := by
  intro ca hca
  unfold copyAtoms at hca
  split at hca
  · rename_i tn fts nm fes
    cases n with
    | zero => rw [evalExpr] at h; cases h
    | succ n =>
    rw [evalExpr] at h
    obtain ⟨fvs, s2, hfe, h⟩ := bind_ok h
    cases h
    unfold conform at hc
    split at hc
    · simp only [map_eq_pure_bind] at hc
      obtain ⟨fvs', s3, hcf, hc⟩ := bind_ok hc
      cases hc
      simp only [List.mem_filterMap] at hca
      obtain ⟨ft, hft, hca⟩ := hca
      cases hl1 : fts.lookup ft.1 with
      | none => simp [hl1] at hca
      | some tf =>
      cases hl2 : fes.lookup ft.1 with
      | none => simp [hl1, hl2] at hca
      | some a =>
      simp only [hl1, hl2] at hca
      obtain ⟨j, s4, s5, u, hu, henv, hfu⟩ := evalFields_lookup n fes s _ fvs hfe _ _ hl2
      obtain ⟨v0, w0, hv0, hw0, cs, cs', hconf⟩ := conformFields_lookup fts fvs fvs' _ _ ft.1 _ hcf hl1
      rw [hfu] at hv0
      cases hv0
      match tf, hca, hconf with
      | .boolean, hca, hconf =>
        by_cases hp : isPathE a = true
        · simp only [hp, ite_true, Option.some.injEq] at hca
          subst hca
          exact ⟨_, ⟨j, s4, s5, henv, hu⟩, conform_boolean_ok hconf⟩
        · simp [hp] at hca
      | .enum nm' lits, hca, hconf =>
        by_cases hp : isPathE a = true
        · simp only [hp, ite_true, Option.some.injEq] at hca
          subst hca
          exact ⟨_, ⟨j, s4, s5, henv, hu⟩, conform_enum_ok hconf⟩
        · simp [hp] at hca
      | .range .., hca, _ | .integral, hca, _ | .decimal .., hca, _ | .float .., hca, _
      | .record .., hca, _ | .union .., hca, _ | .opt .., hca, _ | .list .., hca, _ | .set .., hca, _
      | .map .., hca, _ | .position .., hca, _ | .fn .., hca, _ | .iter .., hca, _ | .handle .., hca, _
      | .named .., hca, _ | .opaque .., hca, _ => simp at hca
      | .enumSub .., _, hconf => exact (conform_enumSub_absurd hconf).elim
    · cases hc
  · simp at hca

/-- What a successful `retRecAlts` proves on each alternative it does not drop. -/
theorem retRecAlts_inv {fc : PCx} {s : AFState} {t : Ty} {e : Expr} :
    ∀ {alts : List AState}, retRecAlts fc s t e alts = .ok () → ∀ s' ∈ alts,
      (fc.rel && RelDom.infeasible s.f (RelDom.boxOf s')) = false →
      ∃ a, aexpr (fc.withF s.f) s' e = .ok a ∧ ∃ w, bindTo "return" t (relMeetC fc s.f s' e a) = .ok w ∧
        proveReturnEnsures fc s.f (retKnown fc.prog t e) s' w (retFactsWith fc.prog s' t e s.f) t e = .ok ()
  | [], _, s', hm, _ => absurd hm (List.not_mem_nil)
  | s0 :: rest, h, s', hm, hinf => by
      unfold retRecAlts at h
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [hinf] at h
        simp only [except_bind_eq_ok] at h
        obtain ⟨a, hae, w, hb, u3, hp, _⟩ := h
        exact ⟨a, hae, w, hb, by rw [hp]⟩
      · cases hc : (fc.rel && RelDom.infeasible s.f (RelDom.boxOf s0))
        · rw [hc] at h
          simp only [except_bind_eq_ok] at h
          obtain ⟨a, hae, w, hb, u3, hp, h2⟩ := h
          exact retRecAlts_inv h2 s' hm' hinf
        · rw [hc] at h
          exact retRecAlts_inv h s' hm' hinf

end Core.Proof
