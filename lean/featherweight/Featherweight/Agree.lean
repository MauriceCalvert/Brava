/-
Featherweight Brava — the proof layer's types agree with `Check`'s (towards T7).

The proof layer recomputes a static type with `Check.infer` over an
environment built from its abstract state (`exprTy`, `scrutTy`): for a
positioned subscript (R51) and for a `case` binder. That environment and
`Check`'s own one agree on the type of every name both can read. So when
both inferences succeed, they give the same type: what the proof layer
assumes of a position is what `Check` checked.
-/
import Featherweight.ExprSound

namespace Core

/-- Two environments agree on the types of the names both can read. -/
def TyAgree (Γ Γ' : Env) : Prop :=
  ∀ x vi vi', lookupVar Γ x = .ok vi → lookupVar Γ' x = .ok vi' → vi.ty = vi'.ty

@[simp] theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem except_pure_eq_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

@[simp] theorem fail_eq_ok {α : Type} {m : String} {b : α} : (fail m : C α) = .ok b ↔ False := by
  simp [fail, throw, throwThe, MonadExceptOf.throw, Except.error]

theorem findFnC_same {p : Program} {f : String} {a b : Fn} (h1 : findFnC p f = .ok a)
    (h2 : findFnC p f = .ok b) : a = b := by
  rw [h1] at h2; cases h2; rfl

theorem findGw_same {p : Program} {g : String} {a b : Gateway} (h1 : findGw p g = .ok a)
    (h2 : findGw p g = .ok b) : a = b := by
  rw [h1] at h2; cases h2; rfl

-- Peel one bind off both sides: equal inputs give equal outputs.
set_option hygiene false in
macro "agstep" : tactic => `(tactic| (
  obtain ⟨t1, e1, h1⟩ := h1
  obtain ⟨t2, e2, h2⟩ := h2
  first
    | (have h12 := e1.symm.trans e2; cases h12)
    | (have h12 : t1 = t2 := infer_agree _ _ hp _ _ ha _ _ _ _ e1 e2; subst h12)
    | (rw [hp] at e1; have h12 := e1.symm.trans e2; cases h12)
    | skip))

set_option hygiene false in
macro "agsimp" : tactic => `(tactic|
  simp only [except_bind_eq_ok, except_pure_eq_ok, fail_eq_ok, false_and, and_false, exists_false,
    exists_const, reduceCtorEq] at h1 h2)

set_option hygiene false in
macro "agclose" : tactic => `(tactic| first
  | rfl
  | (subst h1; subst h2; rfl)
  | (rw [h1] at h2; cases h2; rfl)
  | (cases h1)
  | (cases h2))

set_option hygiene false in
macro "agree_tac" : tactic => `(tactic| (
  (try dsimp only at h1 h2)
  (try agsimp)
  repeat (first
    | agstep
    | (revert h1 h2; split <;> (intro h1 h2; (try agsimp)))
    | (split at h1 <;> (try agsimp))
    | (split at h2 <;> (try agsimp)))
  all_goals agclose))

/-- `==` and `!=` are Boolean, however their operands are checked. -/
theorem infer_eqne_bool {fc : FnCx} {Γ : Env} {ap : Bool} {op : Prim} {a b : Expr} {T : Ty}
    (hop : op = .eq ∨ op = .ne) (h : infer fc Γ ap (.prim op [a, b]) = .ok T) : T = .boolean := by
  have key : ∀ (c : Bool) (m : String), (if c = true then (do fail m; pure Ty.boolean : C Ty)
      else pure Ty.boolean) = .ok T → T = .boolean := by
    intro c m hx
    cases c <;> simp [fail, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hx
    exact hx.symm
  rcases hop with rfl | rfl <;>
  · unfold infer at h
    dsimp only at h
    split at h
    · rw [except_bind_eq_ok] at h
      obtain ⟨_, _, h⟩ := h
      exact key _ _ h
    · rw [except_bind_eq_ok] at h
      obtain ⟨_, _, h⟩ := h
      rw [except_bind_eq_ok] at h
      obtain ⟨_, _, h⟩ := h
      exact key _ _ h

set_option maxHeartbeats 4000000 in
mutual
theorem infer_agree (fc fc' : FnCx) (hp : fc.prog = fc'.prog) (Γ Γ' : Env) (ha : TyAgree Γ Γ') :
    ∀ (ap : Bool) (e : Expr) (T T' : Ty), infer fc Γ ap e = .ok T → infer fc' Γ' ap e = .ok T' → T = T'
  | ap, e, T, T', h1, h2 => by
    cases e with
    | val v =>
        cases v <;> simp only [infer] at h1 h2 <;> simp_all
    | var x =>
        simp only [infer, except_bind_eq_ok] at h1 h2
        obtain ⟨vi, hv, h1⟩ := h1
        obtain ⟨vi', hv', h2⟩ := h2
        have := ha x vi vi' hv hv'
        split at h1 <;> split at h2 <;> simp_all
    | prim op args =>
        by_cases heq : (op = .eq ∨ op = .ne) ∧ args.length = 2
        · obtain ⟨hop, hl⟩ := heq
          match args, hl with
          | [a, b], _ => rw [infer_eqne_bool hop h1, infer_eqne_bool hop h2]
        revert h1 h2
        unfold infer
        split
        all_goals intro h1 h2
        all_goals first
          | (exfalso; exact heq ⟨.inl rfl, rfl⟩)
          | (exfalso; exact heq ⟨.inr rfl, rfl⟩)
          | agree_tac
          | skip
        all_goals (try (simp only [except_bind_eq_ok, except_pure_eq_ok] at *; subst_vars; done))
        all_goals (try (simp_all; done))
    | record name fs =>
        simp only [infer, except_bind_eq_ok, except_pure_eq_ok] at h1 h2
        obtain ⟨ts, hts, rfl⟩ := h1
        obtain ⟨ts', hts', rfl⟩ := h2
        rw [inferFields_agree fc fc' hp Γ Γ' ha fs ts ts' hts hts']
    | _ =>
        revert h1 h2
        unfold infer
        intro h1 h2
        agree_tac

theorem inferFields_agree (fc fc' : FnCx) (hp : fc.prog = fc'.prog) (Γ Γ' : Env) (ha : TyAgree Γ Γ') :
    ∀ (fs : List (String × Expr)) (ts ts' : List (String × Ty)),
      inferFields fc Γ fs = .ok ts → inferFields fc' Γ' fs = .ok ts' → ts = ts'
  | [], ts, ts', h1, h2 => by simp only [inferFields] at h1 h2; simp_all
  | (f, e) :: fs, ts, ts', h1, h2 => by
      simp only [inferFields, except_bind_eq_ok, except_pure_eq_ok] at h1 h2
      obtain ⟨t, ht, rest, hr, rfl⟩ := h1
      obtain ⟨t', ht', rest', hr', rfl⟩ := h2
      rw [infer_agree fc fc' hp Γ Γ' ha false e t t' ht ht', inferFields_agree fc fc' hp Γ Γ' ha fs rest rest' hr hr']
end

end Core
