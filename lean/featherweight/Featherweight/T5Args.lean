/-
Featherweight Brava — T5: the arguments of a loan call.

The original evaluates a loan call's arguments in order, reading each loaned
variable where it stands; the rewrite evaluates the value arguments, in order,
into a chain, and reads the loaned variables when it calls the loan copy. Reads
change nothing, so the two agree.
-/
import Featherweight.T5Stmt

namespace Core
namespace Deloan

open Core.Proof

/-! ## The original's argument evaluation, alone -/

theorem callArgs_facts (cx : Ctx) : ∀ (n : Nat) (args : List Arg),
    EnvPres (evalCallArgs cx n args) ∧ NC (evalCallArgs cx n args)
  | 0, _ => by unfold evalCallArgs; exact ⟨EnvPres.throw' _, NC.throw' trivial⟩
  | n + 1, [] => by unfold evalCallArgs; exact ⟨EnvPres.pure' _, NC.pure' _⟩
  | n + 1, a :: as => by
      unfold evalCallArgs
      obtain ⟨h1, h2⟩ := callArgs_facts cx n as
      cases a with
      | value e =>
          exact ⟨EnvPres.bind' ((eval_env cx n).1 e) fun _ => EnvPres.bind' h1 fun _ => EnvPres.pure' _,
            NC.bind' ((nc cx n).1 e) fun _ => NC.bind' h2 fun _ => NC.pure' _⟩
      | loan x =>
          exact ⟨EnvPres.bind' (EnvPres.ofSt (readVar_st x)) fun _ => EnvPres.bind' h1 fun _ => EnvPres.pure' _,
            NC.bind' (readVar_nc x) fun _ => NC.bind' h2 fun _ => NC.pure' _⟩

/-- A loaned argument's value is the variable's value in the frame (reads change nothing). -/
def LoanVals (e : BEnv) : List Arg → List Val → Prop
  | .loan x :: as, v :: vs => (∃ b, e.lookup x = some b ∧ b.val = some v) ∧ LoanVals e as vs
  | .value _ :: as, _ :: vs => LoanVals e as vs
  | [], [] => True
  | _, _ => False

theorem callArgs_loanVals (cx : Ctx) : ∀ (n : Nat) (args : List Arg) (s : St) (vs : List Val),
    ((ExceptT.run (evalCallArgs cx n args)).run s).1 = .ok vs → LoanVals s.env args vs
  | 0, _, s, vs, h => by unfold evalCallArgs at h; cases h
  | n + 1, [], s, vs, h => by unfold evalCallArgs at h; cases h; trivial
  | n + 1, a :: as, s, vs, h => by
      unfold evalCallArgs at h
      cases a with
      | value e =>
          rw [run_bind_eq] at h
          have he := (eval_env cx n).1 e s
          revert h he
          generalize (ExceptT.run (evalExpr cx n e)).run s = c
          obtain ⟨r, t⟩ := c
          intro h he
          cases r with
          | error _ => cases h
          | ok v =>
              dsimp only at h
              rw [run_bind_eq] at h
              have hr := callArgs_loanVals cx n as t
              revert h hr
              generalize (ExceptT.run (evalCallArgs cx n as)).run t = c
              obtain ⟨r', t'⟩ := c
              intro h hr
              cases r' with
              | error _ => cases h
              | ok vs' =>
                  cases h
                  have := hr vs' rfl
                  simp only at he
                  rw [he] at this
                  exact this
      | loan x =>
          rw [run_bind_eq, readVar_run] at h
          revert h
          rcases hx : s.env.lookup x with _ | ⟨bt, _ | v⟩
          · intro h; cases h
          · intro h; cases h
          · intro h
            dsimp only at h
            rw [run_bind_eq] at h
            have hr := callArgs_loanVals cx n as s
            revert h hr
            generalize (ExceptT.run (evalCallArgs cx n as)).run s = c
            obtain ⟨r', t'⟩ := c
            intro h hr
            cases r' with
            | error _ => cases h
            | ok vs' =>
                cases h
                exact ⟨⟨⟨bt, some v⟩, hx, rfl⟩, hr vs' rfl⟩

/-! ## Reading a chain -/

theorem field_run (cx : Ctx) (k : Nat) (b : Expr) (f : String) (st : St) (v : Val) (fvs : List (String × Val))
    (hb : (ExceptT.run (evalExpr cx k b)).run st = (.ok (.record nm fvs), st)) (hf : fvs.lookup f = some v) :
    (ExceptT.run (evalExpr cx (k + 1) (.field b f))).run st = (.ok v, st) := by
  rw [evalExpr, run_bind_eq, hb]
  dsimp only
  rw [hf]
  rfl

theorem eval_nextN (cx : Ctx) (b : Expr) (L : List Val) (kb : Nat) (st : St)
    (hb : ∀ k, kb ≤ k → (ExceptT.run (evalExpr cx k b)).run st = (.ok (chainV L), st)) :
    ∀ i, i ≤ L.length → ∀ k, kb + i ≤ k →
      (ExceptT.run (evalExpr cx k (nextN i b))).run st = (.ok (chainV (L.drop i)), st)
  | 0, _, k, hk => by rw [nextN, List.drop_zero]; exact hb k (by omega)
  | i + 1, hi, k, hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have ih := eval_nextN cx b L kb st hb i (by omega) k' (by omega)
      have hdrop : L.drop i = L[i] :: L.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      rw [hdrop] at ih
      rw [nextN]
      exact field_run cx k' (nextN i b) "#n" st _ _ ih (by simp [List.lookup_cons])

theorem eval_access (cx : Ctx) (b : Expr) (L : List Val) (kb : Nat) (st : St)
    (hb : ∀ k, kb ≤ k → (ExceptT.run (evalExpr cx k b)).run st = (.ok (chainV L), st))
    (i : Nat) (hi : i < L.length) (k : Nat) (hk : kb + i + 1 ≤ k) :
    (ExceptT.run (evalExpr cx k (access i b))).run st = (.ok L[i], st) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := eval_nextN cx b L kb st hb i (by omega) k' (by omega)
  have hdrop : L.drop i = L[i] :: L.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons (by omega)]
  rw [hdrop] at h
  exact field_run cx k' (nextN i b) "#h" st _ _ h (by simp [List.lookup_cons])

theorem eval_var (cx : Ctx) (y : String) (st : St) (bt : Option Ty) (v : Val)
    (h : st.env.lookup y = some ⟨bt, some v⟩) :
    ∀ k, 1 ≤ k → (ExceptT.run (evalExpr cx k (.var y))).run st = (.ok v, st) := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [evalExpr, readVar_run, h]

/-! ## The loan copy's arguments -/

/-- The loaned values are in the frame. -/
def LoanIn (e : BEnv) : List Arg → List Val → Prop
  | .loan x :: as, v :: vs => (∃ bt, e.lookup x = some ⟨bt, some v⟩) ∧ LoanIn e as vs
  | .value _ :: as, _ :: vs => LoanIn e as vs
  | [], [] => True
  | _, _ => False

theorem loanVals_in : ∀ {e : BEnv} {args : List Arg} {vs : List Val}, LoanVals e args vs → LoanIn e args vs
  | _, [], [], _ => trivial
  | _, .value _ :: as, _ :: vs, h => loanVals_in (args := as) (vs := vs) h
  | e, .loan x :: as, v :: vs, ⟨⟨⟨bt, bv⟩, h1, h2⟩, h⟩ => by
      simp only at h2; subst h2
      exact ⟨⟨bt, h1⟩, loanVals_in h⟩
  | _, [], _ :: _, h => by simp [LoanVals] at h
  | _, _ :: _, [], h => by simp [LoanVals] at h

theorem length_of_loanIn : ∀ {e : BEnv} {args : List Arg} {vs : List Val}, LoanIn e args vs → vs.length = args.length
  | _, [], [], _ => rfl
  | _, .value _ :: as, _ :: vs, h => by simp [length_of_loanIn (args := as) (vs := vs) h]
  | _, .loan _ :: as, _ :: vs, ⟨_, h⟩ => by simp [length_of_loanIn h]
  | _, [], _ :: _, h => by simp [LoanIn] at h
  | _, _ :: _, [], h => by simp [LoanIn] at h

theorem pickVals_length : ∀ (args : List Arg) (vs : List Val), (pickVals args vs).length ≤ args.length
  | [], _ => by simp [pickVals]
  | .value _ :: as, v :: vs => by simp [pickVals]; exact pickVals_length as vs
  | .loan _ :: as, _ :: vs => by simp [pickVals]; have := pickVals_length as vs; omega
  | _ :: _, [] => by simp [pickVals]

theorem eval_convArgs (cx : Ctx) (st : St) (bt : Option Ty) :
    ∀ (args : List Arg) (vs : List Val) (pre : List Val),
      st.env.lookup "#a" = some ⟨bt, some (chainV (pre ++ pickVals args vs))⟩ → LoanIn st.env args vs →
      ∀ k, 2 * args.length + pre.length + 4 ≤ k →
        (ExceptT.run (evalArgs cx k (convArgs pre.length args))).run st = (.ok vs, st)
  | [], vs, pre, _, hl, k, hk => by
      cases vs with
      | cons _ _ => simp [LoanIn] at hl
      | nil =>
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [convArgs, evalArgs]
          · rfl
          · exact Nat.succ_ne_zero _
  | .value e :: as, v :: vs, pre, ha, hl, k, hk => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [convArgs, evalArgs, run_bind_eq]
      have hL : pre ++ pickVals (.value e :: as) (v :: vs) = (pre ++ [v]) ++ pickVals as vs := by
        simp [pickVals]
      rw [hL] at ha
      have hacc := eval_access cx (.var "#a") ((pre ++ [v]) ++ pickVals as vs) 1 st
        (fun k hk => eval_var cx "#a" st bt _ ha k hk) pre.length (by simp) k' (by simp at hk ⊢; omega)
      rw [hacc]
      dsimp only
      rw [run_bind_eq]
      have := eval_convArgs cx st bt as vs (pre ++ [v]) ha hl k' (by simp at hk ⊢; omega)
      simp only [List.length_append, List.length_singleton] at this
      rw [this]
      simp <;> rfl
  | .loan x :: as, v :: vs, pre, ha, hl, k, hk => by
      obtain ⟨⟨bt', hx⟩, hl'⟩ := hl
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [convArgs, evalArgs, run_bind_eq, eval_var cx x st bt' v hx k' (by omega)]
      dsimp only
      rw [run_bind_eq]
      have hL : pre ++ pickVals (.loan x :: as) (v :: vs) = pre ++ pickVals as vs := by simp [pickVals]
      rw [hL] at ha
      rw [eval_convArgs cx st bt as vs pre ha hl' k' (by simp at hk ⊢; omega)]
      rfl
  | .value _ :: _, [], _, _, hl, _, _ => by simp [LoanIn] at hl
  | .loan _ :: _, [], _, _, hl, _, _ => by simp [LoanIn] at hl

/-! ## A loan per `mutable` parameter -/

abbrev cmBody (pa : Param × Arg) (_ : PUnit.{1}) : M (ForInStep PUnit.{1}) :=
  match pa with
  | (p, a) =>
    match a with
    | Arg.loan _ =>
      if p.isMutable = true then pure (ForInStep.yield PUnit.unit)
      else do
        stuck (toString "loan to ordinary parameter " ++ toString p.name)
        pure (ForInStep.yield PUnit.unit)
    | Arg.value _ =>
      if p.isMutable = true then do
        stuck (toString "value to mutable parameter " ++ toString p.name)
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit)

theorem cmBody_ok (q : Param) (a : Arg) (s t : St) (y : ForInStep PUnit.{1})
    (h : (ExceptT.run (cmBody (q, a) PUnit.unit)).run s = (.ok y, t)) :
    y = .yield ⟨⟩ ∧ t = s ∧ ((∃ x, a = .loan x) ↔ q.isMutable = true) := by
  simp only [cmBody] at h
  cases a with
  | loan x =>
      cases hq : q.isMutable
      · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
        rw [run_bind_eq] at h
        cases h
      · simp only [hq, ↓reduceIte] at h
        cases h
        exact ⟨rfl, rfl, by simp⟩
  | value e =>
      cases hq : q.isMutable
      · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
        cases h
        exact ⟨rfl, rfl, by simp⟩
      · simp only [hq, ↓reduceIte] at h
        rw [run_bind_eq] at h
        cases h

theorem modes_loop : ∀ (ps : List Param) (as : List Arg) (s : St), ps.length = as.length →
    ((ExceptT.run (forIn (ps.zip as) PUnit.unit cmBody)).run s).1 = .ok () →
    (loansOf as).length = (ps.filter (·.isMutable)).length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | q :: ps, a :: as, s, hl, h => by
      rw [List.zip_cons_cons, List.forIn_cons, run_bind_eq] at h
      revert h
      generalize hb : (ExceptT.run (cmBody (q, a) PUnit.unit)).run s = c
      obtain ⟨r, t⟩ := c
      intro h
      cases r with
      | error _ => cases h
      | ok y =>
          obtain ⟨hy, ht, hmode⟩ := cmBody_ok q a s t y hb
          subst hy
          dsimp only at h
          have ih := modes_loop ps as t (by simpa using hl) h
          cases a with
          | loan x =>
              have hq : q.isMutable = true := hmode.mp ⟨x, rfl⟩
              simp [loansOf, List.filter_cons, hq, ih]
          | value e =>
              have hq : q.isMutable = false := by
                cases h' : q.isMutable
                · rfl
                · obtain ⟨_, he⟩ := hmode.mpr h'; cases he
              simp [loansOf, List.filter_cons, hq, ih]

theorem checkModes_ok (fn : Fn) (args : List Arg) (s : St) (h : ((ExceptT.run (checkModes fn args)).run s).1 = .ok ()) :
    (loansOf args).length = (fn.params.filter (·.isMutable)).length := by
  unfold checkModes at h
  dsimp only at h
  by_cases hl : (fn.params.length != args.length) = true
  · simp only [hl, ↓reduceIte] at h
    rw [run_bind_eq] at h
    cases h
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    rw [run_bind_eq] at h
    have hlen : fn.params.length = args.length := by simpa using hl
    revert h
    generalize hf : (ExceptT.run (forIn (fn.params.zip args) PUnit.unit cmBody)).run s = c
    obtain ⟨r, t⟩ := c
    intro h
    cases r with
    | error _ => cases h
    | ok _ => exact modes_loop fn.params args s hlen (by rw [hf])

/-- A read the rewritten side does not make. -/
theorem Sim.readFirst {K : RelK} {x : String} {f : Val → M α} {y : M β} {R : α → β → Prop}
    (hG : ∀ m, ¬ K.G (.stuck m)) (hf : ∀ v, Sim K R (f v) y) : Sim K R (readVar x >>= f) y := by
  intro s0 s hS hg
  rw [run_bind_eq, readVar_run] at hg ⊢
  revert hg
  rcases s0.env.lookup x with _ | ⟨_, _ | v⟩
  · exact fun hg => (hG _ hg).elim
  · exact fun hg => (hG _ hg).elim
  · exact fun hg => hf v s0 s hS hg

theorem Sim.bindPureLeft {K : RelK} {x : M α} {y : M β} {g : α → γ} {R : α → β → Prop} {R' : γ → β → Prop}
    (hx : Sim K R x y) (h : ∀ a b, R a b → R' (g a) b) : Sim K R' (x >>= fun a => pure (g a)) y := by
  have := Sim.bind' (f := fun a => pure (g a)) (g := pure) hx fun a b hab => Sim.pure' (h a b hab)
  rw [bind_pure] at this
  exact this

section succ
variable {p : Program} (hc : Clean p) {o : Oracle} {n m : Nat} (ih : N5 p o n) (hm : φ p n ≤ m)
include hc ih hm

theorem cargs_succ (hmC : φ p n + fuelC p ≤ m + 1) (args : List Arg) :
    Sim (KX (loanedNames p) false) (fun vs c => c = chainV (pickVals args vs))
      (evalCallArgs (cx0 p o) (n + 1) args) (evalExpr (cx1 p o) (m + 1) (chainE (valueArgs args))) := by
  have hC := fuelC_pos p
  cases args with
  | nil =>
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [evalCallArgs, valueArgs, chainE, evalExpr]
      · show Sim _ _ (pure []) (do pure (Val.record "#N" (← evalFields (cx1 p o) (k + 1) [])))
        rw [evalFields]
        · exact Sim.pure' rfl
        · exact Nat.succ_ne_zero _
      · exact Nat.succ_ne_zero _
  | cons a as =>
      cases a with
      | value e =>
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by unfold φ at hm; omega⟩
          have hk : φ p n ≤ k + 1 := by omega
          have hk' : φ p n ≤ k := by omega
          rw [evalCallArgs, valueArgs, chainE, evalExpr]
          show Sim _ _ _ (do pure (Val.record "#C" (← evalFields (cx1 p o) (k + 2) _)))
          rw [evalFields, evalFields]
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by unfold φ at hk'; omega⟩
          rw [evalFields]
          · simp only [bind_assoc, pure_bind]
            refine Sim.bind' (ih.expr false (k' + 1 + 1) hk e) fun v v' hv => ?_
            subst hv
            refine Sim.bind' (ih.cargs (k' + 1) hk' as) fun vs c hcv => ?_
            exact Sim.pure' (by rw [hcv]; rfl)
          · exact Nat.succ_ne_zero _
      | loan x =>
          rw [evalCallArgs, valueArgs]
          refine Sim.readFirst (fun _ h => h) fun v => ?_
          exact Sim.bindPureLeft (ih.cargs (m + 1) (by omega) as) fun vs c hcv => hcv

end succ

end Deloan
end Core
