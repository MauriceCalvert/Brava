/-
Featherweight Brava — the clauses `g(result)` of a call's `ensure`, read at the variable the call is
bound to, evaluate to `true` (finding #1359).

`ablockL` (Proof.lean) splits the state after `x = f(args)` by the clauses `resEnsCalls fn x`. This
file shows the clauses are true of the frame after the binding: the callee evaluated each `ensure`
clause in a frame where `result` held the value it returned, and a pure call's result depends on its
argument's value only (`callFn_fst_env'`).
-/
import Featherweight.EnsAtom
import Featherweight.EnsCond
import Featherweight.PredFrag
import Featherweight.CallDefs

namespace Core

open Core.Proof

/-- A call that takes no handle by loan has a result that does not depend on the caller's frame
(`PureCall.callFn_fst_env`, which this file cannot import). -/
theorem callFn_fst_env' (cx : Ctx) (n : Nat) (fn : Fn) (vs : List Val) (s : St)
    (hm : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false) :
    ((ExceptT.run (callFn cx n fn vs)).run s).1 =
      ((ExceptT.run (callFn cx n fn vs)).run { s with env := [] }).1 := by
  cases n with
  | zero => unfold callFn; rfl
  | succ k =>
    rw [callFn_eq_none _ _ _ _ hm]
    by_cases hc : (fn.params.length != vs.length) = true
    · simp only [hc, ite_true]; rfl
    · simp only [hc]
      show ((ExceptT.run (frameCall (callInner cx k fn vs))).run s).1 =
        ((ExceptT.run (frameCall (callInner cx k fn vs))).run { s with env := [] }).1
      rw [frameCall_run, frameCall_run]
      split <;> rfl

/-- A variable the frame holds, read in any state with that frame (two steps of fuel). -/
theorem evalArgs_var1 {cx : Ctx} {k : Nat} {z : String} {w : Val} {t : St}
    (h : (t.env.lookup z).bind (·.val) = some w) :
    (ExceptT.run (evalArgs cx (k + 2) [.var z])).run t = (.ok [w], t) := by
  rw [evalArgs]
  refine bind_ok_of' (a := w) (s1 := t) ?_ ?_
  · rw [evalExpr]; exact readVar_of h
  · simp [evalArgs]; rfl

/-- **A call of a function on one variable, true in a frame, is true in any frame holding that
variable's value** (the call's result does not depend on the caller's frame). -/
theorem callVar_evals {cx : Ctx} {g y z : String} {w : Val} {env env' : List (String × Binding)}
    (hy : (env.lookup y).bind (·.val) = some w) (hz : (env'.lookup z).bind (·.val) = some w)
    (h : Evals cx env (.call g [.var y]) (.bool true)) :
    Evals cx env' (.call g [.var z]) (.bool true) := by
  obtain ⟨m, s1, s2, he, hr⟩ := h
  cases m with
  | zero => rw [evalExpr] at hr; cases hr
  | succ n =>
  rw [evalExpr] at hr
  obtain ⟨fn, s3, hf, h⟩ := bind_ok hr
  have hfind : cx.prog.fns.find? (·.name == g) = some fn := by
    unfold findFn at hf
    split at hf
    · rename_i h0
      simp only [pure] at hf
      have := (Prod.mk.inj hf).1
      cases this; exact h0
    · simp only [stuck, throw, throwThe, MonadExceptOf.throw] at hf
      cases hf
  have hs3 : s3 = s1 := by
    unfold findFn at hf
    rw [hfind] at hf
    exact (Prod.mk.inj hf).2.symm
  subst hs3
  by_cases hm : (fn.params.any fun x => x.isMutable) = true
  · rw [if_pos hm] at h
    obtain ⟨_, _, h0, _⟩ := bind_ok h
    cases h0
  rw [if_neg hm] at h
  simp only [] at h
  obtain ⟨vs, s4, hargs, h⟩ := bind_ok h
  obtain ⟨rp, s5, hcall, h⟩ := bind_ok h
  obtain ⟨r, fin⟩ := rp
  have hrv : r = some (.bool true) := by
    cases r with
    | none => simp only [stuck, throw, throwThe, MonadExceptOf.throw] at h; exact absurd (Prod.mk.inj h).1 (by simp)
    | some v =>
        simp only [pure] at h
        have := (Prod.mk.inj h).1
        simp at this
        rw [this]
  subst hrv
  rcases n with _ | _ | k
  · rw [evalArgs] at hargs; cases hargs
  · rw [evalArgs] at hargs
    obtain ⟨_, _, h0, _⟩ := bind_ok hargs
    rw [evalExpr] at h0; cases h0
  have hv1 : (s3.env.lookup y).bind (·.val) = some w := he ▸ hy
  have hargs' := evalArgs_var1 (cx := cx) (k := k) hv1
  rw [hargs'] at hargs
  obtain ⟨hvs, rfl⟩ := Prod.mk.inj hargs
  cases hvs
  let t : St := { s3 with env := env' }
  have hmh : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false := by
    cases hh : fn.params.any (fun q => q.isMutable && q.ty.hasHandle)
    · rfl
    · exfalso
      apply hm
      obtain ⟨q, hq, hq2⟩ := List.any_eq_true.mp hh
      exact List.any_eq_true.mpr ⟨q, hq, (by simpa using hq2 : _ ∧ _).1⟩
  have hfst := callFn_fst_env' cx (k + 1 + 1) fn [w] s3 hmh
  have hfst' := callFn_fst_env' cx (k + 1 + 1) fn [w] t hmh
  have hq : ((ExceptT.run (callFn cx (k + 1 + 1) fn [w])).run t).1 = .ok (some (.bool true), fin) := by
    rw [hfst', ← hfst, hcall]
  obtain ⟨t2, hq2⟩ := fst_ok hq
  have hv2 : (t.env.lookup z).bind (·.val) = some w := hz
  have hft : (ExceptT.run (findFn cx g)).run t = (.ok fn, t) := by
    unfold findFn; rw [hfind]; rfl
  refine ⟨k + 1 + 1 + 1, t, t2, rfl, ?_⟩
  rw [evalExpr]
  refine bind_ok_of' hft ?_
  rw [if_neg hm]
  simp only []
  refine bind_ok_of' (evalArgs_var1 (cx := cx) (k := k) hv2) ?_
  refine bind_ok_of' hq2 ?_
  rfl

/-- **The clauses `g(result)` of a returned call's `ensure`, read at `x`, are true where `x` holds the
value** the call returned. -/
theorem callEns_evals {cx : Ctx} {f x : String} {args : List Expr} {fn : Fn} {t : Ty} {n : Nat} {s s2 : St}
    {v0 : Val} {env' : List (String × Binding)}
    (hfind : cx.prog.fns.find? (·.name == f) = some fn) (hres : fn.result = some t)
    (hrun : (ExceptT.run (evalExpr cx n (.call f args))).run s = (.ok v0, s2))
    (hx : (env'.lookup x).bind (·.val) = some v0) :
    ∀ c ∈ resEnsCalls fn x, Evals cx env' c (.bool true) := by
  intro c hc
  cases n with
  | zero => rw [evalExpr] at hrun; cases hrun
  | succ n =>
  rw [evalExpr] at hrun
  obtain ⟨fn', s3, hf, h⟩ := bind_ok hrun
  unfold findFn at hf
  rw [hfind] at hf
  have hfn : fn' = fn := by
    simp only [pure] at hf
    have := (Prod.mk.inj hf).1
    cases this
    rfl
  subst hfn
  by_cases hm : (fn'.params.any fun x => x.isMutable) = true
  · rw [if_pos hm] at h
    obtain ⟨_, _, h0, _⟩ := bind_ok h
    cases h0
  rw [if_neg hm] at h
  simp only [] at h
  obtain ⟨vs, s4, hargs, h⟩ := bind_ok h
  obtain ⟨rp, s5, hcall, h⟩ := bind_ok h
  obtain ⟨r, fin⟩ := rp
  have hrv : r = some v0 := by
    cases r with
    | none =>
        simp only [stuck, throw, throwThe, MonadExceptOf.throw] at h
        exact absurd (Prod.mk.inj h).1 (by simp)
    | some v =>
        simp only [pure] at h
        have := (Prod.mk.inj h).1
        simp at this
        rw [this]
  subst hrv
  obtain ⟨env0, henv0, hens⟩ := callFn_ens hres hcall
  obtain ⟨c0, hc0, hmatch⟩ := List.mem_filterMap.mp hc
  obtain ⟨k, sa, sb, hsa, hev⟩ := hens c0 hc0
  cases c0 with
  | call g as =>
      cases as with
      | nil => simp at hmatch
      | cons a as' =>
          cases as' with
          | cons _ _ => simp at hmatch
          | nil =>
              cases a with
              | var r =>
                  simp only [] at hmatch
                  split at hmatch
                  · rename_i hr
                    have hr' : r = "result" := by simpa using hr
                    subst hr'
                    cases hmatch
                    exact callVar_evals (env := env0) henv0 hx ⟨k, sa, sb, hsa, hev⟩
                  · cases hmatch
              | _ => simp at hmatch
  | _ => simp at hmatch

end Core
