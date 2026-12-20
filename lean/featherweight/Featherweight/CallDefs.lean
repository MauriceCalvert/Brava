/-
Featherweight Brava — the phases of a call, as definitions (`callInner`, `endPhase`) and the
unfolding `callFn_eq`. Shared by the proof layer (`CallProof`) and the relational runs (`T6`,
`PureCall`), which come before it.
-/
import Featherweight.Hoare
import Featherweight.Rel
import Featherweight.ExprSound

namespace Core

/-- The part of `callFn` that runs in the callee's frame (copied verbatim). -/
def callInner (cx : Ctx) (n : Nat) (fn : Fn) (vs : List Val) : M (Option Val × List Val) := do
  bindParams fn vs
  for c in fn.require do
    match ← evalExpr cx n c with
    | .bool true => pure ()
    | .bool false => raise .assertError
    | _ => stuck "require is not Boolean"
  let result ← match ← attempt (execBlock cx n fn.body) with
    | .ok () => match fn.result with
      | none => pure none
      | some _ => stuck s!"{fn.name} ends without return"
    | .error (.ret v) => match fn.result with
      | some t => do
          let v ← conform t v
          checkPos t v
          pure (some v)
      | none => stuck s!"{fn.name} returns a value but declares none"
    | .error .exit => stuck "exit outside a loop"
    | .error .next => stuck "next outside a loop"
    | .error e => throw e
  if let some v := result then declare "result" none v
  for c in fn.ensure do
    match ← evalExpr cx n c with
    | .bool true => pure ()
    | .bool false => raise .assertError
    | _ => stuck "ensure is not Boolean"
  let finals ← (fn.params.filter (·.isMutable)).mapM (readVar ·.name)
  pure (result, finals)

theorem callFn_eq (cx : Ctx) (n : Nat) (fn : Fn) (vs : List Val) :
    callFn cx (n + 1) fn vs = (do
      if fn.params.length != vs.length then stuck s!"{fn.name}: wrong argument count"
      stackMut cx (callRelease cx n) fn vs
      frameCall (unwindMut cx (callRelease cx n) fn vs (callInner cx n fn vs))) := by
  rw [callFn]; rfl

/-- A function with no `mutable` parameter whose type carries a handle checks nothing before its
frame: `stackMut` is `pure ()`. -/
theorem stackMut_of_none {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {fn : Fn} {vs : List Val}
    (h : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false) :
    stackMut cx call fn vs = pure () := by
  rw [stackMut, if_neg (by simp [h])]

/-- A function with no `mutable` parameter whose type carries a handle — every function `Check`
accepts (`paramRole`, R-15-WITH-17) — has nothing to release on a panic: `unwindMut` is the run
itself. -/
theorem unwindMut_of_none {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {fn : Fn} {vs : List Val} {α : Type}
    (x : M α) (h : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false) :
    unwindMut cx call fn vs x = x := by
  rw [unwindMut, if_neg (by simp [h])]

/-- A call of such a function is its frame over `callInner` (no `stackMut`, no `unwindMut`). -/
theorem callFn_eq_none (cx : Ctx) (n : Nat) (fn : Fn) (vs : List Val)
    (h : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false) :
    callFn cx (n + 1) fn vs = (do
      if fn.params.length != vs.length then stuck s!"{fn.name}: wrong argument count"
      frameCall (callInner cx n fn vs)) := by
  rw [callFn_eq, stackMut_of_none h, unwindMut_of_none _ h, pure_bind]

/-- `result`, `ensure` and the finals (copied verbatim from `callFn`). -/
def endPhase (cx : Ctx) (n : Nat) (fn : Fn) (result : Option Val) : M (Option Val × List Val) := do
  if let some v := result then declare "result" none v
  for c in fn.ensure do
    match ← evalExpr cx n c with
    | .bool true => pure ()
    | .bool false => raise .assertError
    | _ => stuck "ensure is not Boolean"
  let finals ← (fn.params.filter (·.isMutable)).mapM (readVar ·.name)
  pure (result, finals)

/-- `stackMut` that completes normally leaves the state as it was. -/
theorem stackMut_run_ok {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {fn : Fn} {vs : List Val}
    {s t : St} {u : Unit} (h : (ExceptT.run (stackMut cx call fn vs)).run s = (.ok u, t)) : t = s := by
  unfold stackMut at h
  split at h
  · obtain ⟨st, s1, hg, h2⟩ := bind_ok h
    have e1 : s1 = s := (congrArg Prod.snd hg).symm
    subst e1
    split at h2
    · obtain ⟨_, _, _, h3⟩ := bind_ok h2; cases h3
    · exact (congrArg Prod.snd h2).symm
  · exact (congrArg Prod.snd h).symm

/-- `unwindMut` that completes normally is its run (#811: the unwind acts only on a panic). -/
theorem unwindMut_run_ok {cx : Ctx} {call : Fn → List Val → M (Option Panic)} {fn : Fn} {vs : List Val}
    {α : Type} {x : M α} {s t : St} {a : α}
    (h : (ExceptT.run (unwindMut cx call fn vs x)).run s = (.ok a, t)) : (ExceptT.run x).run s = (.ok a, t) := by
  unfold unwindMut at h
  split at h
  · obtain ⟨r, s1, hr, h2⟩ := bind_ok h
    rw [attempt_runR] at hr
    have hr1 : ((ExceptT.run x).run s).1 = r := Except.ok.inj (congrArg Prod.fst hr)
    have hr2 : ((ExceptT.run x).run s).2 = s1 := congrArg Prod.snd hr
    subst hr1 hr2
    revert h2
    rcases hq : (ExceptT.run x).run s with ⟨q1, q2⟩
    intro h2
    cases q1 with
    | ok b =>
        have e1 := congrArg Prod.fst h2
        have e2 := congrArg Prod.snd h2
        have e3 : b = a := Except.ok.inj e1
        subst e3; subst e2; rfl
    | error e =>
        cases e
        all_goals first
          | (obtain ⟨_, _, _, h3⟩ := bind_ok h2; obtain ⟨_, _, _, h4⟩ := bind_ok h3; cases h4)
          | cases h2
  · exact h

/-- A call that completes normally ran its frame over `callInner`: `stackMut` and `unwindMut`
(#811) act only on a panic. -/
theorem callFn_inner_ok {cx : Ctx} {n : Nat} {fn : Fn} {vs : List Val} {s t : St} {a : Option Val × List Val}
    (h : (ExceptT.run (callFn cx (n + 1) fn vs)).run s = (.ok a, t)) :
    (ExceptT.run (frameCall (callInner cx n fn vs))).run s = (.ok a, t) := by
  rw [callFn_eq] at h
  by_cases hc : (fn.params.length != vs.length) = true
  · simp only [hc, if_true] at h
    obtain ⟨_, _, h0, _⟩ := bind_ok h; cases h0
  simp only [hc, Bool.false_eq_true, if_false, ↓reduceIte] at h
  obtain ⟨u, s1, hs, h2⟩ := bind_ok h
  have e1 := stackMut_run_ok hs
  subst e1
  rw [frameCall_run] at h2 ⊢
  split at h2
  · cases h2
  · rename_i h0
    rw [if_neg h0]
    revert h2
    generalize hq : (ExceptT.run (unwindMut cx (callRelease cx n) fn vs (callInner cx n fn vs))).run
      { s1 with env := [], stack := s1.stack - 1 } = q
    obtain ⟨q1, q2⟩ := q
    intro h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [unwindMut_run_ok hq]

end Core
