/-
Featherweight Brava — theorem T3 (determinism).

A run reads its oracle only at gateway calls (`gatewayStep`) and release steps (`releaseId`, under
the name `releaseGw`, finding #474), and every such step is recorded in the state's gateway log
(`St.gwLog`: name, arguments, call number). T3: two oracles that give the same
answer to every call in the log of a run under the first give the same run — the same outcome and
the same final state. So the outcome depends on the oracle only through the answers to the gateway
calls the run actually makes; in particular a run that calls no gateway does not depend on the
oracle at all.

The proof is a relational version of the fuel induction of `ownAt`: `Det o1 o2 x1 x2` says that
from any state `x1` (under the first oracle) only adds to the log, and that `x2` (under the second)
runs exactly as `x1` does when the oracles agree on `x1`'s final log.
-/
import Featherweight.T1T2
import Featherweight.Rel

namespace Core

open Core.Proof

/-! ## Agreement and relational runs -/

/-- Two oracles agree on every call in a log. -/
def Agree (o1 o2 : Oracle) (log : List (String × List Val × Nat)) : Prop :=
  ∀ q ∈ log, o1 q.1 q.2.1 q.2.2 = o2 q.1 q.2.1 q.2.2

theorem Agree.suffix {o1 o2 : Oracle} {l1 l2 : List (String × List Val × Nat)} (h : Agree o1 o2 l2)
    (hs : l1 <:+ l2) : Agree o1 o2 l1 := fun q hq => h q (hs.subset hq)

/-- `x1` and `x2` run alike from `s`, as long as the oracles agree on `x1`'s final log, and `x1` only
adds to the log. -/
def DetAt (o1 o2 : Oracle) (s : St) (x1 x2 : M α) : Prop :=
  s.gwLog <:+ ((ExceptT.run x1).run s).2.gwLog ∧
    (Agree o1 o2 ((ExceptT.run x1).run s).2.gwLog → (ExceptT.run x2).run s = (ExceptT.run x1).run s)

def Det (o1 o2 : Oracle) (x1 x2 : M α) : Prop := ∀ s, DetAt o1 o2 s x1 x2

/-- A computation that leaves the log alone. -/
def LogH (x : M α) : Prop :=
  ∀ s0, Hoare (· = s0) x (fun _ s => s.gwLog = s0.gwLog) (fun _ s => s.gwLog = s0.gwLog)

namespace LogH

theorem ofSt {x : M α} (h : StPres x) : LogH x := by
  intro s0 s hs
  subst hs
  have he := h s
  revert he
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  intro he
  cases r <;> (show s'.gwLog = s.gwLog; have e : s' = s := he; rw [e])

theorem pure' (a : α) : LogH (pure a : M α) := fun _ => Hoare.pure' fun _ h => by rw [h]
theorem throw' (e : Signal) : LogH (throw e : M α) := fun _ => Hoare.throw' fun _ h => by rw [h]
theorem bind' {x : M α} {f : α → M β} (hx : LogH x) (hf : ∀ a, LogH (f a)) : LogH (x >>= f) := by
  intro s0
  refine Hoare.bind' (hx s0) fun a => Hoare.intro fun s1 h1 => ?_
  exact Hoare.conseq (hf a s1) (fun _ h => h) (fun _ _ h => h.trans h1) (fun _ _ h => h.trans h1)
theorem get' : LogH (get : M St) := fun _ => Hoare.post Hoare.get' fun _ _ ⟨h, _⟩ => by rw [h]
theorem modifyKeep {g : St → St} (hg : ∀ s, (g s).gwLog = s.gwLog) : LogH (modify g : M PUnit) :=
  fun _ => Hoare.post Hoare.modify' fun _ _ ⟨s1, h1, he⟩ => by subst he; subst h1; exact hg _
theorem setVal' {x : String} {o : Option Val} : LogH (setVal x o) := by
  unfold setVal; exact modifyKeep fun _ => rfl
theorem declare' {x : String} {ty : Option Ty} {v : Val} : LogH (declare x ty v) := by
  unfold declare
  refine bind' get' fun st => ?_
  dsimp only
  split
  · exact bind' (throw' _) fun _ => modifyKeep fun _ => rfl
  · exact modifyKeep fun _ => rfl
theorem newHandle' : LogH newHandle := by
  unfold newHandle
  intro s0
  refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
  subst h1; subst e1
  exact Hoare.bind' (R := fun _ s => s.gwLog = st.gwLog) (Hoare.post Hoare.set' fun _ s hs => by subst hs; rfl)
    fun _ => Hoare.pure' fun _ h => h
theorem moveAll' : ∀ {xs : List String}, LogH (moveAll xs)
  | [] => by rw [moveAll]; exact pure' _
  | _ :: _ => by
      rw [moveAll]
      refine bind' ?_ fun _ => moveAll'
      unfold moveOne
      refine bind' (ofSt (lookup_st _)) fun _ => ?_
      split
      · exact setVal'
      · exact pure' _
theorem checkPos' (t : Ty) (v : Val) : LogH (checkPos t v) := fun s0 =>
  Hoare.conseq (checkPos_sig t v s0) (fun _ h => h) (fun _ _ h => by rw [h]) (fun _ _ h => by rw [h.1])

end LogH

namespace Det

variable {o1 o2 : Oracle}

theorem ofLog {x : M α} (h : LogH x) : Det o1 o2 x x := by
  intro s
  unfold DetAt
  have := h s s rfl
  revert this
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s'⟩ := p
  intro he
  refine ⟨?_, fun _ => rfl⟩
  cases r <;> (have e : s'.gwLog = s.gwLog := he; rw [e]; exact List.suffix_refl _)

theorem pure' (a : α) : Det o1 o2 (pure a : M α) (pure a) := ofLog (LogH.pure' a)
theorem throw' (e : Signal) : Det o1 o2 (throw e : M α) (throw e) := ofLog (LogH.throw' e)
theorem stuck' (m : String) : Det o1 o2 (stuck m : M α) (stuck m) := throw' _
theorem raise' (g : Catalogue) : Det o1 o2 (raise g : M α) (raise g) := throw' _

theorem bind' {x1 x2 : M α} {f1 f2 : α → M β} (hx : Det o1 o2 x1 x2) (hf : ∀ a, Det o1 o2 (f1 a) (f2 a)) :
    Det o1 o2 (x1 >>= f1) (x2 >>= f2) := by
  intro s
  unfold DetAt
  rw [run_bind_eq, run_bind_eq]
  obtain ⟨hm, he⟩ := hx s
  revert hm he
  generalize (ExceptT.run x1).run s = p
  obtain ⟨r, s1⟩ := p
  intro hm he
  cases r with
  | ok a =>
      obtain ⟨hm2, he2⟩ := hf a s1
      refine ⟨hm.trans hm2, fun hag => ?_⟩
      rw [he (hag.suffix hm2)]
      exact he2 hag
  | error e =>
      refine ⟨hm, fun hag => ?_⟩
      rw [he hag]

theorem attempt' {x1 x2 : M α} (h : Det o1 o2 x1 x2) : Det o1 o2 (attempt x1) (attempt x2) := by
  intro s
  rw [DetAt, attempt_run, attempt_run]
  obtain ⟨hm, he⟩ := h s
  exact ⟨hm, fun hag => by rw [he hag]⟩

theorem liftExcept' {r : Except Signal α} : Det o1 o2 (liftExcept r) (liftExcept r) := by
  cases r
  · exact throw' _
  · exact pure' _

theorem get' : Det o1 o2 (get : M St) get := ofLog LogH.get'

/-- A call's frame: entering it (or `StackExhausted`) and leaving it make no gateway call
and depend on the state alone, which both runs share. -/
theorem frameCall' {x1 x2 : M α} (h : Det o1 o2 x1 x2) : Det o1 o2 (frameCall x1) (frameCall x2) := by
  unfold frameCall
  have he : LogH enterFrame := fun s0 =>
    Hoare.enterFrame' (fun _ h _ => by subst h; rfl) (fun _ h _ => by subst h; rfl)
  exact bind' (ofLog he) fun _ => bind' (attempt' h) fun _ =>
    bind' (ofLog (LogH.modifyKeep fun _ => rfl)) fun _ => liftExcept'

theorem getBind {f1 f2 : St → M β} (h : ∀ st, DetAt o1 o2 st (f1 st) (f2 st)) :
    Det o1 o2 (get >>= f1) (get >>= f2) := fun s => h s

theorem forIn' {l : List α} {f1 f2 : α → PUnit → M (ForInStep PUnit)}
    (hf : ∀ a ∈ l, Det o1 o2 (f1 a ⟨⟩) (f2 a ⟨⟩)) : Det o1 o2 (forIn l ⟨⟩ f1) (forIn l ⟨⟩ f2) := by
  induction l with
  | nil => exact pure' _
  | cons a l ih =>
      simp only [List.forIn_cons]
      refine bind' (hf a (List.mem_cons_self ..)) fun r => ?_
      cases r with
      | done b => exact pure' _
      | yield b => exact ih fun a ha => hf a (List.mem_cons_of_mem _ ha)

theorem mapM' {l : List α} {f1 f2 : α → M β} (hf : ∀ a ∈ l, Det o1 o2 (f1 a) (f2 a)) :
    Det o1 o2 (l.mapM f1) (l.mapM f2) := by
  induction l with
  | nil => exact pure' _
  | cons a l ih =>
      simp only [List.mapM_cons]
      exact bind' (hf a (List.mem_cons_self ..)) fun b =>
        bind' (ih fun a ha => hf a (List.mem_cons_of_mem _ ha)) fun bs => pure' _

theorem map' {x1 x2 : M α} {f : α → β} (h : Det o1 o2 x1 x2) : Det o1 o2 (f <$> x1) (f <$> x2) := by
  simp only [← bind_pure_comp]
  exact bind' h fun _ => pure' _

theorem withScope' {x1 x2 : M α} (h : Det o1 o2 x1 x2) : Det o1 o2 (withScope x1) (withScope x2) := by
  unfold withScope
  exact bind' get' fun _ => bind' (attempt' h) fun _ =>
    bind' (ofLog (LogH.modifyKeep fun _ => rfl)) fun _ => liftExcept'

end Det

/-! ## The oracle is read at gateway calls only, after logging the call -/

theorem det_oracle {o1 o2 : Oracle} {st : St} {g : String} {vs : List Val} {K : GwResult → M Val}
    (hK : ∀ r, LogH (K r)) :
    DetAt o1 o2 st
      (set { st with gwCalls := st.gwCalls + 1, gwLog := (g, vs, st.gwCalls) :: st.gwLog } >>= fun _ =>
        K (o1 g vs st.gwCalls))
      (set { st with gwCalls := st.gwCalls + 1, gwLog := (g, vs, st.gwCalls) :: st.gwLog } >>= fun _ =>
        K (o2 g vs st.gwCalls)) := by
  unfold DetAt
  rw [run_bind_eq, run_bind_eq]
  show _ <:+ ((ExceptT.run (K (o1 g vs st.gwCalls))).run _).2.gwLog ∧
    (Agree o1 o2 ((ExceptT.run (K (o1 g vs st.gwCalls))).run _).2.gwLog →
      (ExceptT.run (K (o2 g vs st.gwCalls))).run _ = (ExceptT.run (K (o1 g vs st.gwCalls))).run _)
  obtain ⟨hm, _⟩ := Det.ofLog (o1 := o1) (o2 := o2) (hK (o1 g vs st.gwCalls)) { st with
    gwCalls := st.gwCalls + 1, gwLog := (g, vs, st.gwCalls) :: st.gwLog }
  refine ⟨(List.suffix_cons _ _).trans hm, fun hag => ?_⟩
  have := hag (g, vs, st.gwCalls) (hm.subset (List.mem_cons_self ..))
  simp only at this
  rw [← this]

section detp
variable {p : Program} {o1 o2 : Oracle}

theorem det_findFn (f : String) : Det o1 o2 (findFn ⟨p, o1⟩ f) (findFn ⟨p, o2⟩ f) := by
  have : findFn ⟨p, o2⟩ f = findFn ⟨p, o1⟩ f := rfl
  rw [this]; exact Det.ofLog (LogH.ofSt (findFn_st _ _))

theorem det_checkFx (f : String) (i : Bool) (c : FnPanics) :
    Det o1 o2 (checkFx ⟨p, o1⟩ f i c) (checkFx ⟨p, o2⟩ f i c) := by
  have : checkFx ⟨p, o2⟩ f i c = checkFx ⟨p, o1⟩ f i c := rfl
  rw [this]; exact Det.ofLog (LogH.ofSt (checkFx_st _ _ _ _))

theorem det_gateway (g : String) (vs : List Val) : Det o1 o2 (gatewayStep ⟨p, o1⟩ g vs) (gatewayStep ⟨p, o2⟩ g vs) := by
  unfold gatewayStep
  dsimp only
  cases hg : p.gateways.find? (·.name == g) with
  | none => exact Det.stuck' _
  | some gw =>
      dsimp only
      have rest : Det o1 o2 (do
          forIn vs PUnit.unit fun v _ => do
            checkLive v
            pure (ForInStep.yield PUnit.unit)
          let s ← get
          set { s with gwCalls := s.gwCalls + 1, gwLog := (g, vs, s.gwCalls) :: s.gwLog }
          match o1 g vs s.gwCalls with
            | GwResult.foreignFault => throw Signal.fatal
            | GwResult.newHandle => newHandle
            | GwResult.value v => conform (gw : Gateway).result v
            | GwResult.raise _ => stuck s!"gateway {g} answered a panic (§7)" : M Val) (do
          forIn vs PUnit.unit fun v _ => do
            checkLive v
            pure (ForInStep.yield PUnit.unit)
          let s ← get
          set { s with gwCalls := s.gwCalls + 1, gwLog := (g, vs, s.gwCalls) :: s.gwLog }
          match o2 g vs s.gwCalls with
            | GwResult.foreignFault => throw Signal.fatal
            | GwResult.newHandle => newHandle
            | GwResult.value v => conform (gw : Gateway).result v
            | GwResult.raise _ => stuck s!"gateway {g} answered a panic (§7)" : M Val) := by
        refine Det.bind' (Det.forIn' fun v _ => Det.bind' (Det.ofLog (LogH.ofSt (checkLive_st v)))
          fun _ => Det.pure' _) fun _ => Det.getBind fun st => ?_
        exact det_oracle (K := fun r => match r with
          | GwResult.foreignFault => throw Signal.fatal
          | GwResult.newHandle => newHandle
          | GwResult.value v => conform (gw : Gateway).result v
          | GwResult.raise _ => stuck s!"gateway {g} answered a panic (§7)") fun r => by
            cases r <;> dsimp only <;> first
              | exact LogH.throw' _ | exact LogH.newHandle' | exact LogH.ofSt (conform_st _ _)
      split
      · exact Det.bind' (Det.stuck' _) fun _ => rest
      · exact rest

/-- A release step reads the oracle once, after logging the step (`St.releasing`). -/
theorem det_releaseId (i : HandleId) : Det o1 o2 (releaseId ⟨p, o1⟩ i) (releaseId ⟨p, o2⟩ i) := by
  intro s
  unfold DetAt
  rw [releaseId_run, releaseId_run]
  by_cases hc : s.live.contains i = true
  · simp only [hc, ↓reduceIte]
    refine ⟨?_, fun hag => ?_⟩
    · cases o1 releaseGw [Val.handle i] s.gwCalls <;> exact List.suffix_cons _ _
    · revert hag
      cases h1 : o1 releaseGw [Val.handle i] s.gwCalls <;> intro hag <;>
        have := hag (releaseGw, [.handle i], s.gwCalls) (List.mem_cons_self ..) <;>
        simp only [h1] at this <;> rw [← this]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact ⟨List.suffix_refl _, fun _ => trivial⟩

theorem det_releaseUnwind : ∀ (q : Panic) (hs : List HandleId),
    Det o1 o2 (releaseUnwind (releaseId ⟨p, o1⟩) q hs) (releaseUnwind (releaseId ⟨p, o2⟩) q hs)
  | _, [] => by rw [releaseUnwind, releaseUnwind]; exact Det.pure' _
  | _, _ :: _ => by
      rw [releaseUnwind, releaseUnwind]
      exact Det.bind' (det_releaseId _) fun r => by cases r <;> exact det_releaseUnwind _ _

theorem det_releaseAll : ∀ (hs : List HandleId), Det o1 o2 (releaseAll (releaseId ⟨p, o1⟩) hs) (releaseAll (releaseId ⟨p, o2⟩) hs)
  | [] => by rw [releaseAll, releaseAll]; exact Det.pure' _
  | _ :: _ => by
      rw [releaseAll, releaseAll]
      exact Det.bind' (det_releaseId _) fun r => by
        cases r
        · exact det_releaseAll _
        · exact Det.map' (det_releaseUnwind _ _)

theorem det_withExit (h : String) (r : Except Signal Unit) :
    Det o1 o2 (withExit (releaseId ⟨p, o1⟩) Val.handles h r) (withExit (releaseId ⟨p, o2⟩) Val.handles h r) := by
  unfold withExit withUnwind withNormal
  repeat' (first
    | exact Det.liftExcept'
    | exact Det.throw' _
    | exact Det.ofLog (LogH.ofSt (lookup_st _))
    | exact det_releaseAll _
    | exact det_releaseUnwind _ _
    | refine Det.bind' ?_ (fun _ => ?_)
    | split)

theorem det_releaseUnwindG {st1 st2 : α → M (Option Panic)} (hst : ∀ u, Det o1 o2 (st1 u) (st2 u)) :
    ∀ (q : Panic) (us : List α), Det o1 o2 (releaseUnwind st1 q us) (releaseUnwind st2 q us)
  | _, [] => by rw [releaseUnwind, releaseUnwind]; exact Det.pure' _
  | _, _ :: _ => by
      rw [releaseUnwind, releaseUnwind]
      exact Det.bind' (hst _) fun r => by cases r <;> exact det_releaseUnwindG hst _ _

theorem det_releaseAllG {st1 st2 : α → M (Option Panic)} (hst : ∀ u, Det o1 o2 (st1 u) (st2 u)) :
    ∀ (us : List α), Det o1 o2 (releaseAll st1 us) (releaseAll st2 us)
  | [] => by rw [releaseAll, releaseAll]; exact Det.pure' _
  | _ :: _ => by
      rw [releaseAll, releaseAll]
      exact Det.bind' (hst _) fun r => by
        cases r
        · exact det_releaseAllG hst _
        · exact Det.map' (det_releaseUnwindG hst _ _)

theorem det_mergeAllG {a b : String} {r1 r2 : Val → Val → Val → M Val} {st1 st2 : RelUnit → M (Option Panic)}
    {units : Val → List RelUnit} (hst : ∀ u, Det o1 o2 (st1 u) (st2 u))
    (hr : ∀ k va vb, Det o1 o2 (r1 k va vb) (r2 k va vb)) :
    ∀ es, Det o1 o2 (mergeAll a b r1 st1 units es) (mergeAll a b r2 st2 units es)
  | [] => by rw [mergeAll, mergeAll]; exact Det.pure' _
  | (k, vb) :: es => by
      rw [mergeAll, mergeAll]
      refine Det.bind' ?_ fun _ => det_mergeAllG hst hr es
      unfold mergeOne
      repeat' (first
        | exact Det.pure' _
        | exact Det.throw' _
        | exact Det.stuck' _
        | exact Det.ofLog LogH.setVal'
        | exact Det.ofLog (LogH.ofSt (lookup_st _))
        | exact Det.ofLog (LogH.ofSt (evalPrim_st _ _))
        | exact det_releaseAllG hst _
        | exact hr _ _ _
        | refine Det.bind' ?_ (fun _ => ?_)
        | split)

theorem det_withExitG {st1 st2 : α → M (Option Panic)} (hst : ∀ u, Det o1 o2 (st1 u) (st2 u))
    (units : Val → List α) (h : String) (r : Except Signal Unit) :
    Det o1 o2 (withExit st1 units h r) (withExit st2 units h r) := by
  unfold withExit withUnwind withNormal
  repeat' (first
    | exact Det.liftExcept'
    | exact Det.throw' _
    | exact Det.ofLog (LogH.ofSt (lookup_st _))
    | exact det_releaseAllG hst _
    | exact det_releaseUnwindG hst _ _
    | refine Det.bind' ?_ (fun _ => ?_)
    | split)

theorem det_relStep {c1 c2 : Fn → List Val → M (Option Panic)} (hc : ∀ fn vs, Det o1 o2 (c1 fn vs) (c2 fn vs)) :
    ∀ u, Det o1 o2 (relStepOf ⟨p, o1⟩ c1 u) (relStepOf ⟨p, o2⟩ c2 u)
  | .handle _ => det_releaseId _
  | .call fn vs => hc fn vs

end detp

/-! ## Every computation, at every fuel -/

/-- Close a `Det` goal built from the closure rules (both sides the same program text). -/
macro "detp" : tactic => `(tactic| repeat' (first
  | exact Det.pure' _
  | exact Det.throw' _
  | exact Det.stuck' _
  | exact Det.raise' _
  | exact Det.get'
  | exact Det.ofLog LogH.declare'
  | exact Det.ofLog LogH.setVal'
  | exact Det.ofLog LogH.moveAll'
  | exact Det.ofLog LogH.newHandle'
  | exact Det.liftExcept'
  | exact Det.ofLog (LogH.modifyKeep fun _ => rfl)
  | exact Det.ofLog (LogH.checkPos' _ _)
  | exact Det.ofLog (LogH.ofSt (lookup_st _))
  | exact Det.ofLog (LogH.ofSt (readVar_st _))
  | exact Det.ofLog (LogH.ofSt (conform_st _ _))
  | exact det_findFn _
  | exact Det.ofLog (LogH.ofSt (evalPrim_st _ _))
  | exact Det.ofLog (LogH.ofSt (checkLive_st _))
  | apply Det.attempt'
  | apply Det.withScope'
  | (apply Det.forIn'; intro _ _)
  | (apply Det.mapM'; intro _ _)
  | apply Det.map'
  | refine Det.bind' ?_ (fun _ => ?_)
  | (dsimp only; done)
  | split
  | dsimp only))

structure DetN (p : Program) (o1 o2 : Oracle) (n : Nat) : Prop where
  expr : ∀ e, Det o1 o2 (evalExpr ⟨p, o1⟩ n e) (evalExpr ⟨p, o2⟩ n e)
  args : ∀ as, Det o1 o2 (evalArgs ⟨p, o1⟩ n as) (evalArgs ⟨p, o2⟩ n as)
  fields : ∀ fs, Det o1 o2 (evalFields ⟨p, o1⟩ n fs) (evalFields ⟨p, o2⟩ n fs)
  callArgs : ∀ as, Det o1 o2 (evalCallArgs ⟨p, o1⟩ n as) (evalCallArgs ⟨p, o2⟩ n as)
  call : ∀ fn vs, Det o1 o2 (callFn ⟨p, o1⟩ n fn vs) (callFn ⟨p, o2⟩ n fn vs)
  block : ∀ b, Det o1 o2 (execBlock ⟨p, o1⟩ n b) (execBlock ⟨p, o2⟩ n b)
  loop : ∀ c invs body, Det o1 o2 (execWhile ⟨p, o1⟩ n c invs body) (execWhile ⟨p, o2⟩ n c invs body)
  stmt : ∀ st, Det o1 o2 (execStmt ⟨p, o1⟩ n st) (execStmt ⟨p, o2⟩ n st)
  rel : ∀ fn vs, Det o1 o2 (callRelease ⟨p, o1⟩ n fn vs) (callRelease ⟨p, o2⟩ n fn vs)

theorem detN_zero (p : Program) (o1 o2 : Oracle) : DetN p o1 o2 0 where
  expr _ := by unfold evalExpr; exact Det.throw' _
  args _ := by unfold evalArgs; exact Det.throw' _
  fields _ := by unfold evalFields; exact Det.throw' _
  callArgs _ := by unfold evalCallArgs; exact Det.throw' _
  call _ _ := by unfold callFn; exact Det.throw' _
  block _ := by unfold execBlock; exact Det.throw' _
  loop _ _ _ := by unfold execWhile; exact Det.throw' _
  stmt _ := by unfold execStmt; exact Det.throw' _
  rel _ _ := by unfold callRelease; exact Det.throw' _

section succ
variable {p : Program} {o1 o2 : Oracle} {n : Nat} (ih : DetN p o1 o2 n)
include ih

theorem det_checkModes {fn : Fn} {args : List Arg} : Det o1 o2 (checkModes fn args) (checkModes fn args) := by
  unfold checkModes; detp

theorem det_bindParams {fn : Fn} {vs : List Val} : Det o1 o2 (bindParams fn vs) (bindParams fn vs) := by
  unfold bindParams; detp

omit ih in
theorem det_bindRelease {fn : Fn} {vs : List Val} : Det o1 o2 (bindRelease fn vs) (bindRelease fn vs) := by
  unfold bindRelease; detp

attribute [local irreducible] withScope declare setVal attempt liftExcept lookup readVar releaseId
  checkPos checkModes evalExpr evalArgs evalFields evalCallArgs callFn execBlock execWhile execStmt
  gatewayStep stuck raise findFn bindParams newHandle evalPrim checkLive releaseAll releaseUnwind withExit
  moveAll callRelease bindRelease liveOwnedUnits frameCall

macro "detih" : tactic => `(tactic| first
  | exact ih.expr _ | exact ih.args _ | exact ih.fields _ | exact ih.callArgs _ | exact ih.call _ _
  | exact ih.block _ | exact ih.loop _ _ _ | exact ih.stmt _ | exact det_gateway _ _
  | exact det_withExit _ _ | exact det_releaseAll _ | exact det_checkFx _ _ _
  | exact det_bindParams ih | exact det_checkModes ih)

theorem det_inner (fn : Fn) (vs : List Val) :
    Det o1 o2 (callInner ⟨p, o1⟩ n fn vs) (callInner ⟨p, o2⟩ n fn vs) := by
  have hend : ∀ res, Det o1 o2 (endPhase ⟨p, o1⟩ n fn res) (endPhase ⟨p, o2⟩ n fn res) := fun res => by
    unfold endPhase
    detp
    all_goals detih
  unfold callInner
  refine Det.bind' (det_bindParams ih) fun _ => ?_
  refine Det.bind' (Det.forIn' fun c _ => Det.bind' (ih.expr c) fun v => ?_) fun _ => ?_
  · split <;> detp
  refine Det.bind' (Det.attempt' (ih.block _)) fun r => ?_
  dsimp only
  split
  · split
    · rw [pure_bind, pure_bind]; exact hend none
    · exact Det.bind' (Det.stuck' _) fun _ => hend _
  · split
    · refine Det.bind' (Det.ofLog (LogH.ofSt (conform_st _ _))) fun _ =>
        Det.bind' (Det.ofLog (LogH.checkPos' _ _)) fun _ => ?_
      rw [pure_bind, pure_bind]; exact hend (some _)
    · exact Det.bind' (Det.stuck' _) fun _ => hend _
  · exact Det.bind' (Det.stuck' _) fun _ => hend _
  · exact Det.bind' (Det.stuck' _) fun _ => hend _
  · exact Det.bind' (Det.throw' _) fun _ => hend _

theorem det_call_succ (fn : Fn) (vs : List Val) :
    Det o1 o2 (callFn ⟨p, o1⟩ (n + 1) fn vs) (callFn ⟨p, o2⟩ (n + 1) fn vs) := by
  rw [callFn_eq, callFn_eq]
  have hst := det_relStep (p := p) (o1 := o1) (o2 := o2) ih.rel
  -- the unwind of the `mutable` parameters on a panic (#811)
  have hi : Det o1 o2 (unwindMut ⟨p, o1⟩ (callRelease ⟨p, o1⟩ n) fn vs (callInner ⟨p, o1⟩ n fn vs))
      (unwindMut ⟨p, o2⟩ (callRelease ⟨p, o2⟩ n) fn vs (callInner ⟨p, o2⟩ n fn vs)) := by
    unfold unwindMut
    split
    · refine Det.bind' (Det.attempt' (det_inner ih fn vs)) fun r => ?_
      cases r with
      | ok a => exact Det.pure' _
      | error e =>
        cases e with
        | panic q =>
          exact Det.bind' (Det.ofLog (LogH.ofSt (lentUnits_st _ _))) fun _ =>
            Det.bind' (det_releaseUnwindG hst _ _) fun _ => Det.throw' _
        | _ => exact Det.throw' _
    · exact det_inner ih fn vs
  -- `StackExhausted` releases the lent argument units (#811)
  have hsm : Det o1 o2 (stackMut ⟨p, o1⟩ (callRelease ⟨p, o1⟩ n) fn vs)
      (stackMut ⟨p, o2⟩ (callRelease ⟨p, o2⟩ n) fn vs) := by
    unfold stackMut
    split
    · refine Det.bind' (Det.ofLog (LogH.ofSt (fun _ => rfl))) fun st => ?_
      split
      · exact Det.bind' (det_releaseUnwindG hst _ _) fun _ => Det.throw' _
      · exact Det.pure' _
    · exact Det.pure' _
  split
  · exact Det.bind' (Det.stuck' _) fun _ => Det.bind' hsm fun _ => Det.frameCall' hi
  · exact Det.bind' hsm fun _ => Det.frameCall' hi

theorem det_loop_succ (c : Expr) (invs : List Expr) (body : List Stmt) :
    Det o1 o2 (execWhile ⟨p, o1⟩ (n + 1) c invs body) (execWhile ⟨p, o2⟩ (n + 1) c invs body) := by
  rw [execWhile, execWhile]; detp; all_goals detih

set_option maxHeartbeats 6000000 in
theorem det_stmt_succ (st : Stmt) : Det o1 o2 (execStmt ⟨p, o1⟩ (n + 1) st) (execStmt ⟨p, o2⟩ (n + 1) st) := by
  cases st
  case «with» h t e body =>
    rw [execStmt, execStmt]
    exact Det.bind' (ih.expr e) fun _ => Det.bind' (Det.ofLog (LogH.ofSt (conform_st _ _))) fun _ =>
      Det.bind' (Det.ofLog LogH.moveAll') fun _ => Det.withScope' (Det.bind' (Det.ofLog LogH.declare') fun _ =>
        Det.bind' (Det.attempt' (ih.block _)) fun r => det_withExitG (det_relStep ih.rel) _ _ r)
  case «try» body hs =>
    rw [execStmt, execStmt]
    refine Det.bind' (Det.attempt' (Det.withScope' (ih.block body))) fun result => ?_
    cases result with
    | ok _ => exact Det.pure' _
    | error e =>
        cases e with
        | panic q =>
            dsimp only
            split
            · exact Det.withScope' (Det.bind' (Det.ofLog LogH.declare') fun _ => ih.block _)
            · exact Det.throw' _
        | _ => exact Det.throw' _
  case release h =>
    rw [execStmt, execStmt]; detp
    all_goals first | exact det_releaseAllG (det_relStep ih.rel) _ | detih
  case mapRelease m k =>
    rw [execStmt, execStmt]; detp
    all_goals first | exact det_releaseAllG (det_relStep ih.rel) _ | detih
  case mapClear m =>
    rw [execStmt, execStmt]; detp
    all_goals first | exact det_releaseAllG (det_relStep ih.rel) _ | detih
  case mapPut m k x =>
    rw [execStmt, execStmt]; detp
    all_goals first | exact det_releaseAllG (det_relStep ih.rel) _ | detih
  case mapMerge a b f =>
    rw [execStmt, execStmt]; detp
    all_goals try detih
    all_goals exact det_mergeAllG (det_relStep ih.rel) (fun _ _ _ => Det.bind' (ih.call _ _) fun _ => by detp) _
  case withMatch src x success error failure =>
    rw [execStmt, execStmt]; detp
    all_goals first
      | exact Det.withScope' (Det.bind' (Det.ofLog LogH.declare') fun _ =>
          Det.bind' (Det.attempt' (ih.block _)) fun r => det_withExitG (det_relStep ih.rel) _ _ r)
      | exact det_withExitG (det_relStep ih.rel) _ _ _
      | detih
  case mapTake x m k body =>
    rw [execStmt, execStmt]; detp
    all_goals first
      | exact Det.withScope' (Det.bind' (Det.ofLog LogH.declare') fun _ =>
          Det.bind' (Det.attempt' (ih.block _)) fun r => det_withExitG (det_relStep ih.rel) _ _ r)
      | exact det_withExitG (det_relStep ih.rel) _ _ _
      | detih
  all_goals (rw [execStmt, execStmt]; detp; all_goals detih)

set_option maxHeartbeats 2000000 in
theorem det_expr_succ (e : Expr) : Det o1 o2 (evalExpr ⟨p, o1⟩ (n + 1) e) (evalExpr ⟨p, o2⟩ (n + 1) e) := by
  cases e
  case prim op args =>
    unfold evalExpr
    try dsimp only
    detp
    all_goals detih
  all_goals (rw [evalExpr, evalExpr]; detp; all_goals detih)

theorem det_rel_succ (fn : Fn) (vs : List Val) :
    Det o1 o2 (callRelease ⟨p, o1⟩ (n + 1) fn vs) (callRelease ⟨p, o2⟩ (n + 1) fn vs) := by
  have hst := det_relStep (p := p) (o1 := o1) (o2 := o2) ih.rel
  rw [callRelease, callRelease]
  split
  all_goals first
    | refine Det.bind' (Det.stuck' _) fun _ => ?_
    | skip
  all_goals
    refine Det.bind' Det.get' fun st => ?_
    split
    · exact Det.map' (det_releaseUnwindG hst _ _)
    refine Det.frameCall' (Det.bind' det_bindRelease fun _ => Det.bind' (Det.attempt' (ih.block _)) fun r => ?_)
    cases r with
    | ok u =>
      refine Det.bind' (Det.forIn' fun q _ => ?_) fun _ => Det.pure' _
      refine Det.bind' (Det.ofLog (LogH.ofSt (lookup_st _))) fun b => ?_
      split
      · exact Det.bind' (Det.stuck' _) fun _ => Det.pure' _
      · exact Det.pure' _
    | error e =>
      cases e with
      | panic q =>
        exact Det.bind' (Det.ofLog (LogH.ofSt (liveOwnedUnits_st _ _))) fun _ => Det.map' (det_releaseUnwindG hst _ _)
      | _ => first | exact Det.stuck' _ | exact Det.throw' _

theorem detN_succ : DetN p o1 o2 (n + 1) where
  expr e := det_expr_succ ih e
  args as := by
    cases as with
    | nil => rw [evalArgs, evalArgs]; exact Det.pure' _; all_goals exact Nat.succ_ne_zero _
    | cons a as => rw [evalArgs, evalArgs]; exact Det.bind' (ih.expr a) fun _ => Det.bind' (ih.args as) fun _ => Det.pure' _
  fields fs := by
    cases fs with
    | nil => rw [evalFields, evalFields]; exact Det.pure' _; all_goals exact Nat.succ_ne_zero _
    | cons q fs => rw [evalFields, evalFields]; exact Det.bind' (ih.expr _) fun _ => Det.bind' (ih.fields fs) fun _ => Det.pure' _
  callArgs as := by
    cases as with
    | nil => rw [evalCallArgs, evalCallArgs]; exact Det.pure' _; all_goals exact Nat.succ_ne_zero _
    | cons a as =>
        cases a with
        | value e =>
            simp only [evalCallArgs]
            exact Det.bind' (ih.expr _) fun _ => Det.bind' (ih.callArgs as) fun _ => Det.pure' _
        | loan x =>
            simp only [evalCallArgs]
            exact Det.bind' (Det.ofLog (LogH.ofSt (readVar_st _))) fun _ => Det.bind' (ih.callArgs as) fun _ => Det.pure' _
  call fn vs := det_call_succ ih fn vs
  block b := by
    cases b with
    | nil => rw [execBlock, execBlock]; exact Det.pure' _; all_goals exact Nat.succ_ne_zero _
    | cons s ss => rw [execBlock, execBlock]; exact Det.bind' (ih.stmt s) fun _ => ih.block ss
  loop c invs body := det_loop_succ ih c invs body
  stmt st := det_stmt_succ ih st
  rel fn vs := det_rel_succ ih fn vs

end succ

theorem detN (p : Program) (o1 o2 : Oracle) : ∀ n, DetN p o1 o2 n
  | 0 => detN_zero p o1 o2
  | n + 1 => detN_succ (detN p o1 o2 n)

/-! ## Theorem T3 -/

/-- **T3 (determinism).** The outcome of a run depends on the oracle only through the answers to the
gateway calls the run actually makes: if a second oracle gives the same answer as the first to
every call in the run's gateway log (name, arguments, call number), the run under the second oracle
is the same run — the same outcome and the same final state. Both runs have the same stack headroom
`stack`, which, like the oracle, is an input of the run (R-15-CAT-4: `StackExhausted` may occur at any
call). No premise on the program is needed. -/
theorem t3 (p : Program) (args : List Val) (o1 o2 : Oracle) (fuel stack : Nat)
    (hag : Agree o1 o2 (run p args o1 fuel stack).final.gwLog) : run p args o2 fuel stack = run p args o1 fuel stack := by
  have hD : Det o1 o2 (do callFn ⟨p, o1⟩ fuel (← findFn ⟨p, o1⟩ p.main) args : M (Option Val × List Val))
      (do callFn ⟨p, o2⟩ fuel (← findFn ⟨p, o2⟩ p.main) args) :=
    Det.bind' (det_findFn _) fun fn => (detN p o1 o2 fuel).call fn args
  have h := (hD { stack := stack }).2 hag
  unfold run
  simp only []
  rw [h]

/-- A run that calls no gateway does not depend on the oracle. -/
theorem t3_noGateway (p : Program) (args : List Val) (o1 o2 : Oracle) (fuel stack : Nat)
    (h : (run p args o1 fuel stack).final.gwLog = []) : run p args o2 fuel stack = run p args o1 fuel stack :=
  t3 p args o1 o2 fuel stack (by rw [h]; intro q hq; cases hq)

/-! ## The random suite's checks, as consequences

`Gen.lean` checks `Run.notStuck` (T1), `Run.allReleased` (T2) and that a second run with the same
oracle has the same outcome (T3) on every accepted run. Each is implied by the theorems, for an
oracle `OracleTyped` for the program. -/

theorem t1_check (p : Program) (oracle : Oracle) (fuel stack : Nat) (hacc : accepts p = true)
    (ho : OracleTyped ⟨p, oracle⟩) (hmain : ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.params = []) :
    (run p [] oracle fuel stack).notStuck = true :=
  (t1 p oracle fuel stack hacc ho hmain).1

theorem t2_check (p : Program) (oracle : Oracle) (fuel stack : Nat) (hacc : accepts p = true)
    (ho : OracleTyped ⟨p, oracle⟩) (hmain : ∀ fn, p.fns.find? (·.name == p.main) = some fn → fn.params = []) :
    (run p [] oracle fuel stack).allReleased = true := by
  have h := t2 p oracle fuel stack hacc ho hmain
  unfold Run.allReleased
  revert h
  cases (run p [] oracle fuel stack).outcome with
  | returned v => intro h; simp [(h trivial).1]
  | panicked q => intro h; simp [(h trivial).1]
  | foreignFault => intro _; rfl
  | stuck m => intro _; rfl
  | outOfFuel => intro _; rfl

theorem t3_check (p : Program) (args : List Val) (oracle : Oracle) (fuel stack : Nat) :
    (run p args oracle fuel stack).outcome = (run p args oracle fuel stack).outcome :=
  congrArg Run.outcome (t3 p args oracle oracle fuel stack fun _ _ => rfl)

end Core
