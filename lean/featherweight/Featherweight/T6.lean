/-
Featherweight Brava — theorem T6 (compile time equals run time).

A package constant is folded by the compiler: its initialiser is evaluated once,
at compile time, by the same core evaluation that would run it at run time
(spec §12.9.2, rationale 27 §8). The compiler's evaluation is `evalExpr` from the
empty state — no bindings, no handles, no gateway calls so far — under the oracle
`noGateways`, which answers every gateway call with `ForeignFault`: a constant
initialiser has no gateway to call.

T6 (`Core.t6`): if that evaluation ends with a value or a panic, then the same
expression, evaluated at run time — in any state (any bindings, any owner table,
any number of gateway calls made), under any oracle, with at least as much fuel —
ends with the same value or the same panic, and changes nothing. So folding the
constant is invisible.

The proof is a relational fuel induction over `Rel.lean`'s `Sim`: the compiler's
run (fuel `n`, empty owner table) and the run-time run (fuel `m ≥ n`) agree on the
bindings and on every result. A compile-time run never touches the owner table
(it is empty, so every release and every use of a handle is stuck) and never
completes a gateway call (it ends in `ForeignFault`), so on every completion that
is a value or a Brava signal the run-time run has made the same steps.
-/
import Featherweight.Rel
import Featherweight.CallDefs
import Featherweight.ExprSound

namespace Core

/-- Completions the compiler can fold: a value, or a Brava signal. A stuck state,
fuel exhaustion and `ForeignFault` (a gateway call) are not folded. -/
def Signal.folds : Signal → Prop
  | .panic .. | .ret _ | .exit | .next => True
  | .fatal | .stuck _ | .fuel => False

/-- The compiler's state `s0` (empty owner table) and a run-time state `s`: the same
bindings, and otherwise `b`'s owner table and gateway count, which the run never
changes. -/
def S6 (b : St) (s0 s : St) : Prop := s0.live = [] ∧ s = { b with env := s0.env, stack := s0.stack }

def K6 (b : St) : RelK := ⟨Signal.folds, S6 b, fun e e' _ _ => e = e'⟩

def Sim6 (x y : M α) : Prop := ∀ b, Sim (K6 b) (fun a a' : α => a = a') x y

theorem resR_eq {r r' : Except Signal α}
    (h : ResR (fun a b : α => a = b) (fun e e' : Signal => e = e') r r') : r = r' := by
  cases r <;> cases r' <;> simp only [ResR] at h <;> first | exact h.elim | rw [h]

theorem resR_refl (r : Except Signal α) : ResR (fun a b : α => a = b) (fun e e' : Signal => e = e') r r := by
  cases r <;> rfl

namespace Bad

variable {G : Signal → Prop}

theorem throw' {e : Signal} (h : ¬ G e) : Bad G (throw e : M α) := fun _ => h

theorem bindL {x : M α} {f : α → M β} (hx : Bad G x) : Bad G (x >>= f) := by
  intro s
  rw [run_bind_eq]
  have h := hx s
  revert h
  generalize (ExceptT.run x).run s = p
  obtain ⟨r, s1⟩ := p
  cases r with
  | ok a => intro h; exact (h trivial).elim
  | error e => exact id

theorem modifyBind {g : St → St} {f : PUnit → M β} (hf : ∀ a, Bad G (f a)) :
    Bad G (modify g >>= f) := by
  intro s
  rw [run_bind_eq]
  exact hf _ _

theorem pureBind {a : α} {f : α → M β} (hf : Bad G (f a)) : Bad G (pure a >>= f) := by
  rw [pure_bind]; exact hf

theorem liftExcept' {e : Signal} (h : ¬ G e) : Bad G (liftExcept (.error e) : M α) := fun _ => h

end Bad

namespace Sim6

theorem pure' (a : α) : Sim6 (pure a : M α) (pure a) := fun _ => Sim.pure' rfl
theorem throw' (e : Signal) : Sim6 (throw e : M α) (throw e) := fun _ => Sim.throw' fun _ _ _ _ => rfl
theorem stuck' (m : String) : Sim6 (stuck m : M α) (stuck m) := throw' _
theorem raise' (g : Catalogue) : Sim6 (raise g : M α) (raise g) := throw' _

theorem bind' {x y : M α} {f g : α → M β} (hx : Sim6 x y) (hf : ∀ a, Sim6 (f a) (g a)) :
    Sim6 (x >>= f) (y >>= g) := fun b => Sim.bind' (hx b) fun a _ h => h ▸ hf a b

theorem ofIs {x : M α} (hx : Const.Is x) : Sim6 x x := fun _ => Sim.ofIs hx fun r _ _ _ _ => resR_refl r

/-- The compiler's run never ends well (from an empty owner table). -/
theorem ofBad {x y : M α} (h : ∀ s0 : St, s0.live = [] → ¬ GoodR Signal.folds ((ExceptT.run x).run s0).1) :
    Sim6 x y := fun _ s0 _ hs hg => (h s0 hs.1 hg).elim

theorem map' {x y : M α} {f : α → β} (hx : Sim6 x y) : Sim6 (f <$> x) (f <$> y) := by
  simp only [← bind_pure_comp]
  exact bind' hx fun _ => pure' _

theorem forIn' {l : List α} {f g : α → PUnit → M (ForInStep PUnit)}
    (hf : ∀ a ∈ l, Sim6 (f a ⟨⟩) (g a ⟨⟩)) : Sim6 (forIn l ⟨⟩ f) (forIn l ⟨⟩ g) :=
  fun b => Sim.forIn' fun a ha => hf a ha b

theorem mapM' {l : List α} {f g : α → M β} (hf : ∀ a ∈ l, Sim6 (f a) (g a)) :
    Sim6 (l.mapM f) (l.mapM g) := fun b => Sim.mapM' fun a ha => hf a ha b

theorem modify'' {f : St → St} (h : ∀ b s0, s0.live = [] → S6 b (f s0) (f { b with env := s0.env, stack := s0.stack })) :
    Sim6 (modify f : M PUnit) (modify f) := by
  intro b
  refine Sim.mono (Sim.modify' ?_) fun _ _ _ => rfl
  intro s0 s ⟨hl, hs⟩
  subst hs
  exact h b s0 hl

theorem getBind {f g : St → M α}
    (h : ∀ b s0 : St, s0.live = [] → Sim6 (f s0) (g { b with env := s0.env, stack := s0.stack })) :
    Sim6 (get >>= f) (get >>= g) := by
  intro b
  refine Sim.getBind fun s0 s ⟨hl, hs⟩ => ?_
  subst hs
  exact h b s0 hl b s0 _ ⟨hl, rfl⟩

theorem liftExcept' (r : Except Signal α) : Sim6 (liftExcept r) (liftExcept r) :=
  fun _ => Sim.liftExcept' fun _ _ _ _ => resR_refl r

theorem attemptBind {x y : M α} {f g : Except Signal α → M β} (hx : Sim6 x y)
    (hf : ∀ r, Sim6 (f r) (g r)) (hbad : ∀ e, ¬ Signal.folds e → Bad Signal.folds (f (.error e))) :
    Sim6 (attempt x >>= f) (attempt y >>= g) := fun b =>
  Sim.attemptBind (hx b) (fun r r' _ => .inr fun s0 s hs h => resR_eq h ▸ hf r b s0 s hs) hbad

/-- A call's frame: both runs have the same headroom, so both raise `StackExhausted`, or both
run the callee from an empty frame with one call less and restore the caller's. -/
theorem frameCall' {x y : M α} (hX : Sim6 x y) : Sim6 (frameCall x) (frameCall y) := by
  intro b s0 s ⟨hl, hs⟩
  subst hs
  unfold SimAt
  rw [frameCall_run, frameCall_run]
  by_cases hk : s0.stack = 0
  · simp only [hk, ↓reduceIte]
    intro _
    exact ⟨rfl, hl, by rw [hk]⟩
  · simp only [hk, ↓reduceIte]
    have key := hX b { s0 with env := [], stack := s0.stack - 1 }
      { b with env := [], stack := s0.stack - 1 } ⟨hl, rfl⟩
    unfold SimAt at key
    revert key
    generalize (ExceptT.run x).run { s0 with env := [], stack := s0.stack - 1 } = p
    generalize (ExceptT.run y).run { b with env := [], stack := s0.stack - 1 } = q
    obtain ⟨r0, t0⟩ := p
    obtain ⟨r, t⟩ := q
    intro key hg
    obtain ⟨hr, hl', ht⟩ := key hg
    subst ht
    exact ⟨hr, hl', rfl⟩

/-! ### The state operations -/

theorem lookup' (x : String) : Sim6 (lookup x) (lookup x) := by
  unfold lookup
  refine getBind fun b s0 hl => ?_
  dsimp only
  exact ofIs (by constp)

theorem readVar' (x : String) : Sim6 (readVar x) (readVar x) := by
  unfold readVar
  exact bind' (lookup' x) fun _ => ofIs (by constp)

theorem setVal' (x : String) (v : Option Val) : Sim6 (setVal x v) (setVal x v) := by
  unfold setVal
  exact modify'' fun _ _ hl => ⟨hl, rfl⟩

theorem declare' (x : String) (ty : Option Ty) (v : Val) : Sim6 (declare x ty v) (declare x ty v) := by
  unfold declare
  refine getBind fun b s0 hl => ?_
  dsimp only
  split
  · exact bind' (stuck' _) fun _ => modify'' fun _ _ hl => ⟨hl, rfl⟩
  · exact modify'' fun _ _ hl => ⟨hl, rfl⟩

theorem moveAll' : ∀ (xs : List String), Sim6 (moveAll xs) (moveAll xs)
  | [] => by rw [moveAll]; exact pure' _
  | _ :: _ => by
      rw [moveAll]
      refine bind' ?_ fun _ => moveAll' _
      unfold moveOne
      refine bind' (lookup' _) fun _ => ?_
      split
      · exact setVal' _ _
      · exact pure' _

theorem checkLive' (v : Val) : Sim6 (checkLive v) (checkLive v) := by
  unfold checkLive
  split
  · refine ofBad fun s0 hl => ?_
    rw [run_bind_eq]
    show ¬ GoodR Signal.folds ((ExceptT.run (_ : M PUnit)).run s0).1
    simp only [hl, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    exact id
  · exact pure' _

theorem checkPos' : (t : Ty) → (v : Val) → Sim6 (checkPos t v) (checkPos t v)
  | t, v => by
    unfold checkPos
    split
    · exact bind' (lookup' _) fun _ => ofIs (by constp)
    · exact checkPos' _ _
    · exact pure' _

theorem conform' (t : Ty) (v : Val) : Sim6 (conform t v) (conform t v) := ofIs (conform_const t v)
theorem evalPrim' (op : Prim) (vs : List Val) : Sim6 (evalPrim op vs) (evalPrim op vs) :=
  ofIs (evalPrim_const op vs)
theorem checkModes' (fn : Fn) (args : List Arg) : Sim6 (checkModes fn args) (checkModes fn args) :=
  ofIs (checkModes_const fn args)

theorem withScope' {x y : M α} (h : Sim6 x y) : Sim6 (withScope x) (withScope y) := by
  unfold withScope
  refine getBind fun b s0 hl => ?_
  dsimp only
  refine attemptBind h (fun r => ?_) (fun e he => Bad.modifyBind fun _ => Bad.liftExcept' he)
  exact bind' (modify'' fun _ _ hl => ⟨hl, rfl⟩) fun _ => liftExcept' r

theorem bindParams' (fn : Fn) (vs : List Val) : Sim6 (bindParams fn vs) (bindParams fn vs) := by
  unfold bindParams
  refine bind' (forIn' fun _ _ => ?_) fun _ => pure' _
  exact bind' (conform' _ _) fun _ => bind' (checkPos' _ _) fun _ => bind' (declare' _ _ _) fun _ =>
    bind' (declare' _ _ _) fun _ => pure' _

theorem bindRelease' (fn : Fn) (vs : List Val) : Sim6 (bindRelease fn vs) (bindRelease fn vs) := by
  unfold bindRelease
  refine bind' (forIn' fun _ _ => ?_) fun _ => pure' _
  exact bind' (declare' _ _ _) fun _ => pure' _

theorem lentUnits' (prog : Program) (ps : List (Param × Val)) : Sim6 (lentUnits prog ps) (lentUnits prog ps) := by
  unfold lentUnits
  exact getBind fun _ _ _ => pure' _

theorem liveOwnedUnits' (prog : Program) : ∀ qs, Sim6 (liveOwnedUnits prog qs) (liveOwnedUnits prog qs)
  | [] => by rw [liveOwnedUnits]; exact pure' _
  | _ :: qs => by
      rw [liveOwnedUnits]
      exact bind' (lookup' _) fun _ => bind' (liveOwnedUnits' prog qs) fun _ => pure' _

theorem releaseUnwindG {st1 st2 : α → M (Option Panic)} (hst : ∀ u, Sim6 (st1 u) (st2 u)) :
    ∀ (q : Panic) (us : List α), Sim6 (releaseUnwind st1 q us) (releaseUnwind st2 q us)
  | _, [] => by rw [releaseUnwind, releaseUnwind]; exact pure' _
  | _, _ :: _ => by
      rw [releaseUnwind, releaseUnwind]
      exact bind' (hst _) fun r => by cases r <;> exact releaseUnwindG hst _ _

theorem releaseAllG {st1 st2 : α → M (Option Panic)} (hst : ∀ u, Sim6 (st1 u) (st2 u)) :
    ∀ (us : List α), Sim6 (releaseAll st1 us) (releaseAll st2 us)
  | [] => by rw [releaseAll, releaseAll]; exact pure' _
  | _ :: _ => by
      rw [releaseAll, releaseAll]
      exact bind' (hst _) fun r => by
        cases r
        · exact releaseAllG hst _
        · exact map' (releaseUnwindG hst _ _)

theorem mergeAllG {a b : String} {r1 r2 : Val → Val → Val → M Val} {st1 st2 : RelUnit → M (Option Panic)}
    {units : Val → List RelUnit} (hst : ∀ u, Sim6 (st1 u) (st2 u)) (hr : ∀ k va vb, Sim6 (r1 k va vb) (r2 k va vb)) :
    ∀ es, Sim6 (mergeAll a b r1 st1 units es) (mergeAll a b r2 st2 units es)
  | [] => by rw [mergeAll, mergeAll]; exact pure' _
  | (k, vb) :: es => by
      rw [mergeAll, mergeAll]
      refine bind' ?_ fun _ => mergeAllG hst hr es
      unfold mergeOne
      repeat' (first
        | exact pure' _
        | exact throw' _
        | exact stuck' _
        | exact setVal' _ _
        | exact lookup' _
        | exact evalPrim' _ _
        | exact releaseAllG hst _
        | exact hr _ _ _
        | refine bind' ?_ (fun _ => ?_)
        | split)

theorem withExitG {st1 st2 : α → M (Option Panic)} (hst : ∀ u, Sim6 (st1 u) (st2 u))
    (units : Val → List α) (h : String) (r : Except Signal Unit) :
    Sim6 (withExit st1 units h r) (withExit st2 units h r) := by
  unfold withExit withUnwind withNormal
  repeat' (first
    | exact liftExcept' _
    | exact throw' _
    | exact lookup' _
    | exact releaseAllG hst _
    | exact releaseUnwindG hst _ _
    | refine bind' ?_ (fun _ => ?_)
    | split)

end Sim6

section prog
variable {p : Program} {o : Oracle}

theorem Sim6.findFn' (f : String) : Sim6 (findFn ⟨p, noGateways⟩ f) (findFn ⟨p, o⟩ f) :=
  have : findFn ⟨p, o⟩ f = findFn ⟨p, noGateways⟩ f := rfl
  this ▸ Sim6.ofIs (findFn_const _ f)

theorem Sim6.checkFx' (f : String) (i : Bool) (c : FnPanics) :
    Sim6 (checkFx ⟨p, noGateways⟩ f i c) (checkFx ⟨p, o⟩ f i c) :=
  have : checkFx ⟨p, o⟩ f i c = checkFx ⟨p, noGateways⟩ f i c := rfl
  this ▸ Sim6.ofIs (checkFx_const _ f i c)

/-- Every way through a compile-time gateway step is stuck or ends in `ForeignFault`. -/
theorem gateway_bad (g : String) (vs : List Val) (s0 : St) (hl : s0.live = []) :
    ¬ GoodR Signal.folds ((ExceptT.run (gatewayStep ⟨p, noGateways⟩ g vs)).run s0).1 := by
  have hcl : ∀ v, Hoare (fun s => s.live = []) (checkLive v) (fun _ s => s.live = [])
      (fun e _ => ¬ Signal.folds e) := by
    intro v
    unfold checkLive
    split
    · refine Hoare.bind' Hoare.get' fun st => Hoare.intro fun s1 ⟨h1, e1⟩ => ?_
      subst e1
      simp only [h1, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
      exact Hoare.stuck' fun _ _ => id
    · exact Hoare.pure' fun _ h => h
  have H : Hoare (fun s => s.live = []) (gatewayStep ⟨p, noGateways⟩ g vs) (fun _ _ => False)
      (fun e _ => ¬ Signal.folds e) := by
    unfold gatewayStep
    dsimp only
    cases hg : p.gateways.find? (·.name == g) with
    | none => exact Hoare.stuck' fun _ _ => id
    | some gw =>
        dsimp only
        have rest : Hoare (fun s => s.live = []) (do
            forIn vs PUnit.unit fun v _ => do
              checkLive v
              pure (ForInStep.yield PUnit.unit)
            let s ← get
            set { s with gwCalls := s.gwCalls + 1, gwLog := (g, vs, s.gwCalls) :: s.gwLog }
            match noGateways g vs s.gwCalls with
              | GwResult.foreignFault => throw Signal.fatal
              | GwResult.newHandle => newHandle
              | GwResult.value v => conform (gw : Gateway).result v
              | GwResult.raise _ => stuck s!"gateway {g} answered a panic (§7)" : M Val)
            (fun _ _ => False) (fun e _ => ¬ Signal.folds e) := by
          refine Hoare.bind' (Hoare.forIn' fun v _ => Hoare.bind' (hcl v) fun _ => Hoare.pure' fun _ h => h)
            fun _ => Hoare.bind' Hoare.get' fun st => Hoare.bind' Hoare.set' fun _ => ?_
          exact Hoare.throw' fun _ _ => id
        split
        · exact Hoare.bind' (R := fun _ _ => False) (Hoare.stuck' fun _ _ => id) fun _ _ h => h.elim
        · exact rest
  have := H s0 hl
  revert this
  generalize (ExceptT.run (gatewayStep ⟨p, noGateways⟩ g vs)).run s0 = q
  obtain ⟨r, s1⟩ := q
  cases r
  · exact id
  · exact fun h => h.elim

theorem Sim6.gateway' (g : String) (vs : List Val) :
    Sim6 (gatewayStep ⟨p, noGateways⟩ g vs) (gatewayStep ⟨p, o⟩ g vs) :=
  Sim6.ofBad fun s0 hl => gateway_bad g vs s0 hl

/-- A compile-time release is stuck: the compiler's owner table is empty. -/
theorem Sim6.releaseId' (h : HandleId) : Sim6 (releaseId ⟨p, noGateways⟩ h) (releaseId ⟨p, o⟩ h) := by
  refine Sim6.ofBad fun s0 hl => ?_
  rw [releaseId_run]
  simp only [hl, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  exact id

theorem Sim6.releaseUnwind' : ∀ (q : Panic) (hs : List HandleId),
    Sim6 (releaseUnwind (releaseId ⟨p, noGateways⟩) q hs) (releaseUnwind (releaseId ⟨p, o⟩) q hs)
  | _, [] => by rw [releaseUnwind, releaseUnwind]; exact Sim6.pure' _
  | _, _ :: _ => by
      rw [releaseUnwind, releaseUnwind]
      exact Sim6.bind' (Sim6.releaseId' _) fun r => by cases r <;> exact Sim6.releaseUnwind' _ _

theorem Sim6.releaseAll' : ∀ (hs : List HandleId),
    Sim6 (releaseAll (releaseId ⟨p, noGateways⟩) hs) (releaseAll (releaseId ⟨p, o⟩) hs)
  | [] => by rw [releaseAll, releaseAll]; exact Sim6.pure' _
  | _ :: _ => by
      rw [releaseAll, releaseAll]
      exact Sim6.bind' (Sim6.releaseId' _) fun r => by
        cases r
        · exact Sim6.releaseAll' _
        · exact Sim6.map' (Sim6.releaseUnwind' _ _)

theorem Sim6.withExit' (h : String) (r : Except Signal Unit) :
    Sim6 (withExit (releaseId ⟨p, noGateways⟩) Val.handles h r) (withExit (releaseId ⟨p, o⟩) Val.handles h r) := by
  unfold withExit withUnwind withNormal
  repeat' (first
    | exact Sim6.liftExcept' _
    | exact Sim6.throw' _
    | exact Sim6.lookup' _
    | exact Sim6.releaseAll' _
    | exact Sim6.releaseUnwind' _ _
    | refine Sim6.bind' ?_ (fun _ => ?_)
    | split)

theorem Sim6.relStep {c1 c2 : Fn → List Val → M (Option Panic)} (hc : ∀ fn vs, Sim6 (c1 fn vs) (c2 fn vs)) :
    ∀ u, Sim6 (relStepOf ⟨p, noGateways⟩ c1 u) (relStepOf ⟨p, o⟩ c2 u)
  | .handle _ => Sim6.releaseId' _
  | .call fn vs => hc fn vs

end prog

/-! ## Every computation, at every fuel -/

/-- Close a `Sim6` goal whose two sides are the same text (the compiler's and the run-time context). -/
macro "sim6p" : tactic => `(tactic| repeat' (first
  | exact Sim6.pure' _
  | exact Sim6.throw' _
  | exact Sim6.stuck' _
  | exact Sim6.raise' _
  | exact Sim6.lookup' _
  | exact Sim6.readVar' _
  | exact Sim6.declare' _ _ _
  | exact Sim6.setVal' _ _
  | exact Sim6.releaseId' _
  | exact Sim6.releaseAll' _
  | exact Sim6.withExit' _ _
  | exact Sim6.moveAll' _
  | exact Sim6.checkLive' _
  | exact Sim6.checkPos' _ _
  | exact Sim6.conform' _ _
  | exact Sim6.evalPrim' _ _
  | exact Sim6.checkModes' _ _
  | exact Sim6.bindParams' _ _
  | exact Sim6.findFn' _
  | exact Sim6.checkFx' _ _ _
  | exact Sim6.gateway' _ _
  | exact Sim6.liftExcept' _
  | exact Sim6.modify'' fun _ _ hl => ⟨hl, rfl⟩
  | apply Sim6.withScope'
  | (apply Sim6.forIn'; intro _ _)
  | (apply Sim6.mapM'; intro _ _)
  | apply Sim6.map'
  | (refine Sim6.attemptBind ?_ (fun _ => ?_) ?_)
  | refine Sim6.bind' ?_ (fun _ => ?_)
  | (dsimp only; done)
  | split
  | dsimp only))

/-- A bad completion after `attempt` makes the continuation bad. -/
macro "bad6" : tactic => `(tactic| (
  intro e he
  cases e <;> (try exact (he trivial).elim) <;> (try dsimp only) <;> (try simp only [withExit]) <;>
  repeat' (first
    | exact Bad.throw' id
    | exact Bad.liftExcept' id
    | exact Bad.liftExcept' he
    | exact Bad.throw' he
    | (apply Bad.bindL; done)
    | apply Bad.bindL
    | (apply Bad.modifyBind; intro _)
    | (apply Bad.pureBind))))

structure N6 (p : Program) (o : Oracle) (n : Nat) : Prop where
  expr : ∀ m, n ≤ m → ∀ e, Sim6 (evalExpr ⟨p, noGateways⟩ n e) (evalExpr ⟨p, o⟩ m e)
  args : ∀ m, n ≤ m → ∀ as, Sim6 (evalArgs ⟨p, noGateways⟩ n as) (evalArgs ⟨p, o⟩ m as)
  fields : ∀ m, n ≤ m → ∀ fs, Sim6 (evalFields ⟨p, noGateways⟩ n fs) (evalFields ⟨p, o⟩ m fs)
  callArgs : ∀ m, n ≤ m → ∀ as, Sim6 (evalCallArgs ⟨p, noGateways⟩ n as) (evalCallArgs ⟨p, o⟩ m as)
  call : ∀ m, n ≤ m → ∀ fn vs, Sim6 (callFn ⟨p, noGateways⟩ n fn vs) (callFn ⟨p, o⟩ m fn vs)
  block : ∀ m, n ≤ m → ∀ b, Sim6 (execBlock ⟨p, noGateways⟩ n b) (execBlock ⟨p, o⟩ m b)
  loop : ∀ m, n ≤ m → ∀ c invs body,
    Sim6 (execWhile ⟨p, noGateways⟩ n c invs body) (execWhile ⟨p, o⟩ m c invs body)
  stmt : ∀ m, n ≤ m → ∀ st, Sim6 (execStmt ⟨p, noGateways⟩ n st) (execStmt ⟨p, o⟩ m st)
  rel : ∀ m, n ≤ m → ∀ fn vs, Sim6 (callRelease ⟨p, noGateways⟩ n fn vs) (callRelease ⟨p, o⟩ m fn vs)

theorem Sim6.fuel {x y : M α} (hx : x = throw .fuel) : Sim6 x y :=
  Sim6.ofBad fun _ _ => by rw [hx]; exact id

theorem n6_zero (p : Program) (o : Oracle) : N6 p o 0 where
  expr _ _ e := Sim6.fuel (by unfold evalExpr; rfl)
  args _ _ _ := Sim6.fuel (by unfold evalArgs; rfl)
  fields _ _ _ := Sim6.fuel (by unfold evalFields; rfl)
  callArgs _ _ _ := Sim6.fuel (by unfold evalCallArgs; rfl)
  call _ _ _ _ := Sim6.fuel (by unfold callFn; rfl)
  block _ _ _ := Sim6.fuel (by unfold execBlock; rfl)
  loop _ _ _ _ _ := Sim6.fuel (by unfold execWhile; rfl)
  stmt _ _ _ := Sim6.fuel (by unfold execStmt; rfl)
  rel _ _ _ _ := Sim6.fuel (by unfold callRelease; rfl)

section succ
variable {p : Program} {o : Oracle} {n m : Nat} (ih : N6 p o n) (hm : n ≤ m)
include ih hm

attribute [local irreducible] withScope declare setVal attempt liftExcept lookup readVar releaseId
  checkPos checkModes evalExpr evalArgs evalFields evalCallArgs callFn execBlock execWhile execStmt
  gatewayStep stuck raise findFn bindParams newHandle evalPrim checkLive callRelease frameCall

macro "sim6ih" : tactic => `(tactic| first
  | exact ih.expr _ hm _ | exact ih.args _ hm _ | exact ih.fields _ hm _ | exact ih.callArgs _ hm _
  | exact ih.call _ hm _ _ | exact ih.block _ hm _ | exact ih.loop _ hm _ _ _ | exact ih.stmt _ hm _)

theorem s6_inner (fn : Fn) (vs : List Val) :
    Sim6 (callInner ⟨p, noGateways⟩ n fn vs) (callInner ⟨p, o⟩ m fn vs) := by
  have hend : ∀ res, Sim6 (endPhase ⟨p, noGateways⟩ n fn res) (endPhase ⟨p, o⟩ m fn res) := fun res => by
    unfold endPhase
    sim6p
    all_goals sim6ih
  unfold callInner
  refine Sim6.bind' (Sim6.bindParams' _ _) fun _ => ?_
  refine Sim6.bind' (Sim6.forIn' fun c _ => Sim6.bind' (ih.expr _ hm c) fun v => ?_) fun _ => ?_
  · split <;> sim6p
  refine Sim6.attemptBind (ih.block _ hm _) (fun r => ?_) ?_
  · dsimp only
    split
    · split
      · rw [pure_bind, pure_bind]; exact hend none
      · exact Sim6.bind' (Sim6.stuck' _) fun _ => hend _
    · split
      · refine Sim6.bind' (Sim6.conform' _ _) fun _ => Sim6.bind' (Sim6.checkPos' _ _) fun _ => ?_
        rw [pure_bind, pure_bind]; exact hend (some _)
      · exact Sim6.bind' (Sim6.stuck' _) fun _ => hend _
    · exact Sim6.bind' (Sim6.stuck' _) fun _ => hend _
    · exact Sim6.bind' (Sim6.stuck' _) fun _ => hend _
    · exact Sim6.bind' (Sim6.throw' _) fun _ => hend _
  · intro e he
    cases e <;> (try exact (he trivial).elim) <;> exact Bad.bindL (Bad.throw' he)

/-- The unwind of the `mutable` parameters on a panic (#811). -/
theorem s6_unwind (fn : Fn) (vs : List Val) :
    Sim6 (unwindMut ⟨p, noGateways⟩ (callRelease ⟨p, noGateways⟩ n) fn vs (callInner ⟨p, noGateways⟩ n fn vs))
      (unwindMut ⟨p, o⟩ (callRelease ⟨p, o⟩ m) fn vs (callInner ⟨p, o⟩ m fn vs)) := by
  have hst := Sim6.relStep (p := p) (o := o) (ih.rel _ hm)
  unfold unwindMut
  split
  · refine Sim6.attemptBind (s6_inner ih hm fn vs) (fun r => ?_) (by bad6)
    dsimp only
    cases r with
    | ok a => exact Sim6.pure' _
    | error e =>
      cases e with
      | panic q =>
        exact Sim6.bind' (Sim6.lentUnits' _ _) fun _ =>
          Sim6.bind' (Sim6.releaseUnwindG hst _ _) fun _ => Sim6.throw' _
      | _ => exact Sim6.throw' _
  · exact s6_inner ih hm fn vs

/-- `StackExhausted`'s releases of the lent arguments (#811). -/
theorem s6_stackMut (fn : Fn) (vs : List Val) :
    Sim6 (stackMut ⟨p, noGateways⟩ (callRelease ⟨p, noGateways⟩ n) fn vs)
      (stackMut ⟨p, o⟩ (callRelease ⟨p, o⟩ m) fn vs) := by
  have hst := Sim6.relStep (p := p) (o := o) (ih.rel _ hm)
  unfold stackMut
  split
  · refine Sim6.getBind fun _ _ _ => ?_
    dsimp only
    split
    · exact Sim6.bind' (Sim6.releaseUnwindG hst _ _) fun _ => Sim6.throw' _
    · exact Sim6.pure' _
  · exact Sim6.pure' _

theorem s6_call_succ (fn : Fn) (vs : List Val) :
    Sim6 (callFn ⟨p, noGateways⟩ (n + 1) fn vs) (callFn ⟨p, o⟩ (m + 1) fn vs) := by
  rw [callFn_eq, callFn_eq]
  have hi := s6_unwind ih hm fn vs
  have hs := s6_stackMut ih hm fn vs
  dsimp only
  split
  · exact Sim6.bind' (Sim6.stuck' _) fun _ => Sim6.bind' hs fun _ => Sim6.frameCall' hi
  · exact Sim6.bind' hs fun _ => Sim6.frameCall' hi

theorem s6_rel_succ (fn : Fn) (vs : List Val) :
    Sim6 (callRelease ⟨p, noGateways⟩ (n + 1) fn vs) (callRelease ⟨p, o⟩ (m + 1) fn vs) := by
  have hst := Sim6.relStep (p := p) (o := o) (ih.rel _ hm)
  rw [callRelease, callRelease]
  split
  all_goals first
    | refine Sim6.bind' (Sim6.stuck' _) fun _ => ?_
    | skip
  all_goals
      refine Sim6.getBind fun b s0 _ => ?_
      dsimp only
      by_cases h0 : s0.stack = 0 <;> simp only [h0, ↓reduceIte]
      · exact Sim6.map' (Sim6.releaseUnwindG hst _ _)
      refine Sim6.frameCall' (Sim6.bind' (Sim6.bindRelease' _ _) fun _ => ?_)
      refine Sim6.attemptBind (ih.block _ hm _) (fun r => ?_) (by bad6)
      cases r with
      | ok u => sim6p
      | error e =>
        cases e with
        | panic q => exact Sim6.bind' (Sim6.liveOwnedUnits' _ _) fun _ => Sim6.map' (Sim6.releaseUnwindG hst _ _)
        | _ => sim6p

theorem s6_loop_succ (c : Expr) (invs : List Expr) (body : List Stmt) :
    Sim6 (execWhile ⟨p, noGateways⟩ (n + 1) c invs body) (execWhile ⟨p, o⟩ (m + 1) c invs body) := by
  rw [execWhile, execWhile]; sim6p; all_goals first | sim6ih | bad6

set_option maxHeartbeats 4000000 in
attribute [local irreducible] withExit in
theorem s6_stmt_succ (st : Stmt) :
    Sim6 (execStmt ⟨p, noGateways⟩ (n + 1) st) (execStmt ⟨p, o⟩ (m + 1) st) := by
  cases st
  case «with» h t e body =>
    rw [execStmt, execStmt]
    refine Sim6.bind' (ih.expr _ hm e) fun _ => Sim6.bind' (Sim6.conform' _ _) fun _ =>
      Sim6.bind' (Sim6.moveAll' _) fun _ => Sim6.withScope' (Sim6.bind' (Sim6.declare' _ _ _) fun _ =>
        Sim6.attemptBind (ih.block _ hm _) (fun r => Sim6.withExitG (Sim6.relStep (ih.rel _ hm)) _ _ r) ?_)
    bad6
  case release h =>
    rw [execStmt, execStmt]; sim6p
    all_goals first | exact Sim6.releaseAllG (Sim6.relStep (ih.rel _ hm)) _ | sim6ih | bad6
  case mapRelease m k =>
    rw [execStmt, execStmt]; sim6p
    all_goals first | exact Sim6.releaseAllG (Sim6.relStep (ih.rel _ hm)) _ | sim6ih | bad6
  case mapClear m =>
    rw [execStmt, execStmt]; sim6p
    all_goals first | exact Sim6.releaseAllG (Sim6.relStep (ih.rel _ hm)) _ | sim6ih | bad6
  case mapPut m k x =>
    rw [execStmt, execStmt]; sim6p
    all_goals first | exact Sim6.releaseAllG (Sim6.relStep (ih.rel _ hm)) _ | sim6ih | bad6
  case mapMerge a b f =>
    rw [execStmt, execStmt]; sim6p
    all_goals first
      | exact Sim6.mergeAllG (Sim6.relStep (ih.rel _ hm)) (fun _ _ _ => Sim6.bind' (ih.call _ hm _ _) fun _ => by sim6p) _
      | sim6ih | bad6
  case withMatch src x success error failure =>
    rw [execStmt, execStmt]; sim6p
    all_goals first
      | (refine Sim6.withScope' (Sim6.bind' (Sim6.declare' _ _ _) fun _ =>
          Sim6.attemptBind (ih.block _ hm _) (fun r => Sim6.withExitG (Sim6.relStep (ih.rel _ hm)) _ _ r) ?_)
         bad6)
      | exact Sim6.withExitG (Sim6.relStep (ih.rel _ hm)) _ _ _
      | sim6ih | bad6
  case mapTake x m k body =>
    rw [execStmt, execStmt]; sim6p
    all_goals first
      | (refine Sim6.withScope' (Sim6.bind' (Sim6.declare' _ _ _) fun _ =>
          Sim6.attemptBind (ih.block _ hm _) (fun r => Sim6.withExitG (Sim6.relStep (ih.rel _ hm)) _ _ r) ?_)
         bad6)
      | exact Sim6.withExitG (Sim6.relStep (ih.rel _ hm)) _ _ _
      | sim6ih | bad6
  all_goals (rw [execStmt, execStmt]; sim6p; all_goals first | sim6ih | bad6)

set_option maxHeartbeats 4000000 in
theorem s6_expr_succ (e : Expr) :
    Sim6 (evalExpr ⟨p, noGateways⟩ (n + 1) e) (evalExpr ⟨p, o⟩ (m + 1) e) := by
  cases e
  case prim op args =>
    unfold evalExpr
    try dsimp only
    sim6p
    all_goals sim6ih
  all_goals (rw [evalExpr, evalExpr]; sim6p; all_goals sim6ih)

end succ

theorem n6_succ {p : Program} {o : Oracle} {n : Nat} (ih : N6 p o n) : N6 p o (n + 1) := by
  constructor
  all_goals intro m hm
  all_goals obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  all_goals have hm' : n ≤ m := by omega
  · exact s6_expr_succ ih hm'
  · intro as
    cases as with
    | nil => rw [evalArgs, evalArgs] <;> first | exact Sim6.pure' _ | exact Nat.succ_ne_zero _
    | cons a as => rw [evalArgs, evalArgs]; exact Sim6.bind' (ih.expr _ hm' a) fun _ => Sim6.bind' (ih.args _ hm' as) fun _ => Sim6.pure' _
  · intro fs
    cases fs with
    | nil => rw [evalFields, evalFields] <;> first | exact Sim6.pure' _ | exact Nat.succ_ne_zero _
    | cons q fs => rw [evalFields, evalFields]; exact Sim6.bind' (ih.expr _ hm' _) fun _ => Sim6.bind' (ih.fields _ hm' fs) fun _ => Sim6.pure' _
  · intro as
    cases as with
    | nil => rw [evalCallArgs, evalCallArgs] <;> first | exact Sim6.pure' _ | exact Nat.succ_ne_zero _
    | cons a as =>
        cases a with
        | value e =>
            simp only [evalCallArgs]
            exact Sim6.bind' (ih.expr _ hm' _) fun _ => Sim6.bind' (ih.callArgs _ hm' as) fun _ => Sim6.pure' _
        | loan x =>
            simp only [evalCallArgs]
            exact Sim6.bind' (Sim6.readVar' _) fun _ => Sim6.bind' (ih.callArgs _ hm' as) fun _ => Sim6.pure' _
  · exact s6_call_succ ih hm'
  · intro b
    cases b with
    | nil => rw [execBlock, execBlock] <;> first | exact Sim6.pure' _ | exact Nat.succ_ne_zero _
    | cons s ss => rw [execBlock, execBlock]; exact Sim6.bind' (ih.stmt _ hm' s) fun _ => ih.block _ hm' ss
  · exact s6_loop_succ ih hm'
  · exact s6_stmt_succ ih hm'
  · exact s6_rel_succ ih hm'

theorem n6 (p : Program) (o : Oracle) : ∀ n, N6 p o n
  | 0 => n6_zero p o
  | n + 1 => n6_succ (n6 p o n)


/-! ## The constant's expression, from the compiler's empty state

The compiler evaluates a constant's expression with no bindings at all; the run-time
evaluation has whatever bindings the use site has. An expression reads a binding
only through `.var` (stuck on the compiler's side), and every call starts an empty
frame of its own and restores the caller's on exit, so the two still agree. -/

/-- The compiler's state: empty frame, empty owner table; the run-time state `b`. -/
def KT (b : St) : RelK :=
  ⟨Signal.folds, fun s0 s => s0.live = [] ∧ s0.env = [] ∧ s = b ∧ s0.stack = b.stack, fun e e' _ _ => e = e'⟩

def SimT (x y : M α) : Prop := ∀ b, Sim (KT b) (fun a a' : α => a = a') x y

namespace SimT

theorem pure' (a : α) : SimT (pure a : M α) (pure a) := fun _ => Sim.pure' rfl
theorem throw' (e : Signal) : SimT (throw e : M α) (throw e) := fun _ => Sim.throw' fun _ _ _ _ => rfl
theorem stuck' (m : String) : SimT (stuck m : M α) (stuck m) := throw' _
theorem raise' (g : Catalogue) : SimT (raise g : M α) (raise g) := throw' _
theorem bind' {x y : M α} {f g : α → M β} (hx : SimT x y) (hf : ∀ a, SimT (f a) (g a)) :
    SimT (x >>= f) (y >>= g) := fun b => Sim.bind' (hx b) fun a _ h => h ▸ hf a b
theorem ofIs {x : M α} (hx : Const.Is x) : SimT x x := fun _ => Sim.ofIs hx fun r _ _ _ _ => resR_refl r
theorem ofBad {x y : M α}
    (h : ∀ s0 : St, s0.live = [] → s0.env = [] → ¬ GoodR Signal.folds ((ExceptT.run x).run s0).1) :
    SimT x y := fun _ s0 _ hs hg => (h s0 hs.1 hs.2.1 hg).elim
theorem fuel {x y : M α} (hx : x = throw .fuel) : SimT x y :=
  ofBad fun _ _ _ => by rw [hx]; exact id

/-- A call: both sides have the same headroom, so both raise `StackExhausted`, or the callee's
frame is empty on both sides with one call less, and the caller's frame and headroom are
restored. -/
theorem frame {X Y : M β} (hX : Sim6 X Y) : SimT (frameCall X) (frameCall Y) := by
  intro b s0 s ⟨hl, he, hs, hk⟩
  subst hs
  unfold SimAt
  rw [frameCall_run, frameCall_run, hk]
  by_cases h0 : s.stack = 0
  · simp only [h0, ↓reduceIte]
    intro _
    exact ⟨rfl, hl, he, rfl, hk⟩
  · simp only [h0, ↓reduceIte]
    have key := hX s { s0 with env := [], stack := s.stack - 1 } { s with env := [], stack := s.stack - 1 }
      ⟨hl, rfl⟩
    unfold SimAt at key
    revert key
    generalize (ExceptT.run X).run { s0 with env := [], stack := s.stack - 1 } = p
    generalize (ExceptT.run Y).run { s with env := [], stack := s.stack - 1 } = q
    obtain ⟨r0, t0⟩ := p
    obtain ⟨r, t⟩ := q
    intro key hg
    obtain ⟨hr, hl', ht⟩ := key hg
    subst ht
    exact ⟨hr, hl', he, rfl, rfl⟩

end SimT

theorem run_bind6 {α β : Type} (x : M α) (f : α → M β) (s : St) :
    (ExceptT.run (x >>= f)).run s = (match (ExceptT.run x).run s with
      | (.ok a, s1) => (ExceptT.run (f a)).run s1
      | (.error e, s1) => (.error e, s1)) := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases h : (ExceptT.run x).run s with ⟨r, s1⟩
  cases r <;> rfl

theorem run_get6 {β : Type} (f : St → M β) (s : St) :
    (ExceptT.run ((get : M St) >>= f)).run s = (ExceptT.run (f s)).run s := rfl

/-- Releases from the compiler's empty owner table (#811): a release step that ends well with no
handle live released nothing, and returns the same answer at run time, both states unchanged. -/
def TopStep (st1 st2 : RelUnit → M (Option Panic)) : Prop :=
  ∀ u (s0 s : St), s0.live = [] → s0.stack = 0 → s.stack = 0 →
    GoodR Signal.folds ((ExceptT.run (st1 u)).run s0).1 →
    ∃ r, (ExceptT.run (st1 u)).run s0 = (.ok r, s0) ∧ (ExceptT.run (st2 u)).run s = (.ok r, s)

theorem topUnwind {st1 st2 : RelUnit → M (Option Panic)} (h : TopStep st1 st2) :
    ∀ (us : List RelUnit) (q : Panic) (s0 s : St), s0.live = [] → s0.stack = 0 → s.stack = 0 →
      GoodR Signal.folds ((ExceptT.run (releaseUnwind st1 q us)).run s0).1 →
      ∃ q', (ExceptT.run (releaseUnwind st1 q us)).run s0 = (.ok q', s0) ∧
        (ExceptT.run (releaseUnwind st2 q us)).run s = (.ok q', s)
  | [], q, _, _, _, _, _, _ => ⟨q, rfl, rfl⟩
  | u :: us, q, s0, s, hl, h0, h1, hg => by
      rw [releaseUnwind] at hg ⊢
      rw [releaseUnwind]
      rw [run_bind6] at hg ⊢
      rw [run_bind6]
      have hgu : GoodR Signal.folds ((ExceptT.run (st1 u)).run s0).1 := by
        revert hg
        generalize (ExceptT.run (st1 u)).run s0 = c
        rcases c with ⟨_ | _, _⟩
        · intro hg; exact hg
        · intro _; trivial
      obtain ⟨r, e1, e2⟩ := h u s0 s hl h0 h1 hgu
      rw [e1] at hg ⊢
      rw [e2]
      dsimp only at hg ⊢
      cases r with
      | some q1 => exact topUnwind h us _ s0 s hl h0 h1 hg
      | none => exact topUnwind h us _ s0 s hl h0 h1 hg

theorem topStep {p : Program} {o : Oracle} : ∀ (n m : Nat), n ≤ m →
    TopStep (relStepOf ⟨p, noGateways⟩ (callRelease ⟨p, noGateways⟩ n)) (relStepOf ⟨p, o⟩ (callRelease ⟨p, o⟩ m))
  | _, _, _, .handle h, s0, s, hl, _, _, hg => by
      exfalso
      simp only [relStepOf] at hg
      rw [releaseId_run] at hg
      simp [hl, GoodR, Signal.folds] at hg
  | 0, _, _, .call fn vs, s0, s, _, _, _, hg => by
      exfalso
      simp only [relStepOf] at hg
      rw [callRelease] at hg
      exact hg
  | n + 1, m, hm, .call fn vs, s0, s, hl, h0, h1, hg => by
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [relStepOf] at hg ⊢
      by_cases hlen : (fn.params.length != vs.length) = true
      · exfalso
        rw [callRelease] at hg
        simp only [hlen, ↓reduceIte] at hg
        rw [run_bind6] at hg
        exact hg
      have eq : ∀ {o' : Oracle} {k : Nat} (t : St), t.stack = 0 → ∀ c,
          (ExceptT.run (releaseUnwind (relStepOf ⟨p, o'⟩ (callRelease ⟨p, o'⟩ k)) (.runtime .stackExhausted)
            (Val.relUnitsList p vs))).run t = c →
          (ExceptT.run (callRelease ⟨p, o'⟩ (k + 1) fn vs)).run t = (match c with
            | (.ok a, t') => (.ok (some a), t')
            | (.error e, t') => (.error e, t')) := by
        intro o' k t ht c hc
        rw [callRelease]
        simp only [hlen, Bool.false_eq_true, ↓reduceIte, pure_bind]
        rw [run_get6]
        simp only [ht, ↓reduceIte]
        rw [map_eq_pure_bind, run_bind6, hc]
        rcases c with ⟨_ | _, _⟩ <;> rfl
      rw [eq s0 h0 _ rfl] at hg
      have hgi : GoodR Signal.folds ((ExceptT.run (releaseUnwind (relStepOf ⟨p, noGateways⟩
          (callRelease ⟨p, noGateways⟩ n)) (.runtime .stackExhausted) (Val.relUnitsList p vs))).run s0).1 := by
        revert hg
        generalize (ExceptT.run (releaseUnwind (relStepOf ⟨p, noGateways⟩
          (callRelease ⟨p, noGateways⟩ n)) (.runtime .stackExhausted) (Val.relUnitsList p vs))).run s0 = c
        rcases c with ⟨_ | _, _⟩
        · intro hg; exact hg
        · intro _; trivial
      obtain ⟨r, e1, e2⟩ := topUnwind (topStep n m (by omega)) _ _ s0 s hl h0 h1 hgi
      exact ⟨some r, by rw [eq s0 h0 _ e1], by rw [eq s h1 _ e2]⟩

/-- `StackExhausted`'s releases of the lent arguments (#811) at the top: from the compiler's empty
owner table a good run released nothing, so both sides raise the same panic and keep their
states. -/
theorem SimT.stackMut' {p : Program} {o : Oracle} {n m : Nat} (hm : n ≤ m) (fn : Fn) (vs : List Val) :
    SimT (stackMut ⟨p, noGateways⟩ (callRelease ⟨p, noGateways⟩ n) fn vs)
      (stackMut ⟨p, o⟩ (callRelease ⟨p, o⟩ m) fn vs) := by
  intro b s0 s ⟨hl, he, hs, hk⟩
  subst hs
  unfold SimAt stackMut
  split
  · rw [run_get6, run_get6]
    dsimp only
    by_cases h0 : s.stack = 0
    · have h0' : s0.stack = 0 := hk.trans h0
      simp only [h0, h0', ↓reduceIte]
      intro hg
      rw [run_bind6] at hg ⊢
      rw [run_bind6]
      have hgi : GoodR Signal.folds ((ExceptT.run (releaseUnwind (relStepOf ⟨p, noGateways⟩
          (callRelease ⟨p, noGateways⟩ n)) (.runtime .stackExhausted)
          (lentUnitsOf p [] (fn.params.zip vs)))).run s0).1 := by
        revert hg
        generalize (ExceptT.run (releaseUnwind (relStepOf ⟨p, noGateways⟩
          (callRelease ⟨p, noGateways⟩ n)) (.runtime .stackExhausted)
          (lentUnitsOf p [] (fn.params.zip vs)))).run s0 = c
        rcases c with ⟨_ | _, _⟩
        · intro hg; exact hg
        · intro _; trivial
      obtain ⟨r, e1, e2⟩ := topUnwind (topStep (p := p) (o := o) n m hm) _ _ s0 s hl h0' h0 hgi
      rw [e1, e2]
      exact ⟨rfl, hl, he, rfl, hk⟩
    · have h0' : ¬ s0.stack = 0 := fun h => h0 (hk ▸ h)
      simp only [h0, h0', ↓reduceIte]
      intro _
      exact ⟨by first | trivial | rfl | exact rfl, hl, he, rfl, hk⟩
  · intro _
    exact ⟨by first | trivial | rfl | exact rfl, hl, he, rfl, hk⟩

theorem simT_call {p : Program} {o : Oracle} {n m : Nat} (hm : n ≤ m) (fn : Fn) (vs : List Val) :
    SimT (callFn ⟨p, noGateways⟩ n fn vs) (callFn ⟨p, o⟩ m fn vs) := by
  cases n with
  | zero => exact SimT.fuel (by unfold callFn; rfl)
  | succ n =>
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [callFn_eq, callFn_eq]
      have hi := s6_unwind (n6 p o n) (by omega : n ≤ m) fn vs
      dsimp only
      have hs := SimT.stackMut' (p := p) (o := o) (by omega : n ≤ m) fn vs
      split
      · exact SimT.bind' (SimT.stuck' _) fun _ => SimT.bind' hs fun _ => SimT.frame hi
      · exact SimT.bind' hs fun _ => SimT.frame hi

structure NT (p : Program) (o : Oracle) (n : Nat) : Prop where
  expr : ∀ m, n ≤ m → ∀ e, SimT (evalExpr ⟨p, noGateways⟩ n e) (evalExpr ⟨p, o⟩ m e)
  args : ∀ m, n ≤ m → ∀ as, SimT (evalArgs ⟨p, noGateways⟩ n as) (evalArgs ⟨p, o⟩ m as)
  fields : ∀ m, n ≤ m → ∀ fs, SimT (evalFields ⟨p, noGateways⟩ n fs) (evalFields ⟨p, o⟩ m fs)

theorem readVar_top (x : String) (s0 : St) (he : s0.env = []) :
    ¬ GoodR Signal.folds ((ExceptT.run (readVar x)).run s0).1 := by
  have h : ((ExceptT.run (readVar x)).run s0).1 = .error (.stuck s!"unbound name {x}") := by
    unfold readVar lookup
    simp only [run_bind_eq]
    have : (ExceptT.run (get : M St)).run s0 = (.ok s0, s0) := rfl
    rw [this]
    dsimp only
    rw [he]
    rfl
  rw [h]
  exact id

theorem SimT.checkFx' {p : Program} {o : Oracle} (f : String) (i : Bool) (c : FnPanics) :
    SimT (checkFx ⟨p, noGateways⟩ f i c) (checkFx ⟨p, o⟩ f i c) :=
  have : checkFx ⟨p, o⟩ f i c = checkFx ⟨p, noGateways⟩ f i c := rfl
  this ▸ SimT.ofIs (checkFx_const _ f i c)

macro "simTp" : tactic => `(tactic| repeat' (first
  | exact SimT.pure' _
  | exact SimT.throw' _
  | exact SimT.stuck' _
  | exact SimT.raise' _
  | exact SimT.ofIs (evalPrim_const _ _)
  | exact SimT.readVar' _
  | exact SimT.findFn' _
  | exact SimT.checkFx' _ _ _
  | exact SimT.gateway' _ _
  | refine SimT.bind' ?_ (fun _ => ?_)
  | (dsimp only; done)
  | split
  | dsimp only))

theorem findFn_cx (p : Program) (o o' : Oracle) (f : String) : findFn ⟨p, o⟩ f = findFn ⟨p, o'⟩ f := rfl

theorem SimT.findFn' {p : Program} {o : Oracle} (f : String) : SimT (findFn ⟨p, noGateways⟩ f) (findFn ⟨p, o⟩ f) :=
  findFn_cx p noGateways o f ▸ SimT.ofIs (findFn_const _ f)

theorem SimT.readVar' (x : String) : SimT (readVar x) (readVar x) :=
  SimT.ofBad fun s0 _ he => readVar_top x s0 he

theorem SimT.gateway' {p : Program} {o : Oracle} (g : String) (vs : List Val) :
    SimT (gatewayStep ⟨p, noGateways⟩ g vs) (gatewayStep ⟨p, o⟩ g vs) :=
  SimT.ofBad fun s0 hl _ => gateway_bad g vs s0 hl

section
attribute [local irreducible] withScope declare setVal attempt liftExcept lookup readVar releaseId
  checkPos checkModes evalExpr evalArgs evalFields evalCallArgs callFn execBlock execWhile execStmt
  gatewayStep stuck raise findFn bindParams newHandle evalPrim checkLive

theorem nT_succ {p : Program} {o : Oracle} {n : Nat} (ih : NT p o n) : NT p o (n + 1) := by
  constructor
  all_goals intro m hm
  all_goals obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  all_goals have hm' : n ≤ m := by omega
  · intro e
    cases e
    case prim op args =>
      unfold evalExpr
      try dsimp only
      simTp
      all_goals first | exact ih.expr _ hm' _ | exact ih.args _ hm' _ | exact ih.fields _ hm' _ | exact SimT.readVar' _ | exact SimT.findFn' _ | exact simT_call hm' _ _ | exact SimT.gateway' _ _
    all_goals (rw [evalExpr, evalExpr]; simTp; all_goals first | exact ih.expr _ hm' _ | exact ih.args _ hm' _ | exact ih.fields _ hm' _ | exact SimT.readVar' _ | exact SimT.findFn' _ | exact simT_call hm' _ _ | exact SimT.gateway' _ _)
  · intro as
    cases as with
    | nil => rw [evalArgs, evalArgs] <;> first | exact SimT.pure' _ | exact Nat.succ_ne_zero _
    | cons a as => rw [evalArgs, evalArgs]; exact SimT.bind' (ih.expr _ hm' a) fun _ => SimT.bind' (ih.args _ hm' as) fun _ => SimT.pure' _
  · intro fs
    cases fs with
    | nil => rw [evalFields, evalFields] <;> first | exact SimT.pure' _ | exact Nat.succ_ne_zero _
    | cons q fs => rw [evalFields, evalFields]; exact SimT.bind' (ih.expr _ hm' _) fun _ => SimT.bind' (ih.fields _ hm' fs) fun _ => SimT.pure' _

end

theorem nT (p : Program) (o : Oracle) : ∀ n, NT p o n
  | 0 => ⟨fun _ _ _ => SimT.fuel (by unfold evalExpr; rfl), fun _ _ _ => SimT.fuel (by unfold evalArgs; rfl),
      fun _ _ _ => SimT.fuel (by unfold evalFields; rfl)⟩
  | n + 1 => nT_succ (nT p o n)

/-! ## Theorem T6 -/

/-- The compiler's evaluation of a constant's expression: from the empty state, with
no gateway to call, and `stack` calls of headroom. -/
def constEval (p : Program) (fuel stack : Nat) (e : Expr) : Except Signal Val × St :=
  (ExceptT.run (evalExpr ⟨p, noGateways⟩ fuel e)).run { stack := stack }

/-- **T6 (compile time equals run time).** If the compiler's evaluation of an
expression ends with a value or a panic (or another Brava signal), then evaluating
the same expression at run time — from any state with the same stack headroom, under
any oracle, with at least as much fuel — ends the same way and leaves the state as it
was. No premise on the program is needed. The headroom must be the same: R-15-CAT-4
lets `StackExhausted` occur at any call, and a callee may catch it, so an evaluation
with another headroom may end otherwise (finding #473). -/
theorem t6 (p : Program) (e : Expr) (fuel stack : Nat) (hgood : GoodR Signal.folds (constEval p fuel stack e).1)
    (o : Oracle) (s : St) (hs : s.stack = stack) (fuel' : Nat) (hf : fuel ≤ fuel') :
    (ExceptT.run (evalExpr ⟨p, o⟩ fuel' e)).run s = ((constEval p fuel stack e).1, s) := by
  have h := (nT p o fuel).expr fuel' hf e s { stack := stack } s ⟨rfl, rfl, rfl, hs.symm⟩ hgood
  obtain ⟨hr, _, _, ht, _⟩ := h
  exact Prod.ext (resR_eq hr).symm ht

/-- In particular a constant that the compiler folds to a value has that value at
run time. -/
theorem t6_value (p : Program) (e : Expr) (fuel stack : Nat) (v : Val) (hv : (constEval p fuel stack e).1 = .ok v)
    (o : Oracle) (s : St) (hs : s.stack = stack) (fuel' : Nat) (hf : fuel ≤ fuel') :
    (ExceptT.run (evalExpr ⟨p, o⟩ fuel' e)).run s = (.ok v, s) := by
  rw [t6 p e fuel stack (by rw [hv]; trivial) o s hs fuel' hf, hv]

end Core
