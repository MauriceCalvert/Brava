/-
Featherweight Brava — a pure call yields one value in every state of a frame (findings #814, #819).

The proof layer reads a call `f(y1, …, yn)` as an atom of its linear facts only if two
evaluations of it in one frame return the same value: a fact established where the call is
evaluated once (a `require`, an `if` condition) is used where it is evaluated again. That holds
for a *pure* call: one whose callee, transitively, reads nothing but its arguments.

`pureE P e` (an expression), `pureS P s` (a statement) and `PureFn P fn` (a function) state the
syntactic rule: every call names a function of the set `P`; no gateway (an opaque step whose
result is the oracle's), no call through a function value; the statements are declarations,
assignments, `if`, `case`, `while`, `exit`, `next`, `return` and `panic`. A statement-level
loan call, `try` and every statement on the owner table (`with`, `move`, `release`, the map-owner
statements) are outside the rule: a pure body reads and writes its own frame only. `PureClosed p P`
says every function of `P` that `findFn` finds is pure over `P`; `pureSet p` computes such a set
(a fixpoint check, `pureSet_closed`).

`pure_det`: a pure expression evaluated in two states with the same frame bindings — any owner
table, any gateway history, any oracle, any stack headroom, any fuel — returns the same value
whenever both evaluations return one. The proof is a relational fuel induction over `Rel.lean`'s
`Sim` (as T6): the first run's good completions are values and the control signals `return`,
`exit` and `next`; its second run has the same bindings and at least as much headroom. A panic
is not good (a pure body has no `try`, so a panic, `StackExhausted` among them, ends the
evaluation without a value), so less headroom only makes the first run end without one. The
determinism follows by comparing each run with a run of the larger headroom and fuel.
-/
import Featherweight.T6

namespace Core.PureCall

open Core

/-! ## The purity rule

`pureE`, `pureS`, `pureStep` and `pureSet` are in `PureSet.lean` (the proof layer reads
`pureSet` to admit call atoms). -/

/-- A function is pure over `P`: its `require`, `ensure` and body are, and no `mutable` parameter
carries a handle (#811: such a function's call releases lent handles on a panic, `stackMut` and
`unwindMut`, which runs `release` functions; an expression call lends nothing, R-00-MUTABLE-9, so
the proof layer's call atoms lose nothing by it). -/
def PureFn (P : List String) (fn : Fn) : Prop :=
  pureA P fn.require = true ∧ pureA P fn.ensure = true ∧ pureB P fn.body = true ∧
    fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false

/-- Every function of `P` that a call finds is pure over `P`. -/
def PureClosed (p : Program) (P : List String) : Prop :=
  ∀ f fn, P.contains f = true → p.fns.find? (·.name == f) = some fn → PureFn P fn

theorem pureA_iff {P : List String} : ∀ {l : List Expr}, pureA P l = true ↔ ∀ a ∈ l, pureE P a = true
  | [] => by simp [pureA]
  | a :: as => by simp [pureA, pureA_iff (l := as)]

theorem pureA_mem {P : List String} {l : List Expr} (h : pureA P l = true) {a : Expr} (ha : a ∈ l) :
    pureE P a = true := pureA_iff.mp h a ha

theorem pureArms_mem {P : List String} : ∀ {arms : List (Pat × List Stmt)}, pureArms P arms = true →
    ∀ a ∈ arms, pureB P a.2 = true
  | [], _, _, h => nomatch h
  | (_, b) :: as, h, a, ha => by
      simp only [pureArms, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact pureArms_mem h.2 a ha

theorem closed_of_fix {p : Program} {P : List String} (h : pureStep p P = P) : PureClosed p P := by
  intro f fn hc hfind
  rw [← h] at hc
  have hm : f ∈ pureStep p P := by simpa using hc
  simp only [pureStep, List.mem_filter, hfind, Bool.and_eq_true, Bool.not_eq_true'] at hm
  exact ⟨hm.2.1.1.1.2, hm.2.1.1.2, hm.2.1.2, hm.2.2⟩

theorem pureSet_closed (p : Program) : PureClosed p (pureSet p) := by
  unfold pureSet
  dsimp only
  split
  · exact closed_of_fix ‹_›
  · intro f fn hc; simp at hc

/-! ## The relation -/

/-- The good completions of the first run: a value, or a control signal. -/
def Signal.ctl : Signal → Prop
  | .ret _ | .exit | .next => True
  | _ => False

def KP : RelK := ⟨Signal.ctl, fun s s' => s'.env = s.env ∧ s.stack ≤ s'.stack, fun e e' _ _ => e = e'⟩

def SimP (x y : M α) : Prop := Sim KP (fun a a' : α => a = a') x y

namespace SimP

theorem at' {x y : M α} (h : SimP x y) {s s' : St} (he : s'.env = s.env) (hk : s.stack ≤ s'.stack) :
    SimAt KP (fun a a' : α => a = a') s s' x y := h s s' ⟨he, hk⟩

theorem pure' (a : α) : SimP (pure a : M α) (pure a) := Sim.pure' rfl
theorem throw' (e : Signal) : SimP (throw e : M α) (throw e) := Sim.throw' fun _ _ _ _ => rfl
theorem stuck' (m : String) : SimP (stuck m : M α) (stuck m) := throw' _
theorem raise' (g : Catalogue) : SimP (raise g : M α) (raise g) := throw' _

theorem bind' {x y : M α} {f g : α → M β} (hx : SimP x y) (hf : ∀ a, SimP (f a) (g a)) :
    SimP (x >>= f) (y >>= g) := Sim.bind' hx fun a _ h => h ▸ hf a

theorem ofIs {x : M α} (hx : Const.Is x) : SimP x x := Sim.ofIs hx fun r _ _ _ _ => resR_refl r

theorem ofBad {x y : M α} (h : Bad Signal.ctl x) : SimP x y := Sim.ofBad h

theorem fuel {x y : M α} (hx : x = throw .fuel) : SimP x y := ofBad (by rw [hx]; exact Bad.throw' id)

theorem map' {x y : M α} {f : α → β} (hx : SimP x y) : SimP (f <$> x) (f <$> y) := by
  simp only [← bind_pure_comp]
  exact bind' hx fun _ => pure' _

theorem forIn' {l : List α} {f g : α → PUnit → M (ForInStep PUnit)}
    (hf : ∀ a ∈ l, SimP (f a ⟨⟩) (g a ⟨⟩)) : SimP (forIn l ⟨⟩ f) (forIn l ⟨⟩ g) :=
  Sim.forIn' hf

theorem mapM' {l : List α} {f g : α → M β} (hf : ∀ a ∈ l, SimP (f a) (g a)) :
    SimP (l.mapM f) (l.mapM g) := Sim.mapM' hf

theorem modifyP {f g : St → St}
    (h : ∀ s s', s'.env = s.env → s.stack ≤ s'.stack → (g s').env = (f s).env ∧ (f s).stack ≤ (g s').stack) :
    SimP (modify f : M PUnit) (modify g) :=
  Sim.mono (Sim.modify' fun s s' ⟨he, hk⟩ => h s s' he hk) fun _ _ _ => rfl

theorem getBindP {f g : St → M α}
    (h : ∀ s s', s'.env = s.env → s.stack ≤ s'.stack → SimAt KP (fun a a' : α => a = a') s s' (f s) (g s')) :
    SimP (get >>= f) (get >>= g) :=
  Sim.getBind fun s s' ⟨he, hk⟩ => h s s' he hk

theorem liftExcept' (r : Except Signal α) : SimP (liftExcept r) (liftExcept r) :=
  Sim.liftExcept' fun _ _ _ _ => resR_refl r

theorem attemptBind {x y : M α} {f g : Except Signal α → M β} (hx : SimP x y)
    (hf : ∀ r, SimP (f r) (g r)) (hbad : ∀ e, ¬ Signal.ctl e → Bad Signal.ctl (f (.error e))) :
    SimP (attempt x >>= f) (attempt y >>= g) :=
  Sim.attemptBind hx (fun r r' _ => .inr fun s0 s hs h => resR_eq h ▸ hf r s0 s hs) hbad

/-- A call's frame: with no headroom in the first run it panics (not good); otherwise the second
run has headroom too, both run the callee from an empty frame with one call less, and both restore
the caller's frame. -/
theorem frameCall' {x y : M α} (hX : SimP x y) : SimP (frameCall x) (frameCall y) := by
  intro s s' ⟨he, hk⟩
  unfold SimAt
  rw [frameCall_run, frameCall_run]
  by_cases h0 : s.stack = 0
  · simp only [h0, ↓reduceIte]
    intro hg
    exact (hg : False).elim
  · have h0' : ¬ s'.stack = 0 := by omega
    simp only [h0, h0', ↓reduceIte]
    have key := hX { s with env := [], stack := s.stack - 1 } { s' with env := [], stack := s'.stack - 1 }
      ⟨rfl, by dsimp only; omega⟩
    unfold SimAt at key
    revert key
    generalize (ExceptT.run x).run { s with env := [], stack := s.stack - 1 } = q0
    generalize (ExceptT.run y).run { s' with env := [], stack := s'.stack - 1 } = q
    obtain ⟨r0, t0⟩ := q0
    obtain ⟨r, t⟩ := q
    intro key hg
    obtain ⟨hr, _, _⟩ := key hg
    exact ⟨hr, he, hk⟩

/-! ### The state operations -/

theorem lookup' (x : String) : SimP (lookup x) (lookup x) := by
  unfold lookup
  refine getBindP fun s s' he hk => ?_
  try dsimp only
  rw [he]
  exact (ofIs (by constp)).at' he hk

theorem readVar' (x : String) : SimP (readVar x) (readVar x) := by
  unfold readVar
  exact bind' (lookup' x) fun _ => ofIs (by constp)

theorem setVal' (x : String) (v : Option Val) : SimP (setVal x v) (setVal x v) := by
  unfold setVal
  exact modifyP fun _ _ he hk => ⟨by dsimp only; rw [he], hk⟩

theorem declare' (x : String) (ty : Option Ty) (v : Val) : SimP (declare x ty v) (declare x ty v) := by
  unfold declare
  refine getBindP fun s s' he hk => ?_
  try dsimp only
  rw [he]
  refine SimP.at' ?_ he hk
  split
  · exact bind' (stuck' _) fun _ => modifyP fun _ _ he hk => ⟨by dsimp only; rw [he], hk⟩
  · exact modifyP fun _ _ he hk => ⟨by dsimp only; rw [he], hk⟩

theorem checkPos' : (t : Ty) → (v : Val) → SimP (checkPos t v) (checkPos t v)
  | t, v => by
    unfold checkPos
    split
    · exact bind' (lookup' _) fun _ => ofIs (by constp)
    · exact checkPos' _ _
    · exact pure' _

theorem conform' (t : Ty) (v : Val) : SimP (conform t v) (conform t v) := ofIs (conform_const t v)
theorem evalPrim' (op : Prim) (vs : List Val) : SimP (evalPrim op vs) (evalPrim op vs) :=
  ofIs (evalPrim_const op vs)

theorem withScope' {x y : M α} (h : SimP x y) : SimP (withScope x) (withScope y) := by
  unfold withScope
  refine getBindP fun s s' he hk => ?_
  try dsimp only
  rw [he]
  refine SimP.at' ?_ he hk
  refine attemptBind h (fun r => ?_) (fun e he' => Bad.modifyBind fun _ => Bad.liftExcept' he')
  exact bind' (modifyP fun _ _ he hk => ⟨by dsimp only; rw [he], hk⟩) fun _ => liftExcept' r

theorem bindParams' (fn : Fn) (vs : List Val) : SimP (bindParams fn vs) (bindParams fn vs) := by
  unfold bindParams
  refine bind' (forIn' fun _ _ => ?_) fun _ => pure' _
  exact bind' (conform' _ _) fun _ => bind' (checkPos' _ _) fun _ => bind' (declare' _ _ _) fun _ =>
    bind' (declare' _ _ _) fun _ => pure' _

end SimP

/-! ## The fuel induction -/

structure NP (p : Program) (P : List String) (o1 o2 : Oracle) (n : Nat) : Prop where
  expr : ∀ m, n ≤ m → ∀ e, pureE P e = true → SimP (evalExpr ⟨p, o1⟩ n e) (evalExpr ⟨p, o2⟩ m e)
  args : ∀ m, n ≤ m → ∀ as, pureA P as = true → SimP (evalArgs ⟨p, o1⟩ n as) (evalArgs ⟨p, o2⟩ m as)
  fields : ∀ m, n ≤ m → ∀ fs, pureF P fs = true →
    SimP (evalFields ⟨p, o1⟩ n fs) (evalFields ⟨p, o2⟩ m fs)
  call : ∀ m, n ≤ m → ∀ fn vs, PureFn P fn → SimP (callFn ⟨p, o1⟩ n fn vs) (callFn ⟨p, o2⟩ m fn vs)
  block : ∀ m, n ≤ m → ∀ b, pureB P b = true → SimP (execBlock ⟨p, o1⟩ n b) (execBlock ⟨p, o2⟩ m b)
  loop : ∀ m, n ≤ m → ∀ c invs body, pureE P c = true → pureA P invs = true → pureB P body = true →
    SimP (execWhile ⟨p, o1⟩ n c invs body) (execWhile ⟨p, o2⟩ m c invs body)
  stmt : ∀ m, n ≤ m → ∀ st, pureS P st = true → SimP (execStmt ⟨p, o1⟩ n st) (execStmt ⟨p, o2⟩ m st)

theorem np_zero (p : Program) (P : List String) (o1 o2 : Oracle) : NP p P o1 o2 0 where
  expr _ _ _ _ := SimP.fuel (by unfold evalExpr; rfl)
  args _ _ _ _ := SimP.fuel (by unfold evalArgs; rfl)
  fields _ _ _ _ := SimP.fuel (by unfold evalFields; rfl)
  call _ _ _ _ _ := SimP.fuel (by unfold callFn; rfl)
  block _ _ _ _ := SimP.fuel (by unfold execBlock; rfl)
  loop _ _ _ _ _ _ _ _ := SimP.fuel (by unfold execWhile; rfl)
  stmt _ _ _ _ := SimP.fuel (by unfold execStmt; rfl)

macro "simPp" : tactic => `(tactic| repeat' (first
  | exact SimP.pure' _
  | exact SimP.throw' _
  | exact SimP.stuck' _
  | exact SimP.raise' _
  | exact SimP.lookup' _
  | exact SimP.readVar' _
  | exact SimP.declare' _ _ _
  | exact SimP.setVal' _ _
  | exact SimP.checkPos' _ _
  | exact SimP.conform' _ _
  | exact SimP.evalPrim' _ _
  | exact SimP.liftExcept' _
  | apply SimP.withScope'
  | apply SimP.map'
  | refine SimP.bind' ?_ (fun _ => ?_)
  | (dsimp only; done)
  | split
  | dsimp only))

/-- A bad completion after `attempt` makes the continuation bad. -/
macro "badP" : tactic => `(tactic| (
  intro e he
  cases e <;> (try exact (he trivial).elim) <;> (try dsimp only) <;>
  repeat' (first
    | exact Bad.throw' he
    | exact Bad.liftExcept' he
    | (apply Bad.bindL; done)
    | apply Bad.bindL
    | (apply Bad.modifyBind; intro _)
    | (apply Bad.pureBind))))

theorem badStuck {m : String} : Bad Signal.ctl (stuck m : M α) := by
  unfold stuck; exact Bad.throw' id

section succ
variable {p : Program} {P : List String} {o1 o2 : Oracle} {n m : Nat} (hP : PureClosed p P)
  (ih : NP p P o1 o2 n) (hm : n ≤ m)
include hP ih hm

attribute [local irreducible] withScope declare setVal attempt liftExcept lookup readVar
  checkPos evalExpr evalArgs evalFields evalCallArgs callFn execBlock execWhile execStmt
  gatewayStep stuck raise bindParams evalPrim frameCall

macro "pih" : tactic => `(tactic| first
  | exact ih.expr _ hm _ (by simp_all [pureE, pureA, pureF, pureS, pureB, pureArms, pureA_iff])
  | exact ih.args _ hm _ (by simp_all [pureE, pureA, pureF, pureS, pureB, pureArms])
  | exact ih.fields _ hm _ (by simp_all [pureE, pureA, pureF, pureS, pureB, pureArms])
  | exact ih.block _ hm _ (by simp_all [pureE, pureA, pureF, pureS, pureB, pureArms])
  | exact ih.stmt _ hm _ (by simp_all [pureE, pureA, pureF, pureS, pureB, pureArms])
  | exact ih.loop _ hm _ _ _ (by simp_all [pureS, pureB, pureA]) (by simp_all [pureS, pureB, pureA])
      (by simp_all [pureS, pureB, pureA]))

theorem sp_inner (fn : Fn) (hfn : PureFn P fn) (vs : List Val) :
    SimP (callInner ⟨p, o1⟩ n fn vs) (callInner ⟨p, o2⟩ m fn vs) := by
  have hend : ∀ res, SimP (endPhase ⟨p, o1⟩ n fn res) (endPhase ⟨p, o2⟩ m fn res) := fun res => by
    unfold endPhase
    try dsimp only
    split
    all_goals try refine SimP.bind' (SimP.declare' _ _ _) fun _ => ?_
    all_goals try dsimp only
    all_goals refine SimP.bind' (SimP.forIn' fun c hc => ?_) fun _ => ?_
    all_goals first
      | exact SimP.bind' (SimP.mapM' fun _ _ => SimP.readVar' _) fun _ => SimP.pure' _
      | (refine SimP.bind' (ih.expr _ hm c (pureA_mem hfn.2.1 hc)) fun v => ?_
         split <;> simPp)
  unfold callInner
  refine SimP.bind' (SimP.bindParams' _ _) fun _ => ?_
  refine SimP.bind' (SimP.forIn' fun c hc => ?_) fun _ => ?_
  · refine SimP.bind' (ih.expr _ hm c (pureA_mem hfn.1 hc)) fun v => ?_
    split <;> simPp
  refine SimP.attemptBind (ih.block _ hm _ hfn.2.2.1) (fun r => ?_) ?_
  · dsimp only
    split
    · split
      · rw [pure_bind, pure_bind]; exact hend none
      · exact SimP.bind' (SimP.stuck' _) fun _ => hend _
    · split
      · refine SimP.bind' (SimP.conform' _ _) fun _ => SimP.bind' (SimP.checkPos' _ _) fun _ => ?_
        rw [pure_bind, pure_bind]; exact hend (some _)
      · exact SimP.bind' (SimP.stuck' _) fun _ => hend _
    · exact SimP.bind' (SimP.stuck' _) fun _ => hend _
    · exact SimP.bind' (SimP.stuck' _) fun _ => hend _
    · exact SimP.bind' (SimP.throw' _) fun _ => hend _
  · intro e he
    cases e <;> (try exact (he trivial).elim) <;> exact Bad.bindL (Bad.throw' he)

theorem sp_call_succ (fn : Fn) (hfn : PureFn P fn) (vs : List Val) :
    SimP (callFn ⟨p, o1⟩ (n + 1) fn vs) (callFn ⟨p, o2⟩ (m + 1) fn vs) := by
  rw [callFn_eq_none _ _ _ _ hfn.2.2.2, callFn_eq_none _ _ _ _ hfn.2.2.2]
  have hi := sp_inner hP ih hm fn hfn vs
  dsimp only
  split
  · exact SimP.bind' (SimP.stuck' _) fun _ => SimP.frameCall' hi
  · exact SimP.frameCall' hi

omit hP in
theorem sp_loop_succ (c : Expr) (invs : List Expr) (body : List Stmt) (hc : pureE P c = true)
    (hi : pureA P invs = true) (hb : pureB P body = true) :
    SimP (execWhile ⟨p, o1⟩ (n + 1) c invs body) (execWhile ⟨p, o2⟩ (m + 1) c invs body) := by
  rw [execWhile, execWhile]
  refine SimP.bind' (SimP.forIn' fun inv hinv => ?_) fun _ => ?_
  · refine SimP.bind' (ih.expr _ hm inv (pureA_mem hi hinv)) fun v => ?_
    split <;> simPp
  refine SimP.bind' (ih.expr _ hm c hc) fun v => ?_
  split
  · exact SimP.pure' _
  · refine SimP.attemptBind (SimP.withScope' (ih.block _ hm _ hb)) (fun r => ?_) (by badP)
    try dsimp only
    split
    · exact ih.loop _ hm _ _ _ hc hi hb
    · exact ih.loop _ hm _ _ _ hc hi hb
    · exact SimP.pure' _
    · exact SimP.throw' _
  · exact SimP.stuck' _

set_option maxHeartbeats 4000000 in
omit hP in
theorem sp_stmt_succ (st : Stmt) (hp : pureS P st = true) :
    SimP (execStmt ⟨p, o1⟩ (n + 1) st) (execStmt ⟨p, o2⟩ (m + 1) st) := by
  cases st
  case decl x t e =>
    simp only [pureS] at hp
    rw [execStmt, execStmt]
    exact SimP.bind' (ih.expr _ hm e hp) fun _ => SimP.bind' (SimP.conform' _ _) fun _ =>
      SimP.bind' (SimP.checkPos' _ _) fun _ => SimP.declare' _ _ _
  case assign x e =>
    simp only [pureS] at hp
    rw [execStmt, execStmt]
    simPp
    all_goals exact ih.expr _ hm e hp
  case cond c t f =>
    simp only [pureS, Bool.and_eq_true] at hp
    rw [execStmt, execStmt]
    refine SimP.bind' (ih.expr _ hm c hp.1.1) fun v => ?_
    split
    · exact SimP.withScope' (ih.block _ hm _ hp.1.2)
    · exact SimP.withScope' (ih.block _ hm _ hp.2)
    · exact SimP.stuck' _
  case case scr arms =>
    simp only [pureS, Bool.and_eq_true] at hp
    rw [execStmt, execStmt]
    refine SimP.bind' (ih.expr _ hm scr hp.1) fun v => ?_
    split
    · rename_i bound body hfs
      obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some hfs
      have hb : body = a.2 := by
        cases hmp : matchPat a.1 v <;> simp only [hmp, Option.map_none, Option.map_some,
          reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hfa
        exact hfa.2.symm
      subst hb
      refine SimP.withScope' ?_
      split <;> simPp
      all_goals exact ih.block _ hm _ (pureArms_mem hp.2 a ha)
    · exact SimP.stuck' _
  case «while» c invs body =>
    simp only [pureS, Bool.and_eq_true] at hp
    rw [execStmt, execStmt]
    exact ih.loop _ hm _ _ _ hp.1.1 hp.1.2 hp.2
  case exit => rw [execStmt, execStmt]; exact SimP.throw' _
  case next => rw [execStmt, execStmt]; exact SimP.throw' _
  case ret e =>
    simp only [pureS] at hp
    rw [execStmt, execStmt]
    exact SimP.bind' (ih.expr _ hm e hp) fun _ => SimP.throw' _
  case panic e r site =>
    simp only [pureS] at hp
    rw [execStmt, execStmt]
    exact SimP.bind' (ih.expr _ hm e hp) fun _ => SimP.throw' _
  all_goals simp [pureS] at hp

set_option maxHeartbeats 4000000 in
theorem sp_expr_succ (e : Expr) (hp : pureE P e = true) :
    SimP (evalExpr ⟨p, o1⟩ (n + 1) e) (evalExpr ⟨p, o2⟩ (m + 1) e) := by
  cases e
  case call f args =>
    simp only [pureE, Bool.and_eq_true] at hp
    rw [evalExpr, evalExpr]
    unfold findFn
    dsimp only
    split
    · rename_i fn hfind
      rw [pure_bind, pure_bind]
      have hfn := hP f fn hp.1 hfind
      split
      · exact SimP.ofBad (Bad.bindL badStuck)
      refine SimP.bind' (ih.args _ hm _ hp.2) fun vs => SimP.bind' (ih.call _ hm fn vs hfn) fun r => ?_
      simPp
    · exact SimP.ofBad (Bad.bindL badStuck)
  case callValue => simp [pureE] at hp
  case gateway => simp [pureE] at hp
  case prim op args =>
    unfold evalExpr
    try dsimp only
    simPp
    all_goals first | contradiction | pih
  all_goals (rw [evalExpr, evalExpr]; simPp; all_goals first | contradiction | pih)

end succ

theorem np_succ {p : Program} {P : List String} {o1 o2 : Oracle} {n : Nat} (hP : PureClosed p P)
    (ih : NP p P o1 o2 n) : NP p P o1 o2 (n + 1) := by
  constructor
  all_goals intro m hm
  all_goals obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  all_goals have hm' : n ≤ m := by omega
  · intro e he; exact sp_expr_succ hP ih hm' e he
  · intro as has
    cases as with
    | nil => rw [evalArgs, evalArgs] <;> first | exact SimP.pure' _ | exact Nat.succ_ne_zero _
    | cons a as =>
        simp only [pureA, Bool.and_eq_true] at has
        rw [evalArgs, evalArgs]
        exact SimP.bind' (ih.expr _ hm' a has.1) fun _ => SimP.bind' (ih.args _ hm' as has.2) fun _ => SimP.pure' _
  · intro fs hfs
    cases fs with
    | nil => rw [evalFields, evalFields] <;> first | exact SimP.pure' _ | exact Nat.succ_ne_zero _
    | cons q fs =>
        obtain ⟨_, e⟩ := q
        simp only [pureF, Bool.and_eq_true] at hfs
        rw [evalFields, evalFields]
        exact SimP.bind' (ih.expr _ hm' _ hfs.1) fun _ => SimP.bind' (ih.fields _ hm' fs hfs.2) fun _ => SimP.pure' _
  · intro fn vs hfn; exact sp_call_succ hP ih hm' fn hfn vs
  · intro b hb
    cases b with
    | nil => rw [execBlock, execBlock] <;> first | exact SimP.pure' _ | exact Nat.succ_ne_zero _
    | cons s ss =>
        simp only [pureB, Bool.and_eq_true] at hb
        rw [execBlock, execBlock]
        exact SimP.bind' (ih.stmt _ hm' s hb.1) fun _ => ih.block _ hm' ss hb.2
  · intro c invs body hc hi hb; exact sp_loop_succ ih hm' c invs body hc hi hb
  · intro st hs; exact sp_stmt_succ ih hm' st hs

theorem np {p : Program} {P : List String} (hP : PureClosed p P) (o1 o2 : Oracle) : ∀ n, NP p P o1 o2 n
  | 0 => np_zero p P o1 o2
  | n + 1 => np_succ hP (np hP o1 o2 n)

/-! ## Determinism -/

/-- A pure expression's value carries over to a state with the same bindings and at least as much
headroom, under any oracle, with at least as much fuel. -/
theorem pure_ok {p : Program} {P : List String} (hP : PureClosed p P) {e : Expr} (he : pureE P e = true)
    {o1 o2 : Oracle} {n m : Nat} (hnm : n ≤ m) {s s' t : St} {v : Val} (hs : s'.env = s.env)
    (hk : s.stack ≤ s'.stack) (h1 : (ExceptT.run (evalExpr ⟨p, o1⟩ n e)).run s = (.ok v, t)) :
    ((ExceptT.run (evalExpr ⟨p, o2⟩ m e)).run s').1 = .ok v := by
  have key := (np hP o1 o2 n).expr m hnm e he s s' ⟨hs, hk⟩
  unfold SimAt at key
  rw [h1] at key
  obtain ⟨hr, _⟩ := key trivial
  revert hr
  generalize ((ExceptT.run (evalExpr ⟨p, o2⟩ m e)).run s').1 = r
  cases r with
  | ok b => intro hr; exact congrArg Except.ok (hr : v = b).symm
  | error _ => intro hr; exact (hr : False).elim

/-- **A pure expression has one value per frame.** Two evaluations of a pure expression in states
with the same bindings — whatever their owner tables, gateway histories, oracles, stack headroom
and fuel — that both return a value return the same value. -/
theorem pure_det {p : Program} {P : List String} (hP : PureClosed p P) {e : Expr} (he : pureE P e = true)
    {o1 o2 : Oracle} {n1 n2 : Nat} {s1 s2 t1 t2 : St} {v1 v2 : Val} (henv : s1.env = s2.env)
    (h1 : (ExceptT.run (evalExpr ⟨p, o1⟩ n1 e)).run s1 = (.ok v1, t1))
    (h2 : (ExceptT.run (evalExpr ⟨p, o2⟩ n2 e)).run s2 = (.ok v2, t2)) : v1 = v2 := by
  rcases Nat.le_total s1.stack s2.stack with hk | hk
  · have a := pure_ok hP he (o2 := o2) (Nat.le_max_left n1 n2) henv.symm hk h1
    have b := pure_ok hP he (o2 := o2) (Nat.le_max_right n1 n2) rfl (Nat.le_refl _) h2
    rw [a] at b
    exact Except.ok.inj b
  · have a := pure_ok hP he (o2 := o1) (Nat.le_max_left n1 n2) rfl (Nat.le_refl _) h1
    have b := pure_ok hP he (o2 := o1) (Nat.le_max_right n1 n2) henv hk h2
    rw [a] at b
    exact Except.ok.inj b

/-! ## A pure call, from outside (findings #814, #819)

A call's result does not depend on the caller's bindings (the callee runs in a fresh frame,
`callFn_fst_env`), so two calls of a function of a pure set on the same arguments that both
return give the same result, whatever the caller's frames, oracles, headroom and fuel
(`call_det`). The proof layer's call atoms are valued by it (`RelEval.CallAgree`). -/

theorem callFn_fst_env (cx : Ctx) (n : Nat) (fn : Fn) (vs : List Val) (s : St)
    (hm : fn.params.any (fun q => q.isMutable && q.ty.hasHandle) = false) :
    ((ExceptT.run (callFn cx n fn vs)).run s).1 =
      ((ExceptT.run (callFn cx n fn vs)).run { s with env := [] }).1 := by
  cases n with
  | zero => unfold callFn; rfl
  | succ k =>
    rw [callFn_eq_none _ _ _ _ hm]
    by_cases hc : (fn.params.length != vs.length) = true
    · simp only [hc, if_true]; rfl
    · simp only [hc]
      show ((ExceptT.run (frameCall (callInner cx k fn vs))).run s).1 =
        ((ExceptT.run (frameCall (callInner cx k fn vs))).run { s with env := [] }).1
      rw [frameCall_run, frameCall_run]
      split <;> rfl

theorem call_ok {p : Program} {P : List String} (hP : PureClosed p P) {fn : Fn} (hfn : PureFn P fn)
    {vs : List Val} {o1 o2 : Oracle} {n m : Nat} (hnm : n ≤ m) {s s' t : St} {a : Option Val × List Val}
    (hs : s'.env = s.env) (hk : s.stack ≤ s'.stack)
    (h1 : (ExceptT.run (callFn ⟨p, o1⟩ n fn vs)).run s = (.ok a, t)) :
    ((ExceptT.run (callFn ⟨p, o2⟩ m fn vs)).run s').1 = .ok a := by
  have key := (np hP o1 o2 n).call m hnm fn vs hfn s s' ⟨hs, hk⟩
  unfold SimAt at key
  rw [h1] at key
  obtain ⟨hr, _⟩ := key trivial
  revert hr
  generalize ((ExceptT.run (callFn ⟨p, o2⟩ m fn vs)).run s').1 = r
  cases r with
  | ok b => intro hr; exact congrArg Except.ok (hr : a = b).symm
  | error _ => intro hr; exact (hr : False).elim

theorem fst_ok_run {α : Type} {x : M α} {s : St} {a : α} (h : ((ExceptT.run x).run s).1 = .ok a) :
    ∃ t, (ExceptT.run x).run s = (.ok a, t) := ⟨_, Prod.ext h rfl⟩

/-- **A pure call has one result.** Two calls of a function pure over a closed set, on the same
arguments, that both return, return the same result: any caller frames, oracles, headroom, fuel. -/
theorem call_det {p : Program} {P : List String} (hP : PureClosed p P) {fn : Fn} (hfn : PureFn P fn)
    {vs : List Val} {o1 o2 : Oracle} {n1 n2 : Nat} {s1 s2 : St} {a1 a2 : Option Val × List Val}
    (h1 : ((ExceptT.run (callFn ⟨p, o1⟩ n1 fn vs)).run s1).1 = .ok a1)
    (h2 : ((ExceptT.run (callFn ⟨p, o2⟩ n2 fn vs)).run s2).1 = .ok a2) : a1 = a2 := by
  rw [callFn_fst_env _ _ _ _ _ hfn.2.2.2] at h1 h2
  obtain ⟨t1, h1⟩ := fst_ok_run h1
  obtain ⟨t2, h2⟩ := fst_ok_run h2
  rcases Nat.le_total s1.stack s2.stack with hk | hk
  · have a := call_ok hP hfn (o2 := o2) (Nat.le_max_left n1 n2) (s := { s1 with env := [] }) (s' := { s2 with env := [] }) rfl hk h1
    have b := call_ok hP hfn (o2 := o2) (Nat.le_max_right n1 n2) rfl (Nat.le_refl _) h2
    rw [a] at b
    exact Except.ok.inj b
  · have a := call_ok hP hfn (o2 := o1) (Nat.le_max_left n1 n2) rfl (Nat.le_refl _) h1
    have b := call_ok hP hfn (o2 := o1) (Nat.le_max_right n1 n2) (s := { s2 with env := [] }) (s' := { s1 with env := [] }) rfl hk h2
    rw [a] at b
    exact Except.ok.inj b

end Core.PureCall
